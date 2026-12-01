import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123816__k9_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {m y a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun m y s ((if neg then a ^^^ m else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {m y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {m y a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {m y t ws} (h : NatRun m y t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) →
      next (m) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

theorem run_nil {α inv meet join y t} (h : @Run α inv meet join y t []) : False := by
  have key : ∀ t ws, @Run α inv meet join y t ws → ws ≠ [] := by
    intro t ws h
    induction h using Run.fold with
    | done => simp
    | perm hp _ ih => exact fun he => ih (List.Perm.eq_nil (he ▸ hp))
    | one => simp
    | two => simp
  exact key t [] h rfl

def isort (l : List ℕ) : List ℕ := l.insertionSort (· ≤ ·)

inductive BT where
  | lf : BT
  | nd : BT → List ℕ → BT → BT

def leqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && leqL s t
  | _, _ => false

theorem leqL_eq : ∀ a b : List ℕ, leqL a b = true → a = b
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
      simp only [leqL, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, leqL_eq s t h.2]
  | [], _ :: _, h => by simp [leqL] at h
  | _ :: _, [], h => by simp [leqL] at h

theorem leqL_self : ∀ a : List ℕ, leqL a a = true
  | [] => rfl
  | a :: s => by simp [leqL, leqL_self s]

def ltL : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => Nat.blt a b || (Nat.beq a b && ltL s t)

def BT.mem : BT → List ℕ → Bool
  | .lf, _ => false
  | .nd l k r, x => leqL x k || (if ltL x k then l.mem x else r.mem x)

def BT.toList : BT → List (List ℕ)
  | .lf => []
  | .nd l k r => l.toList ++ k :: r.toList

theorem BT.mem_toList : ∀ (T : BT) (x : List ℕ), T.mem x = true → x ∈ T.toList
  | .lf, x, h => by simp [BT.mem] at h
  | .nd l k r, x, hm => by
      simp only [BT.mem, Bool.or_eq_true] at hm
      simp only [BT.toList, List.mem_append, List.mem_cons]
      rcases hm with he | hm
      · exact Or.inr (Or.inl (leqL_eq x k he))
      · split at hm
        · exact Or.inl (BT.mem_toList l x hm)
        · exact Or.inr (Or.inr (BT.mem_toList r x hm))

theorem all_app {α : Type} {p : α → Bool} {A B : List α} (ha : A.all p = true) (hb : B.all p = true) :
    (A ++ B).all p = true := by
  rw [List.all_append, ha, hb]; rfl

theorem cover {p : List ℕ → List (ℕ × ℕ) → Bool} (T : BT) (L : List (List ℕ × List (ℕ × ℕ)))
    (hK : T.toList = L.map Prod.fst) (hL : L.all (fun kh => p kh.1 kh.2) = true) :
    ∀ x, T.mem x = true → ∃ h, p x h = true := by
  intro x hx
  have h1 := BT.mem_toList T x hx
  rw [hK, List.mem_map] at h1
  obtain ⟨kh, hkh, rfl⟩ := h1
  exact ⟨kh.2, List.all_eq_true.1 hL kh hkh⟩

def accD (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => Nat.lor (Nat.xor w (Nat.shiftRight w d)) (accD d t)

def accM (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => bif Nat.testBit w q then accM q t else Nat.lor w (accM q t)

theorem accD_of (d i : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit i ≠ w.testBit (d + i) →
    (accD d ws).testBit i = true
  | [], w, hw, _ => by simp at hw
  | u :: t, w, hw, hne => by
      have e : accD d (u :: t) = (u ^^^ (u >>> d)) ||| accD d t := rfl
      rw [e, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, Bool.or_eq_true]
      rcases List.mem_cons.1 hw with rfl | hw'
      · left; cases h1 : w.testBit i <;> cases h2 : w.testBit (d + i) <;> simp_all
      · right; exact accD_of d i t w hw' hne

theorem accM_of (q p : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit p = true →
    w.testBit q = false → (accM q ws).testBit p = true
  | [], w, hw, _, _ => by simp at hw
  | u :: t, w, hw, hp, hq => by
      rcases List.mem_cons.1 hw with rfl | hw'
      · have e : accM q (w :: t) = w ||| accM q t := by simp [accM, hq]
        rw [e, Nat.testBit_or, hp, Bool.true_or]
      · have ih := accM_of q p t w hw' hp hq
        cases hu : Nat.testBit u q
        · have e : accM q (u :: t) = u ||| accM q t := by simp [accM, hu]
          rw [e, Nat.testBit_or, ih, Bool.or_true]
        · have e : accM q (u :: t) = accM q t := by simp [accM, hu]
          rw [e, ih]

theorem land_sub {R X i : ℕ} (h : Nat.beq (Nat.land R X) R = true) (hi : R.testBit i = true) :
    X.testBit i = true := by
  have he : (R &&& X) = R := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and] at h2
  exact h2

theorem land_of {R X : ℕ} (h : ∀ i, R.testBit i = true → X.testBit i = true) :
    Nat.beq (Nat.land R X) R = true := by
  have he : (R &&& X) = R := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : R.testBit i
    · rfl
    · rw [h i hi]; rfl
  exact Nat.beq_eq_true_eq _ _ ▸ he

def distOK (pD : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pD.all fun dr => Nat.beq (Nat.land dr.2 (accD dr.1 ws)) dr.2

def monoOK (pM : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pM.all fun qp => Nat.beq (Nat.land qp.2 (accM qp.1 ws)) qp.2

def via (y : ℕ) (pD pM : List (ℕ × ℕ)) (t : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) && distOK pD ws &&
    (ws.length != t + 1 || monoOK pM ws)

def prsOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) : Bool :=
  pD.all (fun dr => Nat.beq (Nat.land dr.2 (Nat.xor y (Nat.shiftRight y dr.1))) dr.2 &&
    Nat.beq (Nat.land dr.2 (Nat.xor m (Nat.shiftRight m dr.1))) 0) &&
  pM.all (fun qp => Nat.beq (Nat.land qp.2 y) qp.2 && !Nat.testBit y qp.1)

theorem land_zero {R X i : ℕ} (h : Nat.beq (Nat.land R X) 0 = true) (hi : R.testBit i = true) :
    X.testBit i = false := by
  have he : (R &&& X) = 0 := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and, Nat.zero_testBit] at h2
  exact h2

theorem via_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} (hp : prsOK m y pD pM = true) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : via y pD pM t ws = true := by
  simp only [prsOK, Bool.and_eq_true, List.all_eq_true] at hp
  have hl := run_len h
  simp only [via, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨by rw [Nat.ble_eq]; exact hl, ?_⟩, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · right; rw [zero_done h rfl]; exact leqL_self _
    · left; simp only [bne_iff_ne, ne_eq]; omega
  · simp only [distOK, List.all_eq_true]
    intro dr hdr
    apply land_of
    intro i hi
    have h12 := hp.1 dr hdr
    have hy : (y ^^^ (y >>> dr.1)).testBit i = true := land_sub h12.1 hi
    have hmx : (m ^^^ (m >>> dr.1)).testBit i = false := land_zero h12.2 hi
    simp only [Nat.testBit_xor, Nat.testBit_shiftRight] at hy hmx
    have hmm : m.testBit i = m.testBit (dr.1 + i) := by
      cases h1 : m.testBit i <;> cases h2 : m.testBit (dr.1 + i) <;> simp_all
    by_contra hc
    have hall : ∀ w ∈ ws, w.testBit i = w.testBit (dr.1 + i) := by
      intro w hw
      by_contra hne
      exact hc (accD_of dr.1 i ws w hw hne)
    have := run_bits h i (dr.1 + i) hmm hall
    rw [this] at hy; simp at hy
  · by_cases hlen : ws.length = t + 1
    · right
      simp only [monoOK, List.all_eq_true]
      intro qp hqp
      have h1 := hp.2 qp hqp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      apply land_of
      intro p hpP
      have hyp : y.testBit p = true := land_sub h1.1 hpP
      by_contra hc
      have hle : ∀ w ∈ ws, w.testBit p ≤ w.testBit qp.1 := by
        intro w hw
        cases h2 : w.testBit p
        · exact Bool.false_le _
        · cases h3 : w.testBit qp.1
          · exact absurd (accM_of qp.1 p ws w hw h2 h3) hc
          · exact le_refl _
      have := bits_le h hlen p qp.1 hle
      rw [hyp, h1.2] at this
      exact absurd this (by decide)
    · left; simpa using hlen

def actL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, w => Nat.bit (w.testBit p) (actL ps w)

theorem actL_testBit : ∀ (pi : List ℕ) (w k : ℕ),
    (actL pi w).testBit k = (pi[k]?.map w.testBit).getD false
  | [], w, k => by simp [actL]
  | p :: ps, w, 0 => by simp [actL, Nat.testBit_bit_zero]
  | p :: ps, w, k + 1 => by simp [actL, Nat.testBit_bit_succ, actL_testBit ps w k]

theorem actL_and (pi : List ℕ) (a b : ℕ) : actL pi (a &&& b) = actL pi a &&& actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_and]

theorem actL_or (pi : List ℕ) (a b : ℕ) : actL pi (a ||| b) = actL pi a ||| actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_or]

theorem actL_xor (pi : List ℕ) (a b : ℕ) : actL pi (a ^^^ b) = actL pi a ^^^ actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_xor]

theorem run_act {m y : ℕ} (pi : List ℕ) (hm : actL pi m = m) (hy : actL pi y = y) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : NatRun m y t (ws.map (actL pi)) := by
  have h2 := Run.map (actL pi) (inv' := (· ^^^ m)) (meet' := (· &&& ·)) (join' := (· ||| ·))
    (fun a => by simp only [actL_xor, hm]) (fun a b => actL_and pi a b) (fun a b => actL_or pi a b) h
  rwa [hy] at h2

def symOK (m y : ℕ) (G : List (List ℕ)) : Bool :=
  G.all fun pi => Nat.beq (actL pi m) m && Nat.beq (actL pi y) y

theorem symOK_mem {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) {pi : List ℕ}
    (hpi : pi ∈ G) : actL pi m = m ∧ actL pi y = y := by
  have := List.all_eq_true.1 hG pi hpi
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩

def hfind (G : List (List ℕ)) (T : BT) (t : ℕ) (h : List (ℕ × ℕ)) (tag : ℕ) (ys : List ℕ) : Bool :=
  match h.lookup tag with
  | some j =>
    match G[j]? with
    | some pi => T.mem (t :: isort (ys.map (actL pi)))
    | none => false
  | none => false

theorem hfind_false {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) (T : BT) (t : ℕ)
    (ih : ∀ ws, NatRun m y t ws → T.mem (t :: isort ws) = false)
    (h : List (ℕ × ℕ)) (tag : ℕ) {ys : List ℕ} (hys : NatRun m y t ys) : hfind G T t h tag ys = false := by
  unfold hfind
  split
  · split
    · rename_i pi hpi
      have hmem : pi ∈ G := List.mem_of_getElem? hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hmem
      exact ih _ (run_act pi hm hy hys)
    · rfl
  · rfl

def stepOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(next m (t + 2 - es.length) es
      (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys))

theorem closure_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} (T : BT)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true) :
    ∀ t ws, NatRun m y t ws → T.mem (t :: isort ws) = false := by
  intro t
  induction t with
  | zero =>
    intro ws _
    cases hm : T.mem (0 :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp [stepOK] at hs
  | succ t ih =>
    intro ws hw
    cases hm : T.mem ((t + 1) :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp only [stepOK, Bool.not_eq_true'] at hs
      have hperm : (isort ws).Perm ws := List.perm_insertionSort _ _
      have hr : NatRun m y (t + 1) (isort ws) := Run.perm hperm.symm hw
      have hn := next_complete hr t rfl (isort ws) (List.Perm.refl _)
        (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [via_sound hp hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [hn] at hs; cases hs

def rootOK (y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap : ℕ) (zs : List ℕ) : Bool :=
  !via y pD pM cap zs || T.mem (cap :: isort zs) || G.any (fun pi => T.mem (cap :: isort (zs.map (actL pi))))

theorem cert_core {m y : ℕ} {xs : List ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} {T : BT} {cap : ℕ}
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true)
    {s' : ℕ} (hs' : s' ≤ cap) {ws : List ℕ} (hsub : ws.Sublist xs) (hr : NatRun m y s' ws) : False := by
  have hmem := List.all_eq_true.1 hi _ (List.mem_sublists.2 hsub)
  revert hr hmem
  cases ws with
  | nil => intro hr _; exact run_nil hr
  | cons a r =>
    intro hr hmem
    have hcap : NatRun m y cap (a :: r) := extend_run hr hs'
    have hd := via_sound hp hcap
    have hc := closure_sound T hp hG hT cap (a :: r) hcap
    have hg : (G.any fun pi => T.mem (cap :: isort ((a :: r).map (actL pi)))) = false := by
      rw [List.any_eq_false]
      intro pi hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hpi
      rw [closure_sound T hp hG hT cap _ (run_act pi hm hy hcap)]
      simp
    unfold rootOK at hmem
    rw [hd, hc, hg] at hmem
    simp at hmem

theorem lb_cert {n : ℕ} (f : BFn n) (l : List ℕ) (m y : ℕ) (xs : List ℕ)
    (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap lb : ℕ)
    (hlb : cap + 1 = lb)
    (hm : m = 2 ^ l.length - 1)
    (hy : encL f l = y)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map
      (fun a => encL a l) = xs)
    (hnc : ∃ a b : Fin n → Bool, f a ≠ f b)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true) :
    ∀ s, HasCircuitSize n f s → lb ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hr : NatRun m (encL f l) s' (ws.map fun a => encL a l) :=
    Run.map (fun a : BFn n => encL a l) (fun a => by rw [hm]; exact encL_inv a l)
      (fun a b => encL_and a b l) (fun a b => encL_or a b l) hrun
  rw [hy] at hr
  have hsub' : (ws.map fun a => encL a l).Sublist xs := by rw [← hxs]; exact hsub.map _
  exact cert_core hp hG hT hi (by omega) hsub' hr

def treeTest (check : List ℕ → Bool) : BT → Bool
  | .lf => true
  | .nd l k r => check k && treeTest check l && treeTest check r

theorem treeTest_node {check : List ℕ → Bool} {l r : BT} {k : List ℕ}
    (hk : check k = true) (hl : treeTest check l = true) (hr : treeTest check r = true) :
    treeTest check (.nd l k r) = true := by simp [treeTest, hk, hl, hr]

theorem treeTest_sound {check : List ℕ → Bool} (tree : BT) (ok : treeTest check tree = true)
    (k : List ℕ) (mem : k ∈ tree.toList) : check k = true := by
  induction tree with
  | lf => simp [BT.toList] at mem
  | nd l x r ihl ihr =>
    simp only [treeTest, Bool.and_eq_true] at ok
    simp only [BT.toList, List.mem_append, List.mem_cons] at mem
    rcases mem with h | h | h
    · exact ihl ok.1.2 h
    · exact h ▸ ok.1.1
    · exact ihr ok.2 h

namespace StateData

def L_ : List ℕ := [33,65,129,257,513,34,66,130,258,514,36,68,132,260,516,40,72,136,264,520,48,80,144,272,528]
def M_ : ℕ := 33554431
def Y_ : ℕ := 15895618
def XS_ : List ℕ := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def PD_ : List (ℕ × ℕ) := [(1,9161315),(2,5123922),(3,2940362),(4,1942662),(5,333856),(6,83571),(7,223578),(8,32462),(9,62724),(10,12513),(11,4627),(12,874),(13,3030),(14,1928),(15,423),(16,176),(17,59),(18,126),(19,28),(20,13),(21,5),(22,1),(23,3)]
def PM_ : List (ℕ × ℕ) := [(0,15895618),(2,15895618),(3,15895618),(4,15895618),(5,15895618),(7,15895618),(8,15895618),(9,15895618),(12,15895618),(13,15895618),(14,15895618),(16,15895618),(18,15895618),(19,15895618),(24,15895618)]
def G_ : List (List ℕ) := []

abbrev w0 : ℕ := 1015808
abbrev w1 : ℕ := 32505856
abbrev w2 : ℕ := 1082401
abbrev w3 : ℕ := 17318416
abbrev w4 : ℕ := 2164802
abbrev w5 : ℕ := 8659208
abbrev w6 : ℕ := 4329604
abbrev w7 : ℕ := 31744
abbrev w8 : ℕ := 32573506
abbrev w9 : ℕ := 17809936
abbrev wa : ℕ := 4357252
abbrev wb : ℕ := 17333776
abbrev wc : ℕ := 9412872
abbrev wd : ℕ := 8682760
abbrev we : ℕ := 1024
abbrev wf : ℕ := 25977624
abbrev wg : ℕ := 5412005
abbrev wh : ℕ := 32539681
abbrev wi : ℕ := 3247203
abbrev wj : ℕ := 1016832
abbrev wk : ℕ := 33521664
abbrev wl : ℕ := 2194498
abbrev wm : ℕ := 32506880
abbrev wn : ℕ := 10824010
abbrev wo : ℕ := 1023
abbrev wp : ℕ := 2165826
abbrev wq : ℕ := 19483218
abbrev wr : ℕ := 21648020
abbrev ws : ℕ := 32537600
abbrev wt : ℕ := 32641156
abbrev wu : ℕ := 18400817
abbrev wv : ℕ := 12988812
abbrev ww : ℕ := 6494406
abbrev wx : ℕ := 1047552
abbrev wy : ℕ := 32574530
abbrev wz : ℕ := 8659231
abbrev w10 : ℕ := 8659944
abbrev w11 : ℕ := 17318896
abbrev w12 : ℕ := 17318431
abbrev w13 : ℕ := 9741609
abbrev w14 : ℕ := 32538623
abbrev w15 : ℕ := 3115074
abbrev w16 : ℕ := 33047056
abbrev w17 : ℕ := 2065441
abbrev w18 : ℕ := 17319440
abbrev w19 : ℕ := 32776456
abbrev w1a : ℕ := 4330468
abbrev w1b : ℕ := 4329631
abbrev w1c : ℕ := 8660232
abbrev w1d : ℕ := 16236015
abbrev w1e : ℕ := 17318911
abbrev w1f : ℕ := 32472030
abbrev w1g : ℕ := 1048575
abbrev w1h : ℕ := 15744495
abbrev w1i : ℕ := 24895223
abbrev w1j : ℕ := 17825296
abbrev w1k : ℕ := 33114706
abbrev w1l : ℕ := 31389629
abbrev w1m : ℕ := 29224827
abbrev w1n : ℕ := 17810960
abbrev w1o : ℕ := 32607331
abbrev w1p : ℕ := 33522687
abbrev w1q : ℕ := 25984792
abbrev w1r : ℕ := 5214340
abbrev w1s : ℕ := 8659967
abbrev w1t : ℕ := 1113121
abbrev w1u : ℕ := 15875567
abbrev w1v : ℕ := 262144
abbrev w1w : ℕ := 9436424
abbrev w1x : ℕ := 32603202
abbrev w1y : ℕ := 1082431
abbrev w1z : ℕ := 1083361
abbrev w20 : ℕ := 10845514
abbrev w21 : ℕ := 17580560
abbrev w22 : ℕ := 9413896
abbrev w23 : ℕ := 4330628
abbrev w24 : ℕ := 6520006
abbrev w25 : ℕ := 753664
abbrev w26 : ℕ := 32800767
abbrev w27 : ℕ := 980925
abbrev w28 : ℕ := 4330495
abbrev w29 : ℕ := 19496530
abbrev w2a : ℕ := 26207000
abbrev w2b : ℕ := 33523778
abbrev w2c : ℕ := 32844106
abbrev w2d : ℕ := 33538576
abbrev w2e : ℕ := 32708806
abbrev w2f : ℕ := 33792
abbrev w2g : ℕ := 10825034
abbrev w2h : ℕ := 21659284
abbrev w2i : ℕ := 1213473
abbrev w2j : ℕ := 32768000
abbrev w2k : ℕ := 2426946
abbrev w2l : ℕ := 19484242
abbrev w2m : ℕ := 131072
abbrev w2n : ℕ := 17793024
abbrev w2o : ℕ := 2099266
abbrev w2p : ℕ := 24141559
abbrev w2q : ℕ := 16777216
abbrev w2r : ℕ := 32668804
abbrev w2s : ℕ := 33522688
abbrev w2t : ℕ := 33062416
abbrev w2u : ℕ := 13008268
abbrev w2v : ℕ := 33540690
abbrev w2w : ℕ := 15730754
abbrev w2x : ℕ := 32835650
abbrev w2y : ℕ := 19909202
abbrev w2z : ℕ := 5410981
abbrev w30 : ℕ := 17322512
abbrev w31 : ℕ := 8663304
abbrev w32 : ℕ := 1019904
abbrev w33 : ℕ := 33530120
abbrev w34 : ℕ := 24871671
abbrev w35 : ℕ := 29197179
abbrev w36 : ℕ := 32800008
abbrev w37 : ℕ := 1081377
abbrev w38 : ℕ := 32473054
abbrev w39 : ℕ := 4096
abbrev w3a : ℕ := 754688
abbrev w3b : ℕ := 33115730
abbrev w3c : ℕ := 32799743
abbrev w3d : ℕ := 263168
abbrev w3e : ℕ := 15796290
abbrev w3f : ℕ := 17758141
abbrev w3g : ℕ := 32777480
abbrev w3h : ℕ := 32734406
abbrev w3i : ℕ := 32865610
abbrev w3j : ℕ := 1025024
abbrev w3k : ℕ := 1033216
abbrev w3l : ℕ := 33048080
abbrev w3m : ℕ := 32537599
abbrev w3n : ℕ := 3072
abbrev w3o : ℕ := 9216
abbrev w3p : ℕ := 17408
abbrev w3q : ℕ := 27648
abbrev w3r : ℕ := 11512138
abbrev w3s : ℕ := 1083391
abbrev w3t : ℕ := 162816
abbrev w3u : ℕ := 293888
abbrev w3v : ℕ := 1049600
abbrev w3w : ℕ := 15728640
abbrev w3x : ℕ := 17825791
abbrev w3y : ℕ := 32636928
abbrev w3z : ℕ := 10553410
abbrev w40 : ℕ := 32539648
abbrev w41 : ℕ := 9471009
abbrev w42 : ℕ := 33526783
abbrev w43 : ℕ := 33553407
abbrev w44 : ℕ := 9404416
abbrev w45 : ℕ := 16220655
abbrev w46 : ℕ := 8388608
def t6 : BT := (.nd (.nd (.nd (.nd (.nd .lf [3,w7,w2,w1u,w2b] .lf) [3,w7,w2,w1u,w2v] (.nd .lf [3,w25,w3,wy] .lf)) [3,w3a,w3,w8] (.nd (.nd .lf [3,w0,w2,wa,w2w] .lf) [3,w0,w3,32836674] (.nd .lf [3,w0,w21,wy] .lf))) [3,wj,w3,w2x] (.nd (.nd (.nd .lf [3,wj,w21,w8] .lf) [3,w2,wa,w1h,w2b] (.nd .lf [3,wg,w9,wy] .lf)) [3,wg,w1n,w8] (.nd (.nd .lf [3,w5,w9,w3b] .lf) [3,w5,w1n,w1k] (.nd .lf [3,wc,wf,wy] .lf)))) [3,w22,wf,w8] (.nd (.nd (.nd (.nd .lf [3,w3,w8,w3c] .lf) [3,w3,wy,w26] (.nd .lf [3,w9,wf,wy] .lf)) [3,w1n,wf,w8] (.nd (.nd .lf [4,we,w25,w3,w8] .lf) [4,we,w0,w3,w2x] (.nd .lf [4,we,w0,w21,w8] .lf))) [4,we,wg,w9,w8] (.nd (.nd (.nd .lf [4,we,w5,w9,w1k] .lf) [4,we,wc,wf,w8] (.nd .lf [4,we,w3,w8,w26] .lf)) [4,we,w9,wf,w8] (.nd (.nd .lf [4,w7,w0,w2,w6,w2w] .lf) [4,w7,w0,w2,w1u,w8] .lf))))
def t7 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,w7,w2,w4,w1u,w2d] .lf) [4,w7,w2,w15,w1u,w1] (.nd .lf [4,w7,w2,w6,w2w,w9] .lf)) [4,w7,w2,w6,w1h,w2b] (.nd (.nd .lf [4,w7,w2,w6,w1h,w2v] .lf) [4,w7,w2,w1u,w9,w8] (.nd .lf [4,w7,w2,w1u,w2y,w1] .lf))) [4,w7,w2i,w9,w8] (.nd (.nd (.nd .lf [4,w7,w9,w1o,w2e] .lf) [4,w2f,w6,w9,w8] (.nd .lf [4,w1v,w0,w3,wy] .lf)) [4,w1v,wj,w3,w8] (.nd (.nd .lf [4,w3d,w0,w3,w8] .lf) [4,w25,w4,w3,wm] .lf))) [4,w25,wp,w3,w1] (.nd (.nd (.nd (.nd .lf [4,w3a,w4,w3,w1] .lf) [4,979901,w0,w5,w3] (.nd .lf [4,w27,wj,w5,w3] .lf)) [4,w0,w2,wa,w1h,w8] (.nd (.nd .lf [4,w0,w2,wa,w3e] .lf) [4,w0,w2,wa,w3f] (.nd .lf [4,w0,w4,w3,32769024] .lf))) [4,w0,w4,w21,wm] (.nd (.nd (.nd .lf [4,w0,wp,w3,w2j] .lf) [4,w0,wp,w21,w1] (.nd .lf [4,w0,w2k,w3,wm] .lf)) [4,w0,2427970,w3,w1] (.nd (.nd .lf [4,w0,wg,w3,wy] .lf) [4,w0,wg,w18,w8] .lf))))
def t5 : BT := .nd t6 [4,w7,w2,w4,w1u,wk] t7
def t9 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,w0,w5,w3,wy] .lf) [4,w0,w5,w3,32590914] (.nd .lf [4,w0,w5,w3,w3b] .lf)) [4,w0,w5,w18,w1k] (.nd (.nd .lf [4,w0,w5,wf,wy] .lf) [4,w0,wz,w3,wy] (.nd .lf [4,w0,w10,w3,wy] .lf))) [4,w0,w1c,w3,wy] (.nd (.nd (.nd .lf [4,w0,w1c,w18,w8] .lf) [4,w0,w1c,wf,w8] (.nd .lf [4,w0,wd,w3,wy] .lf)) [4,w0,wn,w3,wy] (.nd (.nd .lf [4,w0,wn,wq,wm] .lf) [4,w0,wn,wf,wm] .lf))) [4,w0,w2g,w3,wy] (.nd (.nd (.nd (.nd .lf [4,w0,w2g,w2l,w1] .lf) [4,w0,w2g,wf,w1] (.nd .lf [4,w0,w3,w1i,wy] .lf)) [4,w0,w3,wf,wy] (.nd (.nd .lf [4,w0,w3,wy,w19] .lf) [4,w0,w3,wy,w3g] (.nd .lf [4,w0,w3,wy,w2c] .lf))) [4,w0,w3,wy,32845130] (.nd (.nd (.nd .lf [4,w0,w3,w1o,w3h] .lf) [4,w0,w3,w1o,w3i] (.nd .lf [4,w0,w18,wf,w8] .lf)) [4,w0,wq,wf,wm] (.nd (.nd .lf [4,w0,w2l,wf,w1] .lf) [4,wj,w4,w3,w2j] .lf))))
def t10 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,wj,w2k,w3,w1] .lf) [4,wj,wg,w3,w8] (.nd .lf [4,wj,w5,w1d,w8] .lf)) [4,wj,w5,w3,w8] (.nd (.nd .lf [4,wj,w5,w3,w1k] .lf) [4,wj,w5,wf,w8] (.nd .lf [4,wj,wz,w3,w8] .lf))) [4,wj,w10,w3,w8] (.nd (.nd (.nd .lf [4,wj,wn,w3,w8] .lf) [4,wj,wn,wq,w1] (.nd .lf [4,wj,wn,wf,w1] .lf)) [4,wj,w3,w1i,w8] (.nd (.nd .lf [4,wj,w3,wf,w8] .lf) [4,wj,w3,w8,w19] .lf))) [4,wj,w3,w8,w2c] (.nd (.nd (.nd (.nd .lf [4,wj,wq,wf,w1] .lf) [4,w3j,w5,w3,w8] (.nd .lf [4,w3k,w5,w3,w8] .lf)) [4,w2,w4,wa,w1h,wk] (.nd (.nd .lf [4,w2,w15,wa,w1h,w1] .lf) [4,w2,w6,w9,wy] (.nd .lf [4,w2,w6,w1n,w8] .lf))) [4,w2,w23,w9,w8] (.nd (.nd (.nd .lf [4,w2,wa,w2n,w8] .lf) [4,w2,wa,w9,w1k] (.nd .lf [4,w2,wa,w9,w2b] .lf)) [4,w2,wd,w9,w1k] (.nd (.nd .lf [4,w2,w1w,w1q,w8] .lf) [4,w2,w9,w1q,w8] .lf))))
def t8 : BT := .nd t9 [4,wj,w4,w21,w1] t10
def t4 : BT := .nd t5 [4,w0,w5,w1d,wy] t8
def t13 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,w4,wg,w22,w1] .lf) [4,w4,wg,w9,wm] (.nd .lf [4,w4,wg,w1n,w1] .lf)) [4,w4,w5,w9,w3l] (.nd (.nd .lf [4,w4,w5,w1n,w16] .lf) [4,w4,wd,w1e,wh] (.nd .lf [4,w4,wc,wf,wm] .lf))) [4,w4,w22,wf,w1] (.nd (.nd (.nd .lf [4,w4,w3,w1,w3c] .lf) [4,w4,w3,wm,w26] (.nd .lf [4,w4,w9,wf,wm] .lf)) [4,w4,w1n,wf,w1] (.nd (.nd .lf [4,wp,wg,wc,w1] .lf) [4,wp,wg,w9,w1] (.nd .lf [4,wp,w5,w9,w16] .lf)))) [4,wp,wc,wf,w1] (.nd (.nd (.nd (.nd .lf [4,wp,w3,w1,w26] .lf) [4,wp,w9,wf,w1] (.nd .lf [4,w6,w9,w1x,w1o] .lf)) [4,w2z,w5,w9,w1] (.nd (.nd .lf [4,w2z,wc,w3,w1] .lf) [4,wg,w5,w9,wm] (.nd .lf [4,wg,w5,w1n,w1] .lf))) [4,wg,w1c,w9,w1] (.nd (.nd (.nd .lf [4,wg,wc,w3,wm] .lf) [4,wg,wc,w18,w1] (.nd .lf [4,wg,w22,w3,w1] .lf)) [4,w5,wc,w3,wy] (.nd (.nd .lf [4,w5,w22,w3,w8] .lf) [4,w5,w3,w9,wy] .lf))))
def t14 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,w5,w3,w3m,w8] .lf) [4,w5,w3,w14,wy] (.nd .lf [4,w5,w18,w9,w8] .lf)) [4,w5,w9,wq,wm] (.nd (.nd .lf [4,w5,w9,w2l,w1] .lf) [4,w5,w1n,wq,w1] (.nd .lf [4,w1c,wc,w3,w8] .lf))) [4,wc,wn,w3,wm] (.nd (.nd (.nd .lf [4,wc,w2g,w3,w1] .lf) [4,w22,wn,w3,w1] (.nd .lf [5,31,w0,w5,w3,wy] .lf)) [5,31,wj,w5,w3,w8] (.nd (.nd .lf [5,31,w4,wd,w11,wh] .lf) [5,992,w0,w5,w3,wy] .lf))) [5,992,wj,w5,w3,w8] (.nd (.nd (.nd (.nd .lf [5,992,w4,wd,w12,wh] .lf) [5,wo,w2,w4,wb,wt] (.nd .lf [5,wo,w2,w15,wa,w5,w1] .lf)) [5,wo,w2,w6,w9,w8] (.nd (.nd .lf [5,wo,w4,wd,w3,wh] .lf) [5,wo,wl,w1r,w5,w3] (.nd .lf [5,wo,w6,wc,w3,wh] .lf))) [5,we,w1v,w0,w3,w8] (.nd (.nd (.nd .lf [5,we,w25,w4,w3,w1] .lf) [5,we,w27,w0,w5,w3] (.nd .lf [5,we,w0,w4,w3,w2j] .lf)) [5,we,w0,w4,w21,w1] (.nd (.nd .lf [5,we,w0,w2k,w3,w1] .lf) [5,we,w0,wg,w3,w8] .lf))))
def t12 : BT := .nd t13 [4,w5,w3,w1n,w8] t14
def t16 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,we,w0,w5,w3,w8] .lf) [5,we,w0,w5,w3,wy] (.nd .lf [5,we,w0,w5,w3,w1k] .lf)) [5,we,w0,w5,w18,w8] (.nd (.nd .lf [5,we,w0,w5,wf,w8] .lf) [5,we,w0,wz,w3,w8] (.nd .lf [5,we,w0,w10,w3,w8] .lf))) [5,we,w0,w1c,w3,w8] (.nd (.nd (.nd .lf [5,we,w0,wd,w3,w8] .lf) [5,we,w0,wn,w3,w8] (.nd .lf [5,we,w0,wn,wq,w1] .lf)) [5,we,w0,wn,wf,w1] (.nd (.nd .lf [5,we,w0,w3,w1i,w8] .lf) [5,we,w0,w3,wf,w8] .lf))) [5,we,w0,w3,w8,w19] (.nd (.nd (.nd (.nd .lf [5,we,w0,w3,w8,w2c] .lf) [5,we,w0,wq,wf,w1] (.nd .lf [5,we,wj,w5,w3,w8] .lf)) [5,we,w2,w6,w9,w8] (.nd (.nd .lf [5,we,w4,wg,wc,w1] .lf) [5,we,w4,wg,w9,w1] (.nd .lf [5,we,w4,w5,w9,w16] .lf))) [5,we,w4,wc,wf,w1] (.nd (.nd (.nd .lf [5,we,w4,w3,w1,w26] .lf) [5,we,w4,w9,wf,w1] (.nd .lf [5,we,wg,w5,w9,w1] .lf)) [5,we,wg,wc,w3,w1] (.nd (.nd .lf [5,we,w5,wc,w3,w8] .lf) [5,we,w5,w3,w9,w8] .lf))))
def t17 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,we,w5,w9,wq,w1] .lf) [5,we,wc,wn,w3,w1] (.nd .lf [5,w3n,w0,w5,w3,w8] .lf)) [5,w3o,w0,w5,w3,w8] (.nd (.nd .lf [5,w3p,w0,w5,w3,w8] .lf) [5,w3q,w0,w5,w3,w8] (.nd .lf [5,w7,w2m,w2,w9,w8] .lf))) [5,w7,w25,w2,w3,w8] (.nd (.nd (.nd .lf [5,w7,w27,w2,w6,w9] .lf) [5,w7,w0,w2,w4,w1u,w1] (.nd .lf [5,w7,w0,w2,w6,w1h,w8] .lf)) [5,w7,w0,w2,w6,w3e] (.nd (.nd .lf [5,w7,w0,w2,w6,w3f] .lf) [5,w7,w0,w2,w3,w2x] .lf))) [5,w7,w0,w2,w21,w8] (.nd (.nd (.nd (.nd .lf [5,w7,w0,w2i,w3,w8] .lf) [5,w7,w0,wg,wu,w8] (.nd .lf [5,w7,w0,wg,wr,w8] .lf)) [5,w7,w0,w5,w3,wy] (.nd (.nd .lf [5,w7,w0,w5,w30,w8] .lf) [5,w7,w0,w31,w3,w8] (.nd .lf [5,w7,w0,w13,wu,w8] .lf))) [5,w7,w0,w13,wf,w8] (.nd (.nd (.nd .lf [5,w7,w0,wv,wr,w8] .lf) [5,w7,w0,wv,wf,w8] (.nd .lf [5,w7,w0,w3,w1o,w2e] .lf)) [5,w7,w0,w3,w1o,w2c] (.nd (.nd .lf [5,w7,w0,w3,w2e,w2c] .lf) [5,w7,w0,wu,wr,w8] .lf))))
def t15 : BT := .nd t16 [5,we,w5,w3,w14,w8] t17
def t11 : BT := .nd t12 [5,we,w0,w5,w1d,w8] t15
def t3 : BT := .nd t4 [4,w4,wg,wc,wm] t11
def t21 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w7,w0,wr,wf,w8] .lf) [5,w7,wj,w5,w3,w8] (.nd .lf [5,w7,w32,w5,w3,w8] .lf)) [5,w7,w2,w2o,w6,wc,w1] (.nd (.nd .lf [5,w7,w2,w4,w6,w1h,wk] .lf) [5,w7,w2,w4,w6,w1h,w2d] (.nd .lf [5,w7,w2,w4,w1u,w9,w1] .lf))) [5,w7,w2,w4,w1e,wt] (.nd (.nd (.nd .lf [5,w7,w2,w15,w6,w1h,w1] .lf) [5,w7,w2,w15,w28,w5,w1] (.nd .lf [5,w7,w2,w6,w3r,w2p,w1] .lf)) [5,w7,w2,w6,w1h,w9,w8] (.nd (.nd .lf [5,w7,w2,w6,w1h,w2y,w1] .lf) [5,w7,w2,w6,w1h,w8] (.nd .lf [5,w7,w2,w6,w2n,w8] .lf)))) [5,w7,w2,w6,w9,w8] (.nd (.nd (.nd (.nd .lf [5,w7,w2,w6,w9,w1k] .lf) [5,w7,w2,w6,w9,w2b] (.nd .lf [5,w7,w2,w6,w9,w2v] .lf)) [5,w7,w2,w6,w1j,w8] (.nd (.nd .lf [5,w7,w2,wa,w9,w8] .lf) [5,w7,w2,wg,w9,w8] (.nd .lf [5,w7,w2,ww,wc,w8] .lf))) [5,w7,w2,ww,w9,w8] (.nd (.nd (.nd .lf [5,w7,w2,w5,w9,w1k] .lf) [5,w7,w2,wc,wf,w8] (.nd .lf [5,w7,w2,w3,w8,w26] .lf)) [5,w7,w2,w3,wt,w33] (.nd (.nd .lf [5,w7,w2,w9,wf,w8] .lf) [5,w7,w2,w9,w1m,w8] .lf))))
def t22 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w7,w2,w9,w8,w2e] .lf) [5,w7,w2,w9,wt,w19] (.nd .lf [5,w7,w1y,w15,w1a,w5,w1] .lf)) [5,w7,w1z,w15,w1b,w5,w1] (.nd (.nd .lf [5,w7,w3s,w15,w6,w5,w1] .lf) [5,w7,w2i,w4,w9,w1] (.nd .lf [5,w7,w17,w4,w5,w1e] .lf))) [5,w7,w4,w6,w1e,wh] (.nd (.nd (.nd .lf [5,w7,w4,w1r,w5,w1e] .lf) [5,w7,w4,w5,w1e,wh] (.nd .lf [5,w7,w4,w5,w1e,wt] .lf)) [5,w7,w4,w9,wh,wt] (.nd (.nd .lf [5,w7,wi,w6,wc,w8] .lf) [5,w7,wi,w6,w9,w8] .lf))) [5,w7,wi,wg,wc,w1] (.nd (.nd (.nd (.nd .lf [5,w7,wi,wg,w9,w1] .lf) [5,w7,wi,ww,wc,w1] (.nd .lf [5,w7,wi,ww,w9,w1] .lf)) [5,w7,w6,wg,w9,w8] (.nd (.nd .lf [5,w7,w6,w5,w9,w1k] .lf) [5,w7,w6,wc,wf,w8] (.nd .lf [5,w7,w6,w3,wh,w33] .lf))) [5,w7,w6,w9,wf,w8] (.nd (.nd (.nd .lf [5,w7,w6,w9,w1f,w8] .lf) [5,w7,w6,w9,wh,w8] (.nd .lf [5,w7,w6,w9,wh,w19] .lf)) [5,w7,w6,w9,w8,w1o] (.nd (.nd .lf [5,w7,wg,ww,wc,w1] .lf) [5,w7,wg,ww,w9,w1] .lf))))
def t20 : BT := .nd t21 [5,w7,w2,w9,w8,wt] t22
def t24 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w7,wg,wc,wr,w1] .lf) [5,w7,wg,w13,w9,w1] (.nd .lf [5,w7,wg,wv,w9,w1] .lf)) [5,w7,w5,w9,wh,wt] (.nd (.nd .lf [5,w7,wc,w3,wh,wt] .lf) [5,w7,wc,wu,wr,w1] (.nd .lf [5,w7,w13,wv,w9,w1] .lf))) [5,w2f,w0,w6,w3,w8] (.nd (.nd (.nd .lf [5,w2f,w0,w5,w3,w8] .lf) [5,w2f,w4,w6,w9,w1] (.nd .lf [5,w3t,w0,w2,w3,w8] .lf)) [5,w1v,w0,w4,w3,wm] (.nd (.nd .lf [5,w1v,w0,wp,w3,w1] .lf) [5,w1v,wj,w4,w3,w1] .lf))) [5,w3d,w0,w4,w3,w1] (.nd (.nd (.nd (.nd .lf [5,w3u,w0,w2,w3,w8] .lf) [5,w25,w2,w4,wb,w1] (.nd .lf [5,w27,w0,w2,wa,w3] .lf)) [5,w27,w0,w2,wd,w3] (.nd (.nd .lf [5,w0,wj,w5,w3,w8] .lf) [5,w0,1047551,w4,w5,w3] (.nd .lf [5,w0,w1g,wp,w5,w3] .lf))) [5,w0,w3v,w5,w3,w8] (.nd (.nd (.nd .lf [5,w0,w2,w2o,w6,wd,w1] .lf) [5,w0,w2,w2o,wa,w5,w1] (.nd .lf [5,w0,w2,w4,w28,wd,w1] .lf)) [5,w0,w2,w4,wa,w1s,w1] (.nd (.nd .lf [5,w0,w2,w4,wa,w3w] .lf) [5,w0,w2,w4,wa,w1h,w1] .lf))))
def t25 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w0,w2,w4,12745860,w1] .lf) [5,w0,w2,w4,wb,w3y] (.nd .lf [5,w0,w2,w4,wb,w2j] .lf)) [5,w0,w2,w4,17595920,w1] (.nd (.nd .lf [5,w0,w2,w2k,wb,w1] .lf) [5,w0,w2,w6,w20,w8] (.nd .lf [5,w0,w2,w6,w3,wy] .lf))) [5,w0,w2,w6,w18,w8] (.nd (.nd (.nd .lf [5,w0,w2,w28,w3,w8] .lf) [5,w0,w2,w23,w3,w8] (.nd .lf [5,w0,w2,wa,w3z,w1] .lf)) [5,w0,w2,wa,wn,w8] (.nd (.nd .lf [5,w0,w2,wa,w1d,w8] .lf) [5,w0,w2,wa,w2q,w8] .lf))) [5,w0,w2,wa,w3,w8] (.nd (.nd (.nd (.nd .lf [5,w0,w2,wa,w3,w1k] .lf) [5,w0,w2,wa,w3,w2b] (.nd .lf [5,w0,w2,wa,wb,w8] .lf)) [5,w0,w2,wa,w9,w8] (.nd (.nd .lf [5,w0,w2,wa,wu,w8] .lf) [5,w0,w2,wa,wr,w8] (.nd .lf [5,w0,w2,wa,w2h,w8] .lf))) [5,w0,w2,ww,wd,w8] (.nd (.nd (.nd .lf [5,w0,w2,ww,wb,w8] .lf) [5,w0,w2,w24,w5,w8] (.nd .lf [5,w0,w2,w24,w3,w8] .lf)) [5,w0,w2,w5,w3,wy] (.nd (.nd .lf [5,w0,w2,w5,w18,w8] .lf) [5,w0,w2,w1s,w3,w8] .lf))))
def t23 : BT := .nd t24 [5,w0,w2,w4,wa,w3x] t25
def t19 : BT := .nd t20 [5,w7,wg,wc,wu,w1] t23
def t28 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w0,w2,wd,w1d,w8] .lf) [5,w0,w2,wd,w3,w8] (.nd .lf [5,w0,w2,wd,w3,w1k] .lf)) [5,w0,w2,wd,wb,w8] (.nd (.nd .lf [5,w0,w2,wd,wu,w8] .lf) [5,w0,w2,wd,wf,w8] (.nd .lf [5,w0,w2,wd,w1q,w8] .lf))) [5,w0,w2,wn,wb,w8] (.nd (.nd (.nd .lf [5,w0,w2,w20,w3,w8] .lf) [5,w0,w2,w3,w2h,w8] (.nd .lf [5,w0,w2,w3,w34,w8] .lf)) [5,w0,w2,w3,w1q,w8] (.nd (.nd .lf [5,w0,w2,w3,w35,w8] .lf) [5,w0,w2,w3,w8,w2r] (.nd .lf [5,w0,w2,w3,w8,w3h] .lf)))) [5,w0,w2,w3,w8,w36] (.nd (.nd (.nd (.nd .lf [5,w0,w2,w3,w8,w3i] .lf) [5,w0,w2,wb,wr,w8] (.nd .lf [5,w0,w2,wb,wf,w8] .lf)) [5,w0,w2,wb,w8,wt] (.nd (.nd .lf [5,w0,w2,wb,w8,w19] .lf) [5,w0,w2i,w4,wb,w1] (.nd .lf [5,w0,w17,wd,w3,w8] .lf))) [5,w0,w4,w6,w3,w40] (.nd (.nd (.nd .lf [5,w0,w4,w6,w1e,wh] .lf) [5,w0,w4,wa,w41,w1] (.nd .lf [5,w0,w4,wg,w5,wm] .lf)) [5,w0,w4,wg,w1c,w1] (.nd (.nd .lf [5,w0,w4,wg,w3,wm] .lf) [5,w0,w4,wg,w18,w1] .lf))))
def t29 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w0,w4,w5,w3,wm] .lf) [5,w0,w4,w5,w3,32508928] (.nd .lf [5,w0,w4,w5,w3,32523264] .lf)) [5,w0,w4,w5,w3,w40] (.nd (.nd .lf [5,w0,w4,w5,w3,wy] .lf) [5,w0,w4,w5,w3,w3l] (.nd .lf [5,w0,w4,w5,w3,w2s] .lf))) [5,w0,w4,w5,w12,wm] (.nd (.nd (.nd .lf [5,w0,w4,w5,w11,wm] .lf) [5,w0,w4,w5,w1e,wh] (.nd .lf [5,w0,w4,w5,w18,w16] .lf)) [5,w0,w4,w5,wq,wm] (.nd (.nd .lf [5,w0,w4,w5,wf,wm] .lf) [5,w0,w4,wz,w3,wm] .lf))) [5,w0,w4,w10,w3,wm] (.nd (.nd (.nd (.nd .lf [5,w0,w4,w1c,w3,wm] .lf) [5,w0,w4,w1c,w18,w1] (.nd .lf [5,w0,w4,w1c,wf,w1] .lf)) [5,w0,w4,wd,w3,wm] (.nd (.nd .lf [5,w0,w4,wn,w3,wm] .lf) [5,w0,w4,w3,w1i,wm] (.nd .lf [5,w0,w4,w3,wf,wm] .lf))) [5,w0,w4,w3,wm,w19] (.nd (.nd (.nd .lf [5,w0,w4,w3,wm,w3g] .lf) [5,w0,w4,w3,wh,w2r] (.nd .lf [5,w0,w4,w3,wh,w36] .lf)) [5,w0,w4,w18,wf,w1] (.nd (.nd .lf [5,w0,w4,wb,wh,wt] .lf) [5,w0,w4,wb,wh,w19] .lf))))
def t27 : BT := .nd t28 [5,w0,w4,w5,w1d,wm] t29
def t31 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w0,wp,wg,w3,w1] .lf) [5,w0,wp,w5,w1d,w1] (.nd .lf [5,w0,wp,w5,w3,w1] .lf)) [5,w0,wp,w5,w3,wm] (.nd (.nd .lf [5,w0,wp,w5,w3,w8] .lf) [5,w0,wp,w5,w3,wy] (.nd .lf [5,w0,wp,w5,w3,w16] .lf))) [5,w0,wp,w5,w3,wk] (.nd (.nd (.nd .lf [5,w0,wp,w5,w12,w1] .lf) [5,w0,wp,w5,w11,w1] (.nd .lf [5,w0,wp,w5,w18,w1] .lf)) [5,w0,wp,w5,wb,w1] (.nd (.nd .lf [5,w0,wp,w5,wq,w1] .lf) [5,w0,wp,w5,w2l,w1] .lf))) [5,w0,wp,w5,wf,w1] (.nd (.nd (.nd (.nd .lf [5,w0,wp,wz,w3,w1] .lf) [5,w0,wp,w10,w3,w1] (.nd .lf [5,w0,wp,w1c,w3,w1] .lf)) [5,w0,wp,wd,w3,w1] (.nd (.nd .lf [5,w0,wp,wn,w3,w1] .lf) [5,w0,wp,w2g,w3,w1] (.nd .lf [5,w0,wp,w3,w1i,w1] .lf))) [5,w0,wp,w3,wf,w1] (.nd (.nd (.nd .lf [5,w0,wp,w3,w1,w19] .lf) [5,w0,2174018,w5,w3,w1] (.nd .lf [5,w0,2182210,w5,w3,w1] .lf)) [5,w0,2190402,w5,w3,w1] (.nd (.nd .lf [5,w0,wl,w5,w30,w1] .lf) [5,w0,wl,w31,w3,w1] .lf))))
def t32 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w0,wl,wv,wf,w1] .lf) [5,w0,wl,w3,wt,w19] (.nd .lf [5,w0,wl,wr,wf,w1] .lf)) [5,w0,3214402,w5,w3,w1] (.nd (.nd .lf [5,w0,wi,w6,wd,w8] .lf) [5,w0,wi,w6,w20,w1] (.nd .lf [5,w0,wi,w6,wb,w8] .lf))) [5,w0,wi,w6,w29,w1] (.nd (.nd (.nd .lf [5,w0,wi,wa,w5,w8] .lf) [5,w0,wi,wa,w13,w1] (.nd .lf [5,w0,wi,wa,wn,w1] .lf)) [5,w0,wi,wa,w3,w8] (.nd (.nd .lf [5,w0,wi,wa,wu,w1] .lf) [5,w0,wi,wa,wq,w1] .lf))) [5,w0,wi,wg,wd,w1] (.nd (.nd (.nd (.nd .lf [5,w0,wi,wg,wb,w1] .lf) [5,w0,wi,ww,wd,w1] (.nd .lf [5,w0,wi,ww,wb,w1] .lf)) [5,w0,wi,w24,w5,w1] (.nd (.nd .lf [5,w0,wi,w24,w3,w1] .lf) [5,w0,wi,w5,wb,w8] (.nd .lf [5,w0,wi,w5,w29,w1] .lf))) [5,w0,wi,wd,w3,w8] (.nd (.nd (.nd .lf [5,w0,wi,wd,wu,w1] .lf) [5,w0,wi,wd,wq,w1] (.nd .lf [5,w0,wi,w13,wb,w1] .lf)) [5,w0,wi,wn,wb,w1] (.nd (.nd .lf [5,w0,wi,w20,w3,w1] .lf) [5,w0,w6,w5,w3,wy] .lf))))
def t30 : BT := .nd t31 [5,w0,wl,wv,wr,w1] t32
def t26 : BT := .nd t27 [5,w0,wp,wg,w5,w1] t30
def t18 : BT := .nd t19 [5,w0,w2,w1c,w3,w8] t26
def t2 : BT := .nd t3 [5,w7,w0,wu,wf,w8] t18
def t37 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w0,w6,wd,wf,w8] .lf) [5,w0,w6,w20,wf,w1] (.nd .lf [5,w0,w6,w3,w1x,w1o] .lf)) [5,w0,w6,wb,wf,w8] (.nd (.nd .lf [5,w0,w6,wb,wh,w8] .lf) [5,w0,w6,w29,wf,w1] (.nd .lf [5,w0,w1b,w10,w3,w8] .lf))) [5,w0,w1a,wz,w3,w8] (.nd (.nd (.nd .lf [5,w0,w28,w5,w3,w8] .lf) [5,w0,wa,w5,wr,w8] (.nd .lf [5,w0,wa,w13,wn,w1] .lf)) [5,w0,wa,wv,w3,w8] (.nd (.nd .lf [5,w0,wa,w3,wu,w8] .lf) [5,w0,wa,w3,w1f,w8] (.nd .lf [5,w0,wa,w3,wh,w8] .lf)))) [5,w0,wa,w3,w8,w1o] (.nd (.nd (.nd (.nd .lf [5,w0,wa,wu,wq,w1] .lf) [5,w0,w2z,w5,w3,w1] (.nd .lf [5,w0,wg,ww,wd,w1] .lf)) [5,w0,wg,ww,wb,w1] (.nd (.nd .lf [5,w0,wg,w5,w3,wm] .lf) [5,w0,wg,w5,w18,w1] (.nd .lf [5,w0,wg,w1c,w3,w1] .lf))) [5,w0,w24,w5,wr,w1] (.nd (.nd (.nd .lf [5,w0,w24,wv,w3,w1] .lf) [5,w0,w5,w1c,w3,w8] (.nd .lf [5,w0,w5,wn,w3,wm] .lf)) [5,w0,w5,w2g,w3,w1] (.nd (.nd .lf [5,w0,w5,w3,w18,w8] .lf) [5,w0,w5,w3,wq,wm] .lf))))
def t38 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w0,w5,w3,31364029,w1] .lf) [5,w0,w5,w3,31388605,w1] (.nd .lf [5,w0,w5,w3,w1l,wm] .lf)) [5,w0,w5,w3,w1,wy] (.nd (.nd .lf [5,w0,w5,w3,wm,w8] .lf) [5,w0,w5,w3,wm,wy] (.nd .lf [5,w0,w5,w3,w8,wy] .lf))) [5,w0,w5,w3,w8,w42] (.nd (.nd (.nd .lf [5,w0,w5,w3,w8,w43] .lf) [5,w0,w5,w3,wy] (.nd .lf [5,w0,w5,w3,w1x,w1o] .lf)) [5,w0,w5,w18,wq,w1] (.nd (.nd .lf [5,w0,w5,wb,wr,w8] .lf) [5,w0,w5,wb,wh,w8] .lf))) [5,w0,w5,w29,wr,w1] (.nd (.nd (.nd (.nd .lf [5,w0,w1c,wn,w3,w1] .lf) [5,w0,wd,wv,w3,w8] (.nd .lf [5,w0,wd,w3,wu,w8] .lf)) [5,w0,wd,w3,w1f,w8] (.nd (.nd .lf [5,w0,wd,w3,wh,w8] .lf) [5,w0,wd,w3,w8,w1o] (.nd .lf [5,w0,wd,wu,wq,w1] .lf))) [5,w0,w13,wn,wb,w1] (.nd (.nd (.nd .lf [5,w0,w20,wv,w3,w1] .lf) [5,wj,w1g,w4,w5,w3] (.nd .lf [5,wj,w2,w6,w3,w8] .lf)) [5,wj,w2,w5,w3,w8] (.nd (.nd .lf [5,wj,w4,wg,w5,w1] .lf) [5,wj,w4,wg,w3,w1] .lf))))
def t36 : BT := .nd t37 [5,w0,w5,w3,w2l,w1] t38
def t40 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,wj,w4,w5,w3,w1] .lf) [5,wj,w4,w5,w3,wm] (.nd .lf [5,wj,w4,w5,w3,w8] .lf)) [5,wj,w4,w5,w3,w16] (.nd (.nd .lf [5,wj,w4,w5,w3,wk] .lf) [5,wj,w4,w5,w3,w2s] (.nd .lf [5,wj,w4,w5,w12,w1] .lf))) [5,wj,w4,w5,w11,w1] (.nd (.nd (.nd .lf [5,wj,w4,w5,wq,w1] .lf) [5,wj,w4,w5,wf,w1] (.nd .lf [5,wj,w4,wz,w3,w1] .lf)) [5,wj,w4,w10,w3,w1] (.nd (.nd .lf [5,wj,w4,wn,w3,w1] .lf) [5,wj,w4,w3,w1i,w1] .lf))) [5,wj,w4,w3,wf,w1] (.nd (.nd (.nd (.nd .lf [5,wj,w4,w3,w1,w19] .lf) [5,wj,w6,w5,w3,w8] (.nd .lf [5,wj,wg,w5,w3,w1] .lf)) [5,wj,w5,wn,w3,w1] (.nd (.nd .lf [5,wj,w5,w3,wq,w1] .lf) [5,wj,w5,w3,w1l,w1] (.nd .lf [5,wj,w5,w3,w1,w8] .lf))) [5,wj,w5,w3,w8] (.nd (.nd (.nd .lf [5,w32,wl,w5,w3,w1] .lf) [5,w3j,w4,w5,w3,w1] (.nd .lf [5,w3k,w4,w5,w3,w1] .lf)) [5,wx,w2,w6,wb,w8] (.nd (.nd .lf [5,wx,w2,w6,w9,w8] .lf) [5,wx,w2,w5,wb,w8] .lf))))
def t41 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,wx,w17,w5,w3,w8] .lf) [5,w37,w6,w5,w9,w1] (.nd .lf [5,w37,w6,wc,w3,w1] .lf)) [5,w2,w4,w6,wd,w14,wk] (.nd (.nd .lf [5,w2,w4,w6,wc,wm] .lf) [5,w2,w4,w6,w22,w1] (.nd .lf [5,w2,w4,w6,w9,wm] .lf))) [5,w2,w4,w6,w1n,w1] (.nd (.nd (.nd .lf [5,w2,w4,w6,w1j,ws] .lf) [5,w2,w4,w6,w1j,w2t] (.nd .lf [5,w2,w4,w6,w1j,wk] .lf)) [5,w2,w4,w6,w1j,w2d] (.nd (.nd .lf [5,w2,w4,w23,wc,w1] .lf) [5,w2,w4,w23,w9,w1] .lf))) [5,w2,w4,wa,w5,w14,wk] (.nd (.nd (.nd (.nd .lf [5,w2,w4,wa,w44,w1] .lf) [5,w2,w4,wa,w2n,w1] (.nd .lf [5,w2,w4,wa,w9,w16] .lf)) [5,w2,w4,wa,w9,wk] (.nd (.nd .lf [5,w2,w4,w5,w1j,w2t] .lf) [5,w2,w4,w1s,wb,w1] (.nd .lf [5,w2,w4,wd,w1e,w1] .lf))) [5,w2,w4,wd,w9,w16] (.nd (.nd (.nd .lf [5,w2,w4,wc,w1q,w1] .lf) [5,w2,w4,w1w,w1q,w1] (.nd .lf [5,w2,w4,w3,w2r,wk] .lf)) [5,w2,w4,wb,w1,w26] (.nd (.nd .lf [5,w2,w4,wb,wt,wk] .lf) [5,w2,w4,w9,w1q,w1] .lf))))
def t39 : BT := .nd t40 [5,wx,w2,wd,w3,w8] t41
def t35 : BT := .nd t36 [5,wj,w4,w5,w1d,w1] t39
def t44 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w2,wp,w6,wc,w1] .lf) [5,w2,wp,w6,w9,w1] (.nd .lf [5,w2,wl,w6,wc,w8] .lf)) [5,w2,wl,w6,w9,w8] (.nd (.nd .lf [5,w2,w15,w6,wd,w1,w14] .lf) [5,w2,w15,wa,w5,w1,w14] (.nd .lf [5,w2,w15,wa,wc,w1] .lf))) [5,w2,w15,wa,w9,w1] (.nd (.nd (.nd .lf [5,w2,w6,wa,w9,w8] .lf) [5,w2,w6,w5,w9,wm] (.nd .lf [5,w2,w6,w5,w1n,w1] .lf)) [5,w2,w6,w5,w1j,w2d] (.nd (.nd .lf [5,w2,w6,w1c,w9,w1] .lf) [5,w2,w6,wd,w9,w8] (.nd .lf [5,w2,w6,wd,w2a,w1] .lf)))) [5,w2,w6,wc,w3,wm] (.nd (.nd (.nd (.nd .lf [5,w2,w6,wc,w18,w1] .lf) [5,w2,w6,wc,wb,w16] (.nd .lf [5,w2,w6,w22,w3,w1] .lf)) [5,w2,w6,w1w,w2a,w1] (.nd (.nd .lf [5,w2,w6,wb,w9,w8] .lf) [5,w2,w6,wb,w2a,w1] (.nd .lf [5,w2,w6,w9,w1j,w8] .lf))) [5,w2,w6,w9,ws,w8] (.nd (.nd (.nd .lf [5,w2,w6,w9,w8,w1x] .lf) [5,w2,w6,w9,w8,w1p] (.nd .lf [5,w2,w6,w1j,w2a,w1] .lf)) [5,w2,w23,w5,w9,w1] (.nd (.nd .lf [5,w2,w23,wc,w3,w1] .lf) [5,w2,wa,wc,wn,w1] .lf))))
def t45 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w2,wa,wv,w9,w1] .lf) [5,w2,wa,w3,w9,w8] (.nd .lf [5,w2,wa,w3,w14,w8] .lf)) [5,w2,wa,w9,wq,w1] (.nd (.nd .lf [5,w2,w5,wb,w9,w8] .lf) [5,w2,wd,wc,w3,w8] (.nd .lf [5,w2,wd,w1w,w3,w8] .lf))) [5,w2,wd,wv,w9,w1] (.nd (.nd (.nd .lf [5,w2,wd,w3,w9,w8] .lf) [5,w2,wd,w3,w14,w8] (.nd .lf [5,w2,wd,w9,wq,w1] .lf)) [5,w2,wc,wn,wb,w1] (.nd (.nd .lf [5,w2,wc,wb,wr,w1] .lf) [5,w1t,w6,w5,w9,ws] .lf))) [5,w1t,w6,wc,w3,ws] (.nd (.nd (.nd (.nd .lf [5,2065408,w4,w5,w3,w1] .lf) [5,w17,w4,w5,w1e,w1] (.nd .lf [5,w17,w4,w5,wb,wk] .lf)) [5,w17,w4,wz,w11,w1] (.nd (.nd .lf [5,w17,w4,w10,w12,w1] .lf) [5,w17,w4,w1s,w3,w1] (.nd .lf [5,w17,w4,wd,w3,wk] .lf))) [5,w4,w6,wb,wh,wk] (.nd (.nd (.nd .lf [5,w4,w6,w9,ws,wh] .lf) [5,w4,wa,w3,wh,wk] (.nd .lf [5,w4,w5,wc,w3,wm] .lf)) [5,w4,w5,w22,w3,w1] (.nd (.nd .lf [5,w4,w5,w3,w9,wm] .lf) [5,w4,w5,w3,w1n,w1] .lf))))
def t43 : BT := .nd t44 [5,w2,wa,wc,wr,w1] t45
def t47 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w4,w5,w3,w1,w2s] .lf) [5,w4,w5,w3,wm,w14] (.nd .lf [5,w4,w5,w3,wm,wk] .lf)) [5,w4,w5,w3,wm,w2s] (.nd (.nd .lf [5,w4,w5,w18,w9,w1] .lf) [5,w4,w5,wb,wh,wk] (.nd .lf [5,w4,w1c,wc,w3,w1] .lf))) [5,w4,wd,w3,wh,wk] (.nd (.nd (.nd .lf [5,wp,w5,wc,w3,w1] .lf) [5,wp,w5,w3,w9,w1] (.nd .lf [5,wp,w5,w3,w1,w14] .lf)) [5,wp,w5,w3,w1,wk] (.nd (.nd .lf [5,wl,wi,w6,wc,w1] .lf) [5,wl,wi,w6,w9,w1] .lf))) [5,wl,w6,w5,w9,w16] (.nd (.nd (.nd (.nd .lf [5,wl,w6,wc,wf,w1] .lf) [5,wl,w6,w9,wf,w1] (.nd .lf [5,wl,w1r,w5,w3,wk] .lf)) [5,wl,w5,w3,wt,wk] (.nd (.nd .lf [5,w6,w5,wb,w9,w8] .lf) [5,w6,w5,w9,w29,w1] (.nd .lf [5,w6,w5,w9,w38,w1] .lf))) [5,w6,w5,w9,ws,wh] (.nd (.nd (.nd .lf [5,w6,wd,wc,w3,w8] .lf) [5,w6,wc,w20,w3,w1] (.nd .lf [5,w6,wc,w3,w38,w1] .lf)) [5,w6,wc,w3,ws,wh] (.nd (.nd .lf [6,31,992,w2,w4,wb,wt] .lf) [6,31,992,w2,w15,wa,w5,w1] .lf))))
def t48 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,31,992,w4,wd,w3,wh] .lf) [6,31,992,wl,w1r,w5,w3] (.nd .lf [6,31,992,w6,wc,w3,wh] .lf)) [6,31,we,w0,w5,w3,w8] (.nd (.nd .lf [6,31,w7,w2,w4,w11,wt] .lf) [6,31,w7,w2,w15,w1a,w5,w1] (.nd .lf [6,31,w7,w2,w6,w9,w8] .lf))) [6,31,w7,w1z,w15,w6,w5,w1] (.nd (.nd (.nd .lf [6,31,w7,w17,w4,w5,w11] .lf) [6,31,w7,w4,w6,w11,wh] (.nd .lf [6,31,w7,w4,w1r,w5,w11] .lf)) [6,31,w7,w4,w5,w11,wh] (.nd (.nd .lf [6,31,w7,w4,w5,w11,wt] .lf) [6,31,w0,w2,w4,w1a,wd,w1] .lf))) [6,31,w0,w2,w4,wa,w10,w1] (.nd (.nd (.nd (.nd .lf [6,31,w0,w2,w1a,w3,w8] .lf) [6,31,w0,w2,wa,w3,w8] (.nd .lf [6,31,w0,w2,w10,w3,w8] .lf)) [6,31,w0,w2,wd,w3,w8] (.nd (.nd .lf [6,31,w0,w4,w6,w11,wh] .lf) [6,31,w0,w4,w5,w3,wm] (.nd .lf [6,31,w0,w4,w5,w11,wh] .lf))) [6,31,w0,wp,w5,w3,w1] (.nd (.nd (.nd .lf [6,31,w0,w6,w10,w3,w8] .lf) [6,31,w0,w1a,w5,w3,w8] (.nd .lf [6,31,wj,w4,w5,w3,w1] .lf)) [6,31,w2,w4,w10,wb,w1] (.nd (.nd .lf [6,31,w2,w4,wd,w11,w1] .lf) [6,31,w17,w4,w5,w11,w1] .lf))))
def t46 : BT := .nd t47 [6,31,992,w2,w6,w9,w8] t48
def t42 : BT := .nd t43 [5,w4,w5,w3,w1,w3m] t46
def t34 : BT := .nd t35 [5,w2,w4,w1j,w1q,w1] t42
def t52 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,992,we,w0,w5,w3,w8] .lf) [6,992,w7,w2,w4,w12,wt] (.nd .lf [6,992,w7,w2,w15,w1b,w5,w1] .lf)) [6,992,w7,w2,w6,w9,w8] (.nd (.nd .lf [6,992,w7,w1y,w15,w6,w5,w1] .lf) [6,992,w7,w17,w4,w5,w12] (.nd .lf [6,992,w7,w4,w6,w12,wh] .lf))) [6,992,w7,w4,w1r,w5,w12] (.nd (.nd (.nd .lf [6,992,w7,w4,w5,w12,wh] .lf) [6,992,w7,w4,w5,w12,wt] (.nd .lf [6,992,w0,w2,w4,w1b,wd,w1] .lf)) [6,992,w0,w2,w4,wa,wz,w1] (.nd (.nd .lf [6,992,w0,w2,w1b,w3,w8] .lf) [6,992,w0,w2,wa,w3,w8] (.nd .lf [6,992,w0,w2,wz,w3,w8] .lf)))) [6,992,w0,w2,wd,w3,w8] (.nd (.nd (.nd (.nd .lf [6,992,w0,w4,w6,w12,wh] .lf) [6,992,w0,w4,w5,w3,wm] (.nd .lf [6,992,w0,w4,w5,w12,wh] .lf)) [6,992,w0,wp,w5,w3,w1] (.nd (.nd .lf [6,992,w0,w6,wz,w3,w8] .lf) [6,992,w0,w1b,w5,w3,w8] (.nd .lf [6,992,wj,w4,w5,w3,w1] .lf))) [6,992,w2,w4,wz,wb,w1] (.nd (.nd (.nd .lf [6,992,w2,w4,wd,w12,w1] .lf) [6,992,w17,w4,w5,w12,w1] (.nd .lf [6,992,w17,w4,wz,w3,w1] .lf)) [6,wo,w7,w2,w4,w6,wc,w1] (.nd (.nd .lf [6,wo,w7,w2,w4,w6,w9] .lf) [6,wo,w7,w2,w4,w3,wt] .lf))))
def t53 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,wo,w7,w2,w6,w5,w9] .lf) [6,wo,w7,w2,w5,w3,wt] (.nd .lf [6,wo,w7,w17,w4,w5,w3] .lf)) [6,wo,w7,w4,w6,w3,wh] (.nd (.nd .lf [6,wo,w7,w4,w1r,w5,w3] .lf) [6,wo,w7,w4,w5,w3,wh] (.nd .lf [6,wo,w7,w4,w5,w3,wt] .lf))) [6,wo,w7,w6,w5,w3,wh] (.nd (.nd (.nd .lf [6,wo,w0,w2,w4,w6,wd,w1] .lf) [6,wo,w0,w2,w4,w6,wb] (.nd .lf [6,wo,w0,w2,w4,wa,w5,w1] .lf)) [6,wo,w0,w2,w4,w5,wb] (.nd (.nd .lf [6,wo,w0,w2,w6,w3,w8] .lf) [6,wo,w0,w2,w5,w3,w8] .lf))) [6,wo,w0,w1t,w6,w5,w3] (.nd (.nd (.nd (.nd .lf [6,wo,w0,w4,w6,w3,wh] .lf) [6,wo,w0,w4,w5,w3,wh] (.nd .lf [6,wo,w0,wl,w6,w5,w3] .lf)) [6,wo,w0,w6,w5,w3,wh] (.nd (.nd .lf [6,wo,w0,w6,w5,w3,w8] .lf) [6,wo,w2,w4,w6,wd,w1] (.nd .lf [6,wo,w2,w4,w6,wc,w1] .lf))) [6,wo,w2,w4,w6,wb,w1] (.nd (.nd (.nd .lf [6,wo,w2,w4,w6,w9,w1] .lf) [6,wo,w2,w4,w5,wb,w1] (.nd .lf [6,wo,w2,w4,wd,w3,w1] .lf)) [6,wo,w2,w6,w5,w9,w1] (.nd (.nd .lf [6,wo,w2,w6,wc,w3,w1] .lf) [6,wo,w1t,w6,w5,w3,w1] .lf))))
def t51 : BT := .nd t52 [6,wo,w7,w2,w15,w6,w5,w1] t53
def t55 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,we,w7,w0,w5,w3,w8] .lf) [6,we,w1v,w0,w4,w3,w1] (.nd .lf [6,we,w0,w1g,w4,w5,w3] .lf)) [6,we,w0,w2,w6,w3,w8] (.nd (.nd .lf [6,we,w0,w2,w5,w3,w8] .lf) [6,we,w0,w4,wg,w5,w1] (.nd .lf [6,we,w0,w4,wg,w3,w1] .lf))) [6,we,w0,w4,w5,w1d,w1] (.nd (.nd (.nd .lf [6,we,w0,w4,w5,w3,w1] .lf) [6,we,w0,w4,w5,w3,wm] (.nd .lf [6,we,w0,w4,w5,w3,w8] .lf)) [6,we,w0,w4,w5,w3,w16] (.nd (.nd .lf [6,we,w0,w4,w5,w3,wk] .lf) [6,we,w0,w4,w5,w12,w1] .lf))) [6,we,w0,w4,w5,w11,w1] (.nd (.nd (.nd (.nd .lf [6,we,w0,w4,w5,w18,w1] .lf) [6,we,w0,w4,w5,wb,w1] (.nd .lf [6,we,w0,w4,w5,wq,w1] .lf)) [6,we,w0,w4,w5,wf,w1] (.nd (.nd .lf [6,we,w0,w4,wz,w3,w1] .lf) [6,we,w0,w4,w10,w3,w1] (.nd .lf [6,we,w0,w4,w1c,w3,w1] .lf))) [6,we,w0,w4,wd,w3,w1] (.nd (.nd (.nd .lf [6,we,w0,w4,wn,w3,w1] .lf) [6,we,w0,w4,w3,w1i,w1] (.nd .lf [6,we,w0,w4,w3,wf,w1] .lf)) [6,we,w0,w4,w3,w1,w19] (.nd (.nd .lf [6,we,w0,wp,w5,w3,w1] .lf) [6,we,w0,w6,w5,w3,w8] .lf))))
def t56 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,we,w0,w5,wn,w3,w1] .lf) [6,we,w0,w5,w3,wq,w1] (.nd .lf [6,we,w0,w5,w3,w1l,w1] .lf)) [6,we,w0,w5,w3,w1,w8] (.nd (.nd .lf [6,we,w0,w5,w3,w8] .lf) [6,we,wj,w4,w5,w3,w1] (.nd .lf [6,we,w2,w4,w6,wc,w1] .lf))) [6,we,w2,w4,w6,w9,w1] (.nd (.nd (.nd .lf [6,we,w2,w6,w5,w9,w1] .lf) [6,we,w2,w6,wc,w3,w1] (.nd .lf [6,we,w4,w5,wc,w3,w1] .lf)) [6,we,w4,w5,w3,w9,w1] (.nd (.nd .lf [6,we,w4,w5,w3,w1,w14] .lf) [6,we,w4,w5,w3,w1,wk] .lf))) [6,w3n,w0,w4,w5,w3,w1] (.nd (.nd (.nd (.nd .lf [6,w39,w7,w0,w5,w3,w8] .lf) [6,w39,w0,wl,w5,w3,w1] (.nd .lf [6,w3o,w0,w4,w5,w3,w1] .lf)) [6,w3p,w0,w4,w5,w3,w1] (.nd (.nd .lf [6,w3q,w0,w4,w5,w3,w1] .lf) [6,w7,w2m,w0,w2,w3,w8] (.nd .lf [6,w7,w2m,w2,w4,w9,w1] .lf))) [6,w7,w1v,w0,w2,w3,w8] (.nd (.nd (.nd .lf [6,w7,w25,w2,w4,w3,w1] .lf) [6,w7,w27,w0,w2,w6,w3] (.nd .lf [6,w7,w27,w0,w2,w5,w3] .lf)) [6,w7,w27,w0,w6,w5,w3] (.nd (.nd .lf [6,w7,w0,w2,w2o,w6,w5,w1] .lf) [6,w7,w0,w2,w4,w6,w1s,w1] .lf))))
def t54 : BT := .nd t55 [6,we,w0,wg,w5,w3,w1] t56
def t50 : BT := .nd t51 [6,wo,w17,w4,w5,w3,w1] t54
def t59 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w7,w0,w2,w4,w6,w1h,w1] .lf) [6,w7,w0,w2,w4,w6,w1e] (.nd .lf [6,w7,w0,w2,w4,w6,w3x] .lf)) [6,w7,w0,w2,w4,w1b,w10,w1] (.nd (.nd .lf [6,w7,w0,w2,w4,w1a,wz,w1] .lf) [6,w7,w0,w2,w4,w28,w5,w1] (.nd .lf [6,w7,w0,w2,w4,w5,w1e] .lf))) [6,w7,w0,w2,w4,12718212,w1] (.nd (.nd (.nd .lf [6,w7,w0,w2,w4,w3,w3y] .lf) [6,w7,w0,w2,w4,w3,w2j] (.nd .lf [6,w7,w0,w2,w4,w21,w1] .lf)) [6,w7,w0,w2,w2k,w3,w1] (.nd (.nd .lf [6,w7,w0,w2,w6,w3z,w1] .lf) [6,w7,w0,w2,w6,wn,w8] .lf))) [6,w7,w0,w2,w6,w1d,w8] (.nd (.nd (.nd (.nd .lf [6,w7,w0,w2,w6,w2q,w8] .lf) [6,w7,w0,w2,w6,w3,w8] (.nd .lf [6,w7,w0,w2,w6,w3,w1k] .lf)) [6,w7,w0,w2,w6,w3,w2b] (.nd (.nd .lf [6,w7,w0,w2,w6,wb,w8] .lf) [6,w7,w0,w2,w6,w9,w8] (.nd .lf [6,w7,w0,w2,w6,wu,w8] .lf))) [6,w7,w0,w2,w6,wr,w8] (.nd (.nd (.nd .lf [6,w7,w0,w2,w1b,w3,w8] .lf) [6,w7,w0,w2,w1a,w3,w8] (.nd .lf [6,w7,w0,w2,wa,w3,w8] .lf)) [6,w7,w0,w2,wg,w3,w8] (.nd (.nd .lf [6,w7,w0,w2,ww,w5,w8] .lf) [6,w7,w0,w2,ww,wn,w1] .lf))))
def t60 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w7,w0,w2,ww,w3,w8] .lf) [6,w7,w0,w2,ww,wq,w1] (.nd .lf [6,w7,w0,w2,ww,wr,w1] .lf)) [6,w7,w0,w2,w5,w1d,w8] (.nd (.nd .lf [6,w7,w0,w2,w5,w3,w8] .lf) [6,w7,w0,w2,w5,w3,w1k] (.nd .lf [6,w7,w0,w2,w5,wb,w8] .lf))) [6,w7,w0,w2,w5,wu,w8] (.nd (.nd (.nd .lf [6,w7,w0,w2,w5,wf,w8] .lf) [6,w7,w0,w2,wz,w3,w8] (.nd .lf [6,w7,w0,w2,w10,w3,w8] .lf)) [6,w7,w0,w2,wd,w3,w8] (.nd (.nd .lf [6,w7,w0,w2,w13,w3,w8] .lf) [6,w7,w0,w2,wn,wv,w1] .lf))) [6,w7,w0,w2,wn,w3,w8] (.nd (.nd (.nd (.nd .lf [6,w7,w0,w2,wn,wq,w1] .lf) [6,w7,w0,w2,wn,wf,w1] (.nd .lf [6,w7,w0,w2,wv,wr,w1] .lf)) [6,w7,w0,w2,wv,wf,w1] (.nd (.nd .lf [6,w7,w0,w2,w3,wr,w8] .lf) [6,w7,w0,w2,w3,w1i,w8] (.nd .lf [6,w7,w0,w2,w3,wf,w8] .lf))) [6,w7,w0,w2,w3,w1m,w8] (.nd (.nd (.nd .lf [6,w7,w0,w2,w3,w8,wt] .lf) [6,w7,w0,w2,w3,w8,w2e] (.nd .lf [6,w7,w0,w2,w3,w8,w19] .lf)) [6,w7,w0,w2,w3,w8,w2c] (.nd (.nd .lf [6,w7,w0,w2,w3,wt,w19] .lf) [6,w7,w0,w2,wq,wr,w1] .lf))))
def t58 : BT := .nd t59 [6,w7,w0,w2,ww,wv,w1] t60
def t62 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w7,w0,w2,wr,wf,w1] .lf) [6,w7,w0,w1y,w4,w6,w10,w1] (.nd .lf [6,w7,w0,w1y,w4,w1a,w5,w1] .lf)) [6,w7,w0,w1y,w6,w3,w8] (.nd (.nd .lf [6,w7,w0,w1y,w5,w3,w8] .lf) [6,w7,w0,w1z,w4,w6,wz,w1] (.nd .lf [6,w7,w0,w1z,w4,w1b,w5,w1] .lf))) [6,w7,w0,w1z,w6,w3,w8] (.nd (.nd (.nd .lf [6,w7,w0,w1z,w5,w3,w8] .lf) [6,w7,w0,w3s,w4,w6,w5,w1] (.nd .lf [6,w7,w0,w2i,w4,w3,w1] .lf)) [6,w7,w0,w17,w5,w3,w8] (.nd (.nd .lf [6,w7,w0,w4,w6,w5,w1e] .lf) [6,w7,w0,w4,w6,w41,w1] .lf))) [6,w7,w0,w4,wg,w13,w1] (.nd (.nd (.nd (.nd .lf [6,w7,w0,w4,wg,wv,w1] .lf) [6,w7,w0,w4,wg,wu,w1] (.nd .lf [6,w7,w0,w4,wg,wr,w1] .lf)) [6,w7,w0,w4,w5,w3,wm] (.nd (.nd .lf [6,w7,w0,w4,w5,w3,32509952] .lf) [6,w7,w0,w4,w5,w30,w1] (.nd .lf [6,w7,w0,w4,w31,w3,w1] .lf))) [6,w7,w0,w4,w13,wv,w1] (.nd (.nd (.nd .lf [6,w7,w0,w4,w13,wu,w1] .lf) [6,w7,w0,w4,w13,wf,w1] (.nd .lf [6,w7,w0,w4,wv,wr,w1] .lf)) [6,w7,w0,w4,wv,wf,w1] (.nd (.nd .lf [6,w7,w0,w4,w3,wh,wt] .lf) [6,w7,w0,w4,w3,wh,w19] .lf))))
def t63 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w7,w0,w4,wu,wr,w1] .lf) [6,w7,w0,w4,wu,wf,w1] (.nd .lf [6,w7,w0,w4,wr,wf,w1] .lf)) [6,w7,w0,wp,w5,w3,w1] (.nd (.nd .lf [6,w7,w0,wi,w6,w5,w8] .lf) [6,w7,w0,wi,w6,w13,w1] (.nd .lf [6,w7,w0,wi,w6,wn,w1] .lf))) [6,w7,w0,wi,w6,w3,w8] (.nd (.nd (.nd .lf [6,w7,w0,wi,w6,wu,w1] .lf) [6,w7,w0,wi,w6,wq,w1] (.nd .lf [6,w7,w0,wi,wg,w5,w1] .lf)) [6,w7,w0,wi,wg,w3,w1] (.nd (.nd .lf [6,w7,w0,wi,ww,w5,w1] .lf) [6,w7,w0,wi,ww,w3,w1] .lf))) [6,w7,w0,wi,w5,w3,w8] (.nd (.nd (.nd (.nd .lf [6,w7,w0,wi,w5,wu,w1] .lf) [6,w7,w0,wi,w5,wq,w1] (.nd .lf [6,w7,w0,wi,w13,w3,w1] .lf)) [6,w7,w0,wi,wn,w3,w1] (.nd (.nd .lf [6,w7,w0,w6,wg,w3,w8] .lf) [6,w7,w0,w6,w5,w1d,w8] (.nd .lf [6,w7,w0,w6,w5,w3,w8] .lf))) [6,w7,w0,w6,w5,w3,w1x] (.nd (.nd (.nd .lf [6,w7,w0,w6,w5,w3,w1k] .lf) [6,w7,w0,w6,w5,wr,w8] (.nd .lf [6,w7,w0,w6,w5,wf,w8] .lf)) [6,w7,w0,w6,wz,w3,w8] (.nd (.nd .lf [6,w7,w0,w6,w10,w3,w8] .lf) [6,w7,w0,w6,w13,wn,w1] .lf))))
def t61 : BT := .nd t62 [6,w7,w0,w4,w3,wt,w19] t63
def t57 : BT := .nd t58 [6,w7,w0,w2,wq,wf,w1] t61
def t49 : BT := .nd t50 [6,w7,w0,w2,w4,w6,w3w] t57
def t33 : BT := .nd t34 [6,31,w17,w4,w10,w3,w1] t49
def t1 : BT := .nd t2 [5,w0,w6,w1s,w3,w8] t33
def t69 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w7,w0,w6,w13,wf,w1] .lf) [6,w7,w0,w6,wn,w3,w8] (.nd .lf [6,w7,w0,w6,wn,wq,w1] .lf)) [6,w7,w0,w6,wn,wf,w1] (.nd (.nd .lf [6,w7,w0,w6,wv,w3,w8] .lf) [6,w7,w0,w6,w3,wu,w8] (.nd .lf [6,w7,w0,w6,w3,w1i,w8] .lf))) [6,w7,w0,w6,w3,wf,w8] (.nd (.nd (.nd .lf [6,w7,w0,w6,w3,w1f,w8] .lf) [6,w7,w0,w6,w3,wh,w8] (.nd .lf [6,w7,w0,w6,w3,wh,w19] .lf)) [6,w7,w0,w6,w3,w8,w1o] (.nd (.nd .lf [6,w7,w0,w6,w3,w8,w19] .lf) [6,w7,w0,w6,w3,w8,w2c] (.nd .lf [6,w7,w0,w6,wu,wq,w1] .lf)))) [6,w7,w0,w6,wu,wf,w1] (.nd (.nd (.nd (.nd .lf [6,w7,w0,w6,wq,wf,w1] .lf) [6,w7,w0,w1b,w5,w3,w8] (.nd .lf [6,w7,w0,w1a,w5,w3,w8] .lf)) [6,w7,w0,w1r,w5,w3,w8] (.nd (.nd .lf [6,w7,w0,wg,ww,w5,w1] .lf) [6,w7,w0,wg,ww,w3,w1] (.nd .lf [6,w7,w0,wg,w5,wu,w1] .lf))) [6,w7,w0,wg,w5,wr,w1] (.nd (.nd (.nd .lf [6,w7,w0,wg,w13,w3,w1] .lf) [6,w7,w0,wg,wv,w3,w1] (.nd .lf [6,w7,w0,ww,w5,w3,w8] .lf)) [6,w7,w0,ww,w5,wq,w1] (.nd (.nd .lf [6,w7,w0,ww,w5,wr,w1] .lf) [6,w7,w0,ww,wn,w3,w1] .lf))))
def t70 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w7,w0,w5,w13,w3,w8] .lf) [6,w7,w0,w5,wv,w3,w8] (.nd .lf [6,w7,w0,w5,w3,wu,w8] .lf)) [6,w7,w0,w5,w3,wr,w8] (.nd (.nd .lf [6,w7,w0,w5,w3,w1m,w8] .lf) [6,w7,w0,w5,w3,w1f,w8] (.nd .lf [6,w7,w0,w5,w3,wh,w8] .lf))) [6,w7,w0,w5,w3,wh,wt] (.nd (.nd (.nd .lf [6,w7,w0,w5,w3,w8,w1o] .lf) [6,w7,w0,w5,w3,w8,wt] (.nd .lf [6,w7,w0,w5,w3,w8,w2e] .lf)) [6,w7,w0,w5,wu,wq,w1] (.nd (.nd .lf [6,w7,w0,w5,wu,wr,w1] .lf) [6,w7,w0,w5,wq,wr,w1] .lf))) [6,w7,w0,w13,wn,w3,w1] (.nd (.nd (.nd (.nd .lf [6,w7,w0,w13,wv,w3,w1] .lf) [6,w7,w0,wn,wv,w3,w1] (.nd .lf [6,w7,wj,w4,w5,w3,w1] .lf)) [6,w7,w32,w4,w5,w3,w1] (.nd (.nd .lf [6,w7,wx,w2,w6,w3,w8] .lf) [6,w7,wx,w2,w5,w3,w8] (.nd .lf [6,w7,wx,w6,w5,w3,w8] .lf))) [6,w7,w1g,w2,w4,w6,wc] (.nd (.nd (.nd .lf [6,w7,w1g,w2,w4,w6,w9] .lf) [6,w7,w1g,w2,w6,w5,w9] (.nd .lf [6,w7,w1g,w2,w6,wc,w3] .lf)) [6,w7,w2,w4,w6,w5,w14,wk] (.nd (.nd .lf [6,w7,w2,w4,w6,w1s,w1] .lf) [6,w7,w2,w4,w6,w44,w1] .lf))))
def t68 : BT := .nd t69 [6,w7,w0,ww,wv,w3,w1] t70
def t72 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w7,w2,w4,w6,wc,w1] .lf) [6,w7,w2,w4,w6,wc,w1,w14] (.nd .lf [6,w7,w2,w4,w6,wc,ws] .lf)) [6,w7,w2,w4,w6,wc,w8] (.nd (.nd .lf [6,w7,w2,w4,w6,w1w,w1] .lf) [6,w7,w2,w4,w6,w1h,w9,w1] (.nd .lf [6,w7,w2,w4,w6,w1h,w1] .lf))) [6,w7,w2,w4,w6,w1e,w1] (.nd (.nd (.nd .lf [6,w7,w2,w4,w6,w2n,w1] .lf) [6,w7,w2,w4,w6,w9,w1] (.nd .lf [6,w7,w2,w4,w6,w9,ws] .lf)) [6,w7,w2,w4,w6,w9,w8] (.nd (.nd .lf [6,w7,w2,w4,w6,w9,w16] .lf) [6,w7,w2,w4,w6,w9,wk] .lf))) [6,w7,w2,w4,w6,w9,w2d] (.nd (.nd (.nd (.nd .lf [6,w7,w2,w4,w6,w1j,w1] .lf) [6,w7,w2,w4,w6,w2p,w1] (.nd .lf [6,w7,w2,w4,wa,wc,w1] .lf)) [6,w7,w2,w4,wa,w9,w1] (.nd (.nd .lf [6,w7,w2,w4,wg,wc,w1] .lf) [6,w7,w2,w4,wg,w9,w1] (.nd .lf [6,w7,w2,w4,ww,wc,w1] .lf))) [6,w7,w2,w4,ww,w9,w1] (.nd (.nd (.nd .lf [6,w7,w2,w4,w5,w1e,w1] .lf) [6,w7,w2,w4,w5,w9,w16] (.nd .lf [6,w7,w2,w4,wz,w11,w1] .lf)) [6,w7,w2,w4,w10,w12,w1] (.nd (.nd .lf [6,w7,w2,w4,w1s,w3,w1] .lf) [6,w7,w2,w4,wc,wf,w1] .lf))))
def t73 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w7,w2,w4,w3,w1,w26] .lf) [6,w7,w2,w4,w3,wt,wk] (.nd .lf [6,w7,w2,w4,w9,wf,w1] .lf)) [6,w7,w2,w4,w9,w1m,w1] (.nd (.nd .lf [6,w7,w2,w4,w9,w1,wt] .lf) [6,w7,w2,w15,w6,w5,w1,w14] (.nd .lf [6,w7,w2,w15,w6,wc,w1] .lf))) [6,w7,w2,w15,w6,w9,w1] (.nd (.nd (.nd .lf [6,w7,w2,wi,w6,wc,w1] .lf) [6,w7,w2,wi,w6,w9,w1] (.nd .lf [6,w7,w2,w6,ww,wc,w1] .lf)) [6,w7,w2,w6,ww,w9,w1] (.nd (.nd .lf [6,w7,w2,w6,w5,w1h,w1] .lf) [6,w7,w2,w6,w5,w9,w1] .lf))) [6,w7,w2,w6,w5,w9,ws] (.nd (.nd (.nd (.nd .lf [6,w7,w2,w6,w5,w9,w8] .lf) [6,w7,w2,w6,w5,w9,w16] (.nd .lf [6,w7,w2,w6,w5,w9,wk] .lf)) [6,w7,w2,w6,w5,w9,w2d] (.nd (.nd .lf [6,w7,w2,w6,w5,w2a,w1] .lf) [6,w7,w2,w6,wc,wn,w1] (.nd .lf [6,w7,w2,w6,wc,w3r,w1] .lf))) [6,w7,w2,w6,wc,w1d,w1] (.nd (.nd (.nd .lf [6,w7,w2,w6,wc,w3,w1] .lf) [6,w7,w2,w6,wc,w3,ws] (.nd .lf [6,w7,w2,w6,wc,w3,w16] .lf)) [6,w7,w2,w6,wc,w9,w1] (.nd (.nd .lf [6,w7,w2,w6,wc,wu,w1] .lf) [6,w7,w2,w6,wc,wr,w1] .lf))))
def t71 : BT := .nd t72 [6,w7,w2,w4,wc,w1m,w1] t73
def t67 : BT := .nd t68 [6,w7,w2,w4,w6,wc,w2p,w1] t71
def t76 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w7,w2,w6,wc,w2a,w1] .lf) [6,w7,w2,w6,wc,w1l,w1] (.nd .lf [6,w7,w2,w6,w13,w9,w1] .lf)) [6,w7,w2,w6,wv,w9,w1] (.nd (.nd .lf [6,w7,w2,w6,w3,w9,w8] .lf) [6,w7,w2,w6,w3,w2p,w1] (.nd .lf [6,w7,w2,w6,w3,w2a,w1] .lf))) [6,w7,w2,w6,w3,w1,w33] (.nd (.nd (.nd .lf [6,w7,w2,w6,w3,w14,w8] .lf) [6,w7,w2,w6,w9,wq,w1] (.nd .lf [6,w7,w2,w6,w9,w2y,w1] .lf)) [6,w7,w2,w6,w9,w1i,w1] (.nd (.nd .lf [6,w7,w2,w6,w9,wf,w1] .lf) [6,w7,w2,w6,w9,w2a,w1] (.nd .lf [6,w7,w2,w6,w9,w1l,w1] .lf)))) [6,w7,w2,w6,w9,w1,w8] (.nd (.nd (.nd (.nd .lf [6,w7,w2,w6,w9,w1,w19] .lf) [6,w7,w2,w6,w9,w8] (.nd .lf [6,w7,w2,wg,w5,w9,w1] .lf)) [6,w7,w2,wg,wc,w3,w1] (.nd (.nd .lf [6,w7,w2,w5,wc,w3,w8] .lf) [6,w7,w2,w5,wv,w9,w1] (.nd .lf [6,w7,w2,w5,w3,w9,w8] .lf))) [6,w7,w2,w5,w3,w14,w8] (.nd (.nd (.nd .lf [6,w7,w2,w5,w3,wt,wk] .lf) [6,w7,w2,w5,w9,wq,w1] (.nd .lf [6,w7,w2,w5,w9,w1m,w1] .lf)) [6,w7,w2,w5,w9,w1,wt] (.nd (.nd .lf [6,w7,w2,wc,wn,w3,w1] .lf) [6,w7,w2,wc,w3,wr,w1] .lf))))
def t77 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w7,w2,wc,w3,w1,wt] .lf) [6,w7,w1t,w6,w5,w9,w1] (.nd .lf [6,w7,w1t,w6,wc,w3,w1] .lf)) [6,w7,w17,w4,w5,w3,wk] (.nd (.nd .lf [6,w7,w4,wi,w6,wc,w1] .lf) [6,w7,w4,wi,w6,w9,w1] (.nd .lf [6,w7,w4,w6,wg,wc,w1] .lf))) [6,w7,w4,w6,wg,w9,w1] (.nd (.nd (.nd .lf [6,w7,w4,w6,w5,w1e,w1] .lf) [6,w7,w4,w6,w5,w9,w16] (.nd .lf [6,w7,w4,w6,wz,w11,w1] .lf)) [6,w7,w4,w6,w10,w12,w1] (.nd (.nd .lf [6,w7,w4,w6,w1s,w3,w1] .lf) [6,w7,w4,w6,wc,wf,w1] .lf))) [6,w7,w4,w6,wc,w1f,w1] (.nd (.nd (.nd (.nd .lf [6,w7,w4,w6,w3,wh,wk] .lf) [6,w7,w4,w6,w9,wf,w1] (.nd .lf [6,w7,w4,w6,w9,w1f,w1] .lf)) [6,w7,w4,w6,w9,w1,wh] (.nd (.nd .lf [6,w7,w4,w1r,w5,w3,wk] .lf) [6,w7,w4,w5,w3,wh,wk] (.nd .lf [6,w7,w4,w5,w3,wt,wk] .lf))) [6,w7,w6,wg,w5,w9,w1] (.nd (.nd (.nd .lf [6,w7,w6,wg,wc,w3,w1] .lf) [6,w7,w6,w5,wc,w3,w8] (.nd .lf [6,w7,w6,w5,w13,w9,w1] .lf)) [6,w7,w6,w5,w3,w9,w8] (.nd (.nd .lf [6,w7,w6,w5,w3,w14,w8] .lf) [6,w7,w6,w5,w3,wh,wk] .lf))))
def t75 : BT := .nd t76 [6,w7,w2,wc,w3,w1m,w1] t77
def t79 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w7,w6,w5,w9,w1f,w1] .lf) [6,w7,w6,w5,w9,w1,wh] (.nd .lf [6,w7,w6,wc,wn,w3,w1] .lf)) [6,w7,w6,wc,w3,wu,w1] (.nd (.nd .lf [6,w7,w6,wc,w3,w1f,w1] .lf) [6,w7,w6,wc,w3,w1,wh] (.nd .lf [6,w2f,w0,w4,w6,w3,w1] .lf))) [6,w2f,w0,w4,w5,w3,w1] (.nd (.nd (.nd .lf [6,w2m,w0,w2,w4,wb,w1] .lf) [6,w3t,w0,w2,w4,w3,w1] (.nd .lf [6,w1v,w0,w2,w4,wb,w1] .lf)) [6,w3u,w0,w2,w4,w3,w1] (.nd (.nd .lf [6,w0,wj,w4,w5,w3,w1] .lf) [6,w0,wx,w2,w6,w3,w8] .lf))) [6,w0,wx,w2,w5,w3,w8] (.nd (.nd (.nd (.nd .lf [6,w0,wx,w6,w5,w3,w8] .lf) [6,w0,w1g,w2,w4,w6,wd] (.nd .lf [6,w0,w1g,w2,w4,w6,wb] .lf)) [6,w0,w1g,w2,w4,wa,w5] (.nd (.nd .lf [6,w0,w1g,w2,w4,wa,w3] .lf) [6,w0,w1g,w2,w4,w5,wb] (.nd .lf [6,w0,w1g,w2,w4,wd,w3] .lf))) [6,w0,w1g,wl,w6,w5,w3] (.nd (.nd (.nd .lf [6,w0,w3v,w4,w5,w3,w1] .lf) [6,w0,w37,w6,w5,w3,w1] (.nd .lf [6,w0,w2,w4,w6,8420352,w1] .lf)) [6,w0,w2,w4,w6,w5,wm] (.nd (.nd .lf [6,w0,w2,w4,w6,w1s,w1] .lf) [6,w0,w2,w4,w6,w1c,w1] .lf))))
def t80 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w0,w2,w4,w6,wd,w1,w14] .lf) [6,w0,w2,w4,w6,wd,w8] (.nd .lf [6,w0,w2,w4,w6,wd,wk] .lf)) [6,w0,w2,w4,w6,w1w,w1] (.nd (.nd .lf [6,w0,w2,w4,w6,w20,w1] .lf) [6,w0,w2,w4,w6,w2u,w1] (.nd .lf [6,w0,w2,w4,w6,w45,w1] .lf))) [6,w0,w2,w4,w6,16808960,w1] (.nd (.nd (.nd .lf [6,w0,w2,w4,w6,w3,wm] .lf) [6,w0,w2,w4,w6,w1e,w1] (.nd .lf [6,w0,w2,w4,w6,w18,w1] .lf)) [6,w0,w2,w4,w6,wb,w1] (.nd (.nd .lf [6,w0,w2,w4,w6,wb,ws] .lf) [6,w0,w2,w4,w6,wb,w8] .lf))) [6,w0,w2,w4,w6,wb,w16] (.nd (.nd (.nd (.nd .lf [6,w0,w2,w4,w6,wb,w2t] .lf) [6,w0,w2,w4,w6,wb,wk] (.nd .lf [6,w0,w2,w4,w6,w1j,w1] .lf)) [6,w0,w2,w4,w6,w29,w1] (.nd (.nd .lf [6,w0,w2,w4,w6,w2h,w1] .lf) [6,w0,w2,w4,w6,w34,w1] (.nd .lf [6,w0,w2,w4,w1b,w10,w1] .lf))) [6,w0,w2,w4,w1b,wd,w1] (.nd (.nd (.nd .lf [6,w0,w2,w4,w1b,w11,w1] .lf) [6,w0,w2,w4,w1b,wb,w1] (.nd .lf [6,w0,w2,w4,w1a,wz,w1] .lf)) [6,w0,w2,w4,w1a,wd,w1] (.nd (.nd .lf [6,w0,w2,w4,w1a,w12,w1] .lf) [6,w0,w2,w4,w1a,wb,w1] .lf))))
def t78 : BT := .nd t79 [6,w0,w2,w4,w6,wd,w1] t80
def t74 : BT := .nd t75 [6,w7,w6,w5,w9,wq,w1] t78
def t66 : BT := .nd t67 [6,w7,w2,w6,wc,wf,w1] t74
def t84 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w0,w2,w4,w28,w3,w1] .lf) [6,w0,w2,w4,w23,w5,w1] (.nd .lf [6,w0,w2,w4,w23,w3,w1] .lf)) [6,w0,w2,w4,wa,w46,w1] (.nd (.nd .lf [6,w0,w2,w4,wa,w5,w1] .lf) [6,w0,w2,w4,wa,w5,w1,w14] (.nd .lf [6,w0,w2,w4,wa,w5,w8] .lf))) [6,w0,w2,w4,wa,w5,wk] (.nd (.nd (.nd .lf [6,w0,w2,w4,wa,wz,w1] .lf) [6,w0,w2,w4,wa,w10,w1] (.nd .lf [6,w0,w2,w4,wa,wd,w1] .lf)) [6,w0,w2,w4,wa,wc,w1] (.nd (.nd .lf [6,w0,w2,w4,wa,w13,w1] .lf) [6,w0,w2,w4,wa,wn,w1] (.nd .lf [6,w0,w2,w4,wa,wv,w1] .lf)))) [6,w0,w2,w4,wa,w2u,w1] (.nd (.nd (.nd (.nd .lf [6,w0,w2,w4,wa,w1d,w1] .lf) [6,w0,w2,w4,wa,w2q,w1] (.nd .lf [6,w0,w2,w4,wa,w3,w1] .lf)) [6,w0,w2,w4,wa,w3,w8] (.nd (.nd .lf [6,w0,w2,w4,wa,w3,w16] .lf) [6,w0,w2,w4,wa,w3,wk] (.nd .lf [6,w0,w2,w4,wa,w12,w1] .lf))) [6,w0,w2,w4,wa,w11,w1] (.nd (.nd (.nd .lf [6,w0,w2,w4,wa,wb,w1] .lf) [6,w0,w2,w4,wa,w9,w1] (.nd .lf [6,w0,w2,w4,wa,wu,w1] .lf)) [6,w0,w2,w4,wa,wq,w1] (.nd (.nd .lf [6,w0,w2,w4,wa,wr,w1] .lf) [6,w0,w2,w4,wa,w2h,w1] .lf))))
def t85 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w0,w2,w4,wg,wd,w1] .lf) [6,w0,w2,w4,wg,wb,w1] (.nd .lf [6,w0,w2,w4,ww,wd,w1] .lf)) [6,w0,w2,w4,ww,wb,w1] (.nd (.nd .lf [6,w0,w2,w4,w24,w5,w1] .lf) [6,w0,w2,w4,w24,w3,w1] (.nd .lf [6,w0,w2,w4,w5,w2u,w1] .lf))) [6,w0,w2,w4,w5,w45,w1] (.nd (.nd (.nd .lf [6,w0,w2,w4,w5,w3,wm] .lf) [6,w0,w2,w4,w5,w1e,w1] (.nd .lf [6,w0,w2,w4,w5,w18,w1] .lf)) [6,w0,w2,w4,w5,wb,w1] (.nd (.nd .lf [6,w0,w2,w4,w5,wb,ws] .lf) [6,w0,w2,w4,w5,wb,w8] .lf))) [6,w0,w2,w4,w5,wb,w16] (.nd (.nd (.nd (.nd .lf [6,w0,w2,w4,w5,wb,w2t] .lf) [6,w0,w2,w4,w5,wb,wk] (.nd .lf [6,w0,w2,w4,w5,w29,w1] .lf)) [6,w0,w2,w4,w5,w1q,w1] (.nd (.nd .lf [6,w0,w2,w4,w5,w35,w1] .lf) [6,w0,w2,w4,wz,w11,w1] (.nd .lf [6,w0,w2,w4,wz,wb,w1] .lf))) [6,w0,w2,w4,w10,w12,w1] (.nd (.nd (.nd .lf [6,w0,w2,w4,w10,wb,w1] .lf) [6,w0,w2,w4,w1s,w3,w1] (.nd .lf [6,w0,w2,w4,w1c,w3,w1] .lf)) [6,w0,w2,w4,wd,wv,w1] (.nd (.nd .lf [6,w0,w2,w4,wd,w2u,w1] .lf) [6,w0,w2,w4,wd,w1d,w1] .lf))))
def t83 : BT := .nd t84 [6,w0,w2,w4,wa,w1i,w1] t85
def t87 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w0,w2,w4,wd,w3,w8] .lf) [6,w0,w2,w4,wd,w3,w16] (.nd .lf [6,w0,w2,w4,wd,w3,wk] .lf)) [6,w0,w2,w4,wd,w12,w1] (.nd (.nd .lf [6,w0,w2,w4,wd,w11,w1] .lf) [6,w0,w2,w4,wd,wb,w1] (.nd .lf [6,w0,w2,w4,wd,wu,w1] .lf))) [6,w0,w2,w4,wd,wq,w1] (.nd (.nd (.nd .lf [6,w0,w2,w4,wd,wf,w1] .lf) [6,w0,w2,w4,wd,w1q,w1] (.nd .lf [6,w0,w2,w4,wd,w1m,w1] .lf)) [6,w0,w2,w4,w13,wb,w1] (.nd (.nd .lf [6,w0,w2,w4,wn,wb,w1] .lf) [6,w0,w2,w4,w20,w3,w1] .lf))) [6,w0,w2,w4,w3,w2h,w1] (.nd (.nd (.nd (.nd .lf [6,w0,w2,w4,w3,w34,w1] .lf) [6,w0,w2,w4,w3,w1q,w1] (.nd .lf [6,w0,w2,w4,w3,w35,w1] .lf)) [6,w0,w2,w4,w3,w1,w2r] (.nd (.nd .lf [6,w0,w2,w4,w3,w1,w36] .lf) [6,w0,w2,w4,wb,wr,w1] (.nd .lf [6,w0,w2,w4,wb,w2h,w1] .lf))) [6,w0,w2,w4,wb,w1i,w1] (.nd (.nd (.nd .lf [6,w0,w2,w4,wb,wf,w1] .lf) [6,w0,w2,w4,wb,w1q,w1] (.nd .lf [6,w0,w2,w4,wb,w1m,w1] .lf)) [6,w0,w2,w4,wb,w1,wt] (.nd (.nd .lf [6,w0,w2,w4,wb,w1,w19] .lf) [6,w0,w2,wp,w6,w5,w1] .lf))))
def t88 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w0,w2,wp,w5,w3,w1] .lf) [6,w0,w2,wl,w6,w5,w8] (.nd .lf [6,w0,w2,wl,w6,w3,w8] .lf)) [6,w0,w2,wl,w5,w3,w8] (.nd (.nd .lf [6,w0,w2,w15,w6,wd,w1] .lf) [6,w0,w2,w15,w6,wb,w1] (.nd .lf [6,w0,w2,w15,wa,w5,w1] .lf))) [6,w0,w2,w15,wa,w3,w1] (.nd (.nd (.nd .lf [6,w0,w2,wi,w6,wd,w1] .lf) [6,w0,w2,wi,w6,wb,w1] (.nd .lf [6,w0,w2,wi,wa,w5,w1] .lf)) [6,w0,w2,wi,wa,w3,w1] (.nd (.nd .lf [6,w0,w2,wi,w5,wb,w1] .lf) [6,w0,w2,wi,wd,w3,w1] .lf))) [6,w0,w2,w6,wa,w3,w8] (.nd (.nd (.nd (.nd .lf [6,w0,w2,w6,ww,wd,w1] .lf) [6,w0,w2,w6,ww,wb,w1] (.nd .lf [6,w0,w2,w6,w5,w3,wm] .lf)) [6,w0,w2,w6,w5,w18,w1] (.nd (.nd .lf [6,w0,w2,w6,w5,wb,w16] .lf) [6,w0,w2,w6,w1c,w3,w1] (.nd .lf [6,w0,w2,w6,wd,w3,w8] .lf))) [6,w0,w2,w6,wd,wf,w1] (.nd (.nd (.nd .lf [6,w0,w2,w6,wd,w1l,w1] .lf) [6,w0,w2,w6,w3,wb,w8] (.nd .lf [6,w0,w2,w6,w3,ws,w8] .lf)) [6,w0,w2,w6,w3,w8,w1x] (.nd (.nd .lf [6,w0,w2,w6,w3,w8,w1p] .lf) [6,w0,w2,w6,wb,wf,w1] .lf))))
def t86 : BT := .nd t87 [6,w0,w2,wp,w6,w3,w1] t88
def t82 : BT := .nd t83 [6,w0,w2,w4,wd,w3,w1] t86
def t91 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w0,w2,w6,wb,w1,w8] .lf) [6,w0,w2,w23,w5,w3,w1] (.nd .lf [6,w0,w2,wa,w5,wn,w1] .lf)) [6,w0,w2,wa,w5,w3,w8] (.nd (.nd .lf [6,w0,w2,wa,w5,wr,w1] .lf) [6,w0,w2,wa,w5,w1l,w1] (.nd .lf [6,w0,w2,wa,wv,w3,w1] .lf))) [6,w0,w2,wa,w3,wq,w1] (.nd (.nd (.nd .lf [6,w0,w2,wa,w3,w1l,w1] .lf) [6,w0,w2,wa,w3,w1,w8] (.nd .lf [6,w0,w2,wa,w3,w8] .lf)) [6,w0,w2,w5,wd,w3,w8] (.nd (.nd .lf [6,w0,w2,w5,wn,wb,w1] .lf) [6,w0,w2,w5,w3,wb,w8] .lf))) [6,w0,w2,w5,w3,ws,w8] (.nd (.nd (.nd (.nd .lf [6,w0,w2,w5,w3,w8,w1x] .lf) [6,w0,w2,w5,w3,w8,w1p] (.nd .lf [6,w0,w2,w5,wb,wr,w1] .lf)) [6,w0,w2,w5,wb,w1l,w1] (.nd (.nd .lf [6,w0,w2,w5,wb,w1,w8] .lf) [6,w0,w2,wd,wv,w3,w1] (.nd .lf [6,w0,w2,wd,w3,wq,w1] .lf))) [6,w0,w2,wd,w3,w1l,w1] (.nd (.nd (.nd .lf [6,w0,w2,wd,w3,w1,w8] .lf) [6,w0,w2,wd,w3,w8] (.nd .lf [6,w0,w1t,w6,w5,w3,ws] .lf)) [6,w0,w17,w4,w5,wb,w1] (.nd (.nd .lf [6,w0,w17,w4,wd,w3,w1] .lf) [6,w0,w4,wp,w5,w3,w1] .lf))))
def t92 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w0,w4,wi,w6,wb,w1] .lf) [6,w0,w4,wi,wa,w5,w1] (.nd .lf [6,w0,w4,wi,wa,w3,w1] .lf)) [6,w0,w4,wi,w5,wb,w1] (.nd (.nd .lf [6,w0,w4,wi,wd,w3,w1] .lf) [6,w0,w4,w6,wg,wd,w1] (.nd .lf [6,w0,w4,w6,wg,wb,w1] .lf))) [6,w0,w4,w6,w5,w3,wm] (.nd (.nd (.nd .lf [6,w0,w4,w6,w5,w1e,w1] .lf) [6,w0,w4,w6,w5,wb,w16] (.nd .lf [6,w0,w4,w6,wz,w11,w1] .lf)) [6,w0,w4,w6,w10,w12,w1] (.nd (.nd .lf [6,w0,w4,w6,w1s,w3,w1] .lf) [6,w0,w4,w6,wd,wf,w1] .lf))) [6,w0,w4,w6,wd,w1f,w1] (.nd (.nd (.nd (.nd .lf [6,w0,w4,w6,w3,ws,wh] .lf) [6,w0,w4,w6,wb,wf,w1] (.nd .lf [6,w0,w4,w6,wb,w1f,w1] .lf)) [6,w0,w4,w6,wb,w1,wh] (.nd (.nd .lf [6,w0,w4,w1b,w5,w11,w1] .lf) [6,w0,w4,w1b,w10,w3,w1] (.nd .lf [6,w0,w4,w1a,w5,w12,w1] .lf))) [6,w0,w4,w1a,wz,w3,w1] (.nd (.nd (.nd .lf [6,w0,w4,w28,w5,w3,w1] .lf) [6,w0,w4,wa,w5,w13,w1] (.nd .lf [6,w0,w4,wa,w5,wr,w1] .lf)) [6,w0,w4,wa,w5,w1f,w1] (.nd (.nd .lf [6,w0,w4,wa,wv,w3,w1] .lf) [6,w0,w4,wa,w3,wu,w1] .lf))))
def t90 : BT := .nd t91 [6,w0,w4,wi,w6,wd,w1] t92
def t94 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w0,w4,wa,w3,w1,wh] .lf) [6,w0,w4,w5,w1c,w3,w1] (.nd .lf [6,w0,w4,w5,w13,wb,w1] .lf)) [6,w0,w4,w5,w3,w18,w1] (.nd (.nd .lf [6,w0,w4,w5,w3,w1,wm] .lf) [6,w0,w4,w5,w3,w1,w42] (.nd .lf [6,w0,w4,w5,w3,w1,w43] .lf))) [6,w0,w4,w5,w3,wm] (.nd (.nd (.nd .lf [6,w0,w4,w5,w3,ws,wh] .lf) [6,w0,w4,w5,wb,wr,w1] (.nd .lf [6,w0,w4,w5,wb,w1f,w1] .lf)) [6,w0,w4,w5,wb,w1,wh] (.nd (.nd .lf [6,w0,w4,wd,wv,w3,w1] .lf) [6,w0,w4,wd,w3,wu,w1] .lf))) [6,w0,w4,wd,w3,w1f,w1] (.nd (.nd (.nd (.nd .lf [6,w0,w4,wd,w3,w1,wh] .lf) [6,w0,wp,w6,w5,w3,w1] (.nd .lf [6,w0,wp,w5,w3,w1] .lf)) [6,w0,wl,wi,w6,w5,w1] (.nd (.nd .lf [6,w0,wl,wi,w6,w3,w1] .lf) [6,w0,wl,wi,w5,w3,w1] (.nd .lf [6,w0,wl,w6,w5,w1d,w1] .lf))) [6,w0,wl,w6,w5,w3,w1] (.nd (.nd (.nd .lf [6,w0,wl,w6,w5,w3,ws] .lf) [6,w0,wl,w6,w5,w3,w8] (.nd .lf [6,w0,wl,w6,w5,w3,w1x] .lf)) [6,w0,wl,w6,w5,w3,w16] (.nd (.nd .lf [6,w0,wl,w6,w5,w3,wk] .lf) [6,w0,wl,w6,w5,wr,w1] .lf))))
def t95 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w0,wl,w6,wv,w3,w1] .lf) [6,w0,wl,w6,w3,w1i,w1] (.nd .lf [6,w0,wl,w6,w3,wf,w1] .lf)) [6,w0,wl,w6,w3,w1,w19] (.nd (.nd .lf [6,w0,wl,w1r,w5,w3,w1] .lf) [6,w0,wl,w5,wv,w3,w1] (.nd .lf [6,w0,wl,w5,w3,wr,w1] .lf))) [6,w0,wl,w5,w3,w1m,w1] (.nd (.nd (.nd .lf [6,w0,wl,w5,w3,w1,wt] .lf) [6,w0,w6,wa,w5,w3,w8] (.nd .lf [6,w0,w6,w24,w5,w3,w1] .lf)) [6,w0,w6,w5,wd,w3,w8] (.nd (.nd .lf [6,w0,w6,w5,w20,w3,w1] .lf) [6,w0,w6,w5,w3,wb,w8] .lf))) [6,w0,w6,w5,w3,w29,w1] (.nd (.nd (.nd (.nd .lf [6,w0,w6,w5,w3,31359933,w1] .lf) [6,w0,w6,w5,w3,w38,w1] (.nd .lf [6,w0,w6,w5,w3,w1,w1x] .lf)) [6,w0,w6,w5,w3,ws,wh] (.nd (.nd .lf [6,w0,w6,w5,w3,ws,w8] .lf) [6,w0,w6,w5,w3,w8,w1x] (.nd .lf [6,w0,w6,w5,w3,w8,w1p] .lf))) [6,wj,w2,w4,w6,w5,w1] (.nd (.nd (.nd .lf [6,wj,w2,w4,w6,w3,w1] .lf) [6,wj,w2,w4,w5,w3,w1] (.nd .lf [6,wj,w2,w6,w5,w3,w1] .lf)) [6,wj,w4,w6,w5,w3,w1] (.nd (.nd .lf [6,wj,w4,w5,w3,w1] .lf) [6,wx,w2,w4,w6,w5,ws] .lf))))
def t93 : BT := .nd t94 [6,w0,wl,w6,w5,wf,w1] t95
def t89 : BT := .nd t90 [6,w0,w4,wa,w3,w1f,w1] t93
def t81 : BT := .nd t82 [6,w0,w2,w6,wb,w1l,w1] t89
def t65 : BT := .nd t66 [6,w0,w2,w4,w28,w5,w1] t81
def t100 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,wx,w2,w4,w6,wd,w1] .lf) [6,wx,w2,w4,w6,wc,w1] (.nd .lf [6,wx,w2,w4,w6,w3,ws] .lf)) [6,wx,w2,w4,w6,w3,wk] (.nd (.nd .lf [6,wx,w2,w4,w6,wb,w1] .lf) [6,wx,w2,w4,w6,w9,w1] (.nd .lf [6,wx,w2,w4,w5,w3,ws] .lf))) [6,wx,w2,w4,w5,w3,wk] (.nd (.nd (.nd .lf [6,wx,w2,w4,w5,wb,w1] .lf) [6,wx,w2,w4,wd,w3,w1] (.nd .lf [6,wx,w2,w6,w5,w3,ws] .lf)) [6,wx,w2,w6,w5,w3,wk] (.nd (.nd .lf [6,wx,w2,w6,w5,w9,w1] .lf) [6,wx,w2,w6,wc,w3,w1] (.nd .lf [6,wx,w1t,w6,w5,w3,w1] .lf)))) [6,wx,w17,w4,w5,w3,w1] (.nd (.nd (.nd (.nd .lf [6,wx,w4,w6,w5,w3,ws] .lf) [6,wx,w4,w6,w5,w3,wk] (.nd .lf [6,w2,w4,wl,w6,wc,w1] .lf)) [6,w2,w4,wl,w6,w9,w1] (.nd (.nd .lf [6,w2,w4,w6,wa,wc,w1] .lf) [6,w2,w4,w6,wa,w9,w1] (.nd .lf [6,w2,w4,w6,w5,ws,wk] .lf))) [6,w2,w4,w6,wd,wc,w1] (.nd (.nd (.nd .lf [6,w2,w4,w6,wd,w1w,w1] .lf) [6,w2,w4,w6,wd,w9,w1] (.nd .lf [6,w2,w4,w6,wd,w1,w14] .lf)) [6,w2,w4,w6,wd,w1,wk] (.nd (.nd .lf [6,w2,w4,w6,wc,w1w,w1] .lf) [6,w2,w4,w6,wc,wb,w1] .lf))))
def t101 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w2,w4,w6,wc,w1,w1p] .lf) [6,w2,w4,w6,w3,ws,wk] (.nd .lf [6,w2,w4,w6,wb,w9,w1] .lf)) [6,w2,w4,w6,wb,w1j,w1] (.nd (.nd .lf [6,w2,w4,w6,wb,w1,w14] .lf) [6,w2,w4,w6,wb,w1,wk] (.nd .lf [6,w2,w4,w6,w9,w1j,w1] .lf))) [6,w2,w4,w6,w9,w1,ws] (.nd (.nd (.nd .lf [6,w2,w4,w6,w9,w1,w1p] .lf) [6,w2,w4,wa,w5,wc,w1] (.nd .lf [6,w2,w4,wa,w5,w1,w14] .lf)) [6,w2,w4,wa,w5,w1,wk] (.nd (.nd .lf [6,w2,w4,wa,w3,w9,w1] .lf) [6,w2,w4,wa,w3,w1,w14] .lf))) [6,w2,w4,wa,w3,w1,wk] (.nd (.nd (.nd (.nd .lf [6,w2,w4,w5,wc,wb,w1] .lf) [6,w2,w4,w5,w3,ws,wk] (.nd .lf [6,w2,w4,w5,wb,w9,w1] .lf)) [6,w2,w4,w5,wb,w1j,w1] (.nd (.nd .lf [6,w2,w4,w5,wb,w1,w14] .lf) [6,w2,w4,w5,wb,w1,wk] (.nd .lf [6,w2,w4,wd,wc,w3,w1] .lf))) [6,w2,w4,wd,w1w,w3,w1] (.nd (.nd (.nd .lf [6,w2,w4,wd,w3,w9,w1] .lf) [6,w2,w4,wd,w3,w1,w14] (.nd .lf [6,w2,w4,wd,w3,w1,wk] .lf)) [6,w2,wl,w6,w5,w9,w1] (.nd (.nd .lf [6,w2,wl,w6,wc,w3,w1] .lf) [6,w2,w6,wa,w5,w9,w1] .lf))))
def t99 : BT := .nd t100 [6,w2,w4,w6,wc,w1,ws] t101
def t103 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w2,w6,w5,wd,w9,w1] .lf) [6,w2,w6,w5,w3,ws,wk] (.nd .lf [6,w2,w6,w5,wb,w9,w1] .lf)) [6,w2,w6,w5,w9,w1j,w1] (.nd (.nd .lf [6,w2,w6,w5,w9,w1,ws] .lf) [6,w2,w6,w5,w9,w1,w1p] (.nd .lf [6,w2,w6,wd,wc,w3,w1] .lf))) [6,w2,w6,wc,w1w,w3,w1] (.nd (.nd (.nd .lf [6,w2,w6,wc,w3,wb,w1] .lf) [6,w2,w6,wc,w3,w1,ws] (.nd .lf [6,w2,w6,wc,w3,w1,w1p] .lf)) [6,w4,w6,w5,w3,ws,wk] (.nd (.nd .lf [6,w4,w6,w5,wb,w9,w1] .lf) [6,w4,w6,wd,wc,w3,w1] .lf))) [6,wl,w6,w5,wc,w3,w1] (.nd (.nd (.nd (.nd .lf [6,wl,w6,w5,w3,w9,w1] .lf) [6,wl,w6,w5,w3,w1,w14] (.nd .lf [6,wl,w6,w5,w3,w1,wk] .lf)) [7,31,992,w7,w2,w4,w6,wc,w1] (.nd (.nd .lf [7,31,992,w7,w2,w4,w6,w9] .lf) [7,31,992,w7,w2,w4,w3,wt] (.nd .lf [7,31,992,w7,w2,w15,w6,w5,w1] .lf))) [7,31,992,w7,w2,w6,w5,w9] (.nd (.nd (.nd .lf [7,31,992,w7,w2,w5,w3,wt] .lf) [7,31,992,w7,w17,w4,w5,w3] (.nd .lf [7,31,992,w7,w4,w6,w3,wh] .lf)) [7,31,992,w7,w4,w1r,w5,w3] (.nd (.nd .lf [7,31,992,w7,w4,w5,w3,wh] .lf) [7,31,992,w7,w4,w5,w3,wt] .lf))))
def t104 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,31,992,w0,w2,w4,w6,wd,w1] .lf) [7,31,992,w0,w2,w4,w6,wb] (.nd .lf [7,31,992,w0,w2,w4,wa,w5,w1] .lf)) [7,31,992,w0,w2,w4,w5,wb] (.nd (.nd .lf [7,31,992,w0,w2,w6,w3,w8] .lf) [7,31,992,w0,w2,w5,w3,w8] (.nd .lf [7,31,992,w0,w1t,w6,w5,w3] .lf))) [7,31,992,w0,w4,w6,w3,wh] (.nd (.nd (.nd .lf [7,31,992,w0,w4,w5,w3,wh] .lf) [7,31,992,w0,wl,w6,w5,w3] (.nd .lf [7,31,992,w0,w6,w5,w3,wh] .lf)) [7,31,992,w0,w6,w5,w3,w8] (.nd (.nd .lf [7,31,992,w2,w4,w6,wd,w1] .lf) [7,31,992,w2,w4,w6,wc,w1] .lf))) [7,31,992,w2,w4,w6,wb,w1] (.nd (.nd (.nd (.nd .lf [7,31,992,w2,w4,w6,w9,w1] .lf) [7,31,992,w2,w4,w5,wb,w1] (.nd .lf [7,31,992,w2,w4,wd,w3,w1] .lf)) [7,31,992,w2,w6,w5,w9,w1] (.nd (.nd .lf [7,31,992,w2,w6,wc,w3,w1] .lf) [7,31,992,w1t,w6,w5,w3,w1] (.nd .lf [7,31,992,w17,w4,w5,w3,w1] .lf))) [7,31,we,w0,w4,w5,w3,w1] (.nd (.nd (.nd .lf [7,31,w7,w0,w2,w4,w6,w10,w1] .lf) [7,31,w7,w0,w2,w4,w6,w11] (.nd .lf [7,31,w7,w0,w2,w4,w1a,w5,w1] .lf)) [7,31,w7,w0,w2,w4,w5,w11] (.nd (.nd .lf [7,31,w7,w0,w2,w6,w3,w8] .lf) [7,31,w7,w0,w2,w5,w3,w8] .lf))))
def t102 : BT := .nd t103 [7,31,992,w7,w6,w5,w3,wh] t104
def t98 : BT := .nd t99 [6,w2,w6,wa,wc,w3,w1] t102
def t107 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,31,w7,w0,w4,w6,w5,w11] .lf) [7,31,w7,w0,w6,w5,w3,w8] (.nd .lf [7,31,w7,w2,w4,w6,w10,w1] .lf)) [7,31,w7,w2,w4,w6,wc,w1] (.nd (.nd .lf [7,31,w7,w2,w4,w6,w11,w1] .lf) [7,31,w7,w2,w4,w6,w9,w1] (.nd .lf [7,31,w7,w2,w4,w5,w11,w1] .lf))) [7,31,w7,w2,w4,w10,w3,w1] (.nd (.nd (.nd .lf [7,31,w7,w2,w6,w5,w9,w1] .lf) [7,31,w7,w2,w6,wc,w3,w1] (.nd .lf [7,31,w7,w4,w6,w5,w11,w1] .lf)) [7,31,w7,w4,w6,w10,w3,w1] (.nd (.nd .lf [7,31,w0,w2,w4,w6,w10,w1] .lf) [7,31,w0,w2,w4,w6,wd,w1] (.nd .lf [7,31,w0,w2,w4,w6,w11,w1] .lf)))) [7,31,w0,w2,w4,w6,wb,w1] (.nd (.nd (.nd (.nd .lf [7,31,w0,w2,w4,w1a,w5,w1] .lf) [7,31,w0,w2,w4,w1a,w3,w1] (.nd .lf [7,31,w0,w2,w4,wa,w5,w1] .lf)) [7,31,w0,w2,w4,wa,w3,w1] (.nd (.nd .lf [7,31,w0,w2,w4,w5,w11,w1] .lf) [7,31,w0,w2,w4,w5,wb,w1] (.nd .lf [7,31,w0,w2,w4,w10,w3,w1] .lf))) [7,31,w0,w2,w4,wd,w3,w1] (.nd (.nd (.nd .lf [7,31,w0,w4,w6,w5,w11,w1] .lf) [7,31,w0,w4,w6,w10,w3,w1] (.nd .lf [7,31,w0,w4,w1a,w5,w3,w1] .lf)) [7,31,w0,wl,w6,w5,w3,w1] (.nd (.nd .lf [7,992,we,w0,w4,w5,w3,w1] .lf) [7,992,w7,w0,w2,w4,w6,wz,w1] .lf))))
def t108 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,992,w7,w0,w2,w4,w1b,w5,w1] .lf) [7,992,w7,w0,w2,w4,w5,w12] (.nd .lf [7,992,w7,w0,w2,w6,w3,w8] .lf)) [7,992,w7,w0,w2,w5,w3,w8] (.nd (.nd .lf [7,992,w7,w0,w1y,w4,w6,w5,w1] .lf) [7,992,w7,w0,w4,w6,w5,w12] (.nd .lf [7,992,w7,w0,w6,w5,w3,w8] .lf))) [7,992,w7,w2,w4,w6,wz,w1] (.nd (.nd (.nd .lf [7,992,w7,w2,w4,w6,wc,w1] .lf) [7,992,w7,w2,w4,w6,w12,w1] (.nd .lf [7,992,w7,w2,w4,w6,w9,w1] .lf)) [7,992,w7,w2,w4,w5,w12,w1] (.nd (.nd .lf [7,992,w7,w2,w4,wz,w3,w1] .lf) [7,992,w7,w2,w6,w5,w9,w1] .lf))) [7,992,w7,w2,w6,wc,w3,w1] (.nd (.nd (.nd (.nd .lf [7,992,w7,w4,w6,w5,w12,w1] .lf) [7,992,w7,w4,w6,wz,w3,w1] (.nd .lf [7,992,w0,w2,w4,w6,wz,w1] .lf)) [7,992,w0,w2,w4,w6,wd,w1] (.nd (.nd .lf [7,992,w0,w2,w4,w6,w12,w1] .lf) [7,992,w0,w2,w4,w6,wb,w1] (.nd .lf [7,992,w0,w2,w4,w1b,w5,w1] .lf))) [7,992,w0,w2,w4,w1b,w3,w1] (.nd (.nd (.nd .lf [7,992,w0,w2,w4,wa,w5,w1] .lf) [7,992,w0,w2,w4,wa,w3,w1] (.nd .lf [7,992,w0,w2,w4,w5,w12,w1] .lf)) [7,992,w0,w2,w4,w5,wb,w1] (.nd (.nd .lf [7,992,w0,w2,w4,wz,w3,w1] .lf) [7,992,w0,w2,w4,wd,w3,w1] .lf))))
def t106 : BT := .nd t107 [7,992,w7,w0,w2,w4,w6,w12] t108
def t110 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,992,w0,w4,w6,wz,w3,w1] .lf) [7,992,w0,w4,w1b,w5,w3,w1] (.nd .lf [7,992,w0,wl,w6,w5,w3,w1] .lf)) [7,wo,w7,w0,w2,w4,w6,w5] (.nd (.nd .lf [7,wo,w7,w0,w2,w4,w6,w5,w1] .lf) [7,wo,w7,w0,w2,w4,w6,w3] (.nd .lf [7,wo,w7,w0,w2,w4,w5,w3] .lf))) [7,wo,w7,w0,w2,w6,w5,w3] (.nd (.nd (.nd .lf [7,wo,w7,w0,w4,w6,w5,w3] .lf) [7,wo,w7,w2,w4,w6,w5,w1] (.nd .lf [7,wo,w7,w2,w4,w6,w3,w1] .lf)) [7,wo,w7,w2,w4,w5,w3,w1] (.nd (.nd .lf [7,wo,w7,w2,w6,w5,w3,w1] .lf) [7,wo,w7,w4,w6,w5,w3,w1] .lf))) [7,wo,w0,w2,w4,w6,w5,w1] (.nd (.nd (.nd (.nd .lf [7,wo,w0,w2,w4,w6,w3,w1] .lf) [7,wo,w0,w2,w4,w5,w3,w1] (.nd .lf [7,wo,w0,w2,w6,w5,w3,w1] .lf)) [7,wo,w0,w4,w6,w5,w3,w1] (.nd (.nd .lf [7,we,w7,w0,w4,w5,w3,w1] .lf) [7,we,w0,w2,w4,w6,w5,w1] (.nd .lf [7,we,w0,w2,w4,w6,w3,w1] .lf))) [7,we,w0,w2,w4,w5,w3,w1] (.nd (.nd (.nd .lf [7,we,w0,w2,w6,w5,w3,w1] .lf) [7,we,w0,w4,w6,w5,w3,w1] (.nd .lf [7,we,w0,w4,w5,w3,w1] .lf)) [7,w39,w7,w0,w4,w5,w3,w1] (.nd (.nd .lf [7,w7,w2m,w0,w2,w4,w3,w1] .lf) [7,w7,w1v,w0,w2,w4,w3,w1] .lf))))
def t111 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w7,w0,w1g,w2,w4,w6,w3] .lf) [7,w7,w0,w1g,w2,w4,w5,w3] (.nd .lf [7,w7,w0,w1g,w2,w6,w5,w3] .lf)) [7,w7,w0,w1g,w4,w6,w5,w3] (.nd (.nd .lf [7,w7,w0,w2,w4,w6,w46,w1] .lf) [7,w7,w0,w2,w4,w6,w5,w1] (.nd .lf [7,w7,w0,w2,w4,w6,w5,w1,w14] .lf))) [7,w7,w0,w2,w4,w6,w5,ws] (.nd (.nd (.nd .lf [7,w7,w0,w2,w4,w6,w5,w8] .lf) [7,w7,w0,w2,w4,w6,w5,w16] (.nd .lf [7,w7,w0,w2,w4,w6,w5,wk] .lf)) [7,w7,w0,w2,w4,w6,wz,w1] (.nd (.nd .lf [7,w7,w0,w2,w4,w6,w10,w1] .lf) [7,w7,w0,w2,w4,w6,wd,w1] .lf))) [7,w7,w0,w2,w4,w6,wc,w1] (.nd (.nd (.nd (.nd .lf [7,w7,w0,w2,w4,w6,w13,w1] .lf) [7,w7,w0,w2,w4,w6,wn,w1] (.nd .lf [7,w7,w0,w2,w4,w6,wv,w1] .lf)) [7,w7,w0,w2,w4,w6,w1d,w1] (.nd (.nd .lf [7,w7,w0,w2,w4,w6,w2q,w1] .lf) [7,w7,w0,w2,w4,w6,w3,w1] (.nd .lf [7,w7,w0,w2,w4,w6,w3,ws] .lf))) [7,w7,w0,w2,w4,w6,w3,w8] (.nd (.nd (.nd .lf [7,w7,w0,w2,w4,w6,w3,w16] .lf) [7,w7,w0,w2,w4,w6,w3,wk] (.nd .lf [7,w7,w0,w2,w4,w6,w12,w1] .lf)) [7,w7,w0,w2,w4,w6,w11,w1] (.nd (.nd .lf [7,w7,w0,w2,w4,w6,wb,w1] .lf) [7,w7,w0,w2,w4,w6,w9,w1] .lf))))
def t109 : BT := .nd t110 [7,w7,w0,w1g,w2,w4,w6,w5] t111
def t105 : BT := .nd t106 [7,992,w0,w4,w6,w5,w12,w1] t109
def t97 : BT := .nd t98 [7,31,w7,w0,w1z,w4,w6,w5,w1] t105
def t115 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w7,w0,w2,w4,w6,wq,w1] .lf) [7,w7,w0,w2,w4,w6,wr,w1] (.nd .lf [7,w7,w0,w2,w4,w6,w1i,w1] .lf)) [7,w7,w0,w2,w4,w1b,w5,w1] (.nd (.nd .lf [7,w7,w0,w2,w4,w1b,w3,w1] .lf) [7,w7,w0,w2,w4,w1a,w5,w1] (.nd .lf [7,w7,w0,w2,w4,w1a,w3,w1] .lf))) [7,w7,w0,w2,w4,wa,w5,w1] (.nd (.nd (.nd .lf [7,w7,w0,w2,w4,wa,w3,w1] .lf) [7,w7,w0,w2,w4,wg,w5,w1] (.nd .lf [7,w7,w0,w2,w4,wg,w3,w1] .lf)) [7,w7,w0,w2,w4,ww,w5,w1] (.nd (.nd .lf [7,w7,w0,w2,w4,ww,w3,w1] .lf) [7,w7,w0,w2,w4,w5,wv,w1] (.nd .lf [7,w7,w0,w2,w4,w5,w1d,w1] .lf)))) [7,w7,w0,w2,w4,w5,w3,w1] (.nd (.nd (.nd (.nd .lf [7,w7,w0,w2,w4,w5,w3,ws] .lf) [7,w7,w0,w2,w4,w5,w3,w8] (.nd .lf [7,w7,w0,w2,w4,w5,w3,w16] .lf)) [7,w7,w0,w2,w4,w5,w3,wk] (.nd (.nd .lf [7,w7,w0,w2,w4,w5,w12,w1] .lf) [7,w7,w0,w2,w4,w5,w11,w1] (.nd .lf [7,w7,w0,w2,w4,w5,wb,w1] .lf))) [7,w7,w0,w2,w4,w5,wu,w1] (.nd (.nd (.nd .lf [7,w7,w0,w2,w4,w5,wq,w1] .lf) [7,w7,w0,w2,w4,w5,wf,w1] (.nd .lf [7,w7,w0,w2,w4,w5,w1m,w1] .lf)) [7,w7,w0,w2,w4,wz,w3,w1] (.nd (.nd .lf [7,w7,w0,w2,w4,w10,w3,w1] .lf) [7,w7,w0,w2,w4,wd,w3,w1] .lf))))
def t116 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w7,w0,w2,w4,wn,w3,w1] .lf) [7,w7,w0,w2,w4,w3,wr,w1] (.nd .lf [7,w7,w0,w2,w4,w3,w1i,w1] .lf)) [7,w7,w0,w2,w4,w3,wf,w1] (.nd (.nd .lf [7,w7,w0,w2,w4,w3,w1m,w1] .lf) [7,w7,w0,w2,w4,w3,w1,wt] (.nd .lf [7,w7,w0,w2,w4,w3,w1,w19] .lf))) [7,w7,w0,w2,w15,w6,w5,w1] (.nd (.nd (.nd .lf [7,w7,w0,w2,w15,w6,w3,w1] .lf) [7,w7,w0,w2,wi,w6,w5,w1] (.nd .lf [7,w7,w0,w2,wi,w6,w3,w1] .lf)) [7,w7,w0,w2,wi,w5,w3,w1] (.nd (.nd .lf [7,w7,w0,w2,w6,ww,w5,w1] .lf) [7,w7,w0,w2,w6,ww,w3,w1] .lf))) [7,w7,w0,w2,w6,w5,wn,w1] (.nd (.nd (.nd (.nd .lf [7,w7,w0,w2,w6,w5,w1d,w1] .lf) [7,w7,w0,w2,w6,w5,w3,w1] (.nd .lf [7,w7,w0,w2,w6,w5,w3,ws] .lf)) [7,w7,w0,w2,w6,w5,w3,w8] (.nd (.nd .lf [7,w7,w0,w2,w6,w5,w3,w16] .lf) [7,w7,w0,w2,w6,w5,w3,wk] (.nd .lf [7,w7,w0,w2,w6,w5,w9,w1] .lf))) [7,w7,w0,w2,w6,w5,wu,w1] (.nd (.nd (.nd .lf [7,w7,w0,w2,w6,w5,wr,w1] .lf) [7,w7,w0,w2,w6,w5,wf,w1] (.nd .lf [7,w7,w0,w2,w6,w5,w1l,w1] .lf)) [7,w7,w0,w2,w6,wc,w3,w1] (.nd (.nd .lf [7,w7,w0,w2,w6,w13,w3,w1] .lf) [7,w7,w0,w2,w6,wv,w3,w1] .lf))))
def t114 : BT := .nd t115 [7,w7,w0,w2,w4,w13,w3,w1] t116
def t118 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w7,w0,w2,w6,w3,w1i,w1] .lf) [7,w7,w0,w2,w6,w3,wf,w1] (.nd .lf [7,w7,w0,w2,w6,w3,w1l,w1] .lf)) [7,w7,w0,w2,w6,w3,w1,w8] (.nd (.nd .lf [7,w7,w0,w2,w6,w3,w1,w19] .lf) [7,w7,w0,w2,w6,w3,w8] (.nd .lf [7,w7,w0,w2,wg,w5,w3,w1] .lf))) [7,w7,w0,w2,w5,wn,w3,w1] (.nd (.nd (.nd .lf [7,w7,w0,w2,w5,wv,w3,w1] .lf) [7,w7,w0,w2,w5,w3,wq,w1] (.nd .lf [7,w7,w0,w2,w5,w3,wr,w1] .lf)) [7,w7,w0,w2,w5,w3,w1m,w1] (.nd (.nd .lf [7,w7,w0,w2,w5,w3,w1l,w1] .lf) [7,w7,w0,w2,w5,w3,w1,w8] .lf))) [7,w7,w0,w2,w5,w3,w1,wt] (.nd (.nd (.nd (.nd .lf [7,w7,w0,w2,w5,w3,w8] .lf) [7,w7,w0,w1y,w4,w6,w5,w1] (.nd .lf [7,w7,w0,w1y,w4,w6,w3,w1] .lf)) [7,w7,w0,w1y,w4,w5,w3,w1] (.nd (.nd .lf [7,w7,w0,w1z,w4,w6,w5,w1] .lf) [7,w7,w0,w1z,w4,w6,w3,w1] (.nd .lf [7,w7,w0,w1z,w4,w5,w3,w1] .lf))) [7,w7,w0,w1t,w6,w5,w3,w1] (.nd (.nd (.nd .lf [7,w7,w0,w17,w4,w5,w3,w1] .lf) [7,w7,w0,w4,wi,w6,w5,w1] (.nd .lf [7,w7,w0,w4,wi,w6,w3,w1] .lf)) [7,w7,w0,w4,wi,w5,w3,w1] (.nd (.nd .lf [7,w7,w0,w4,w6,wg,w5,w1] .lf) [7,w7,w0,w4,w6,wg,w3,w1] .lf))))
def t119 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w7,w0,w4,w6,w5,w1d,w1] .lf) [7,w7,w0,w4,w6,w5,w3,w1] (.nd .lf [7,w7,w0,w4,w6,w5,w3,ws] .lf)) [7,w7,w0,w4,w6,w5,w3,w8] (.nd (.nd .lf [7,w7,w0,w4,w6,w5,w3,w16] .lf) [7,w7,w0,w4,w6,w5,w3,wk] (.nd .lf [7,w7,w0,w4,w6,w5,w12,w1] .lf))) [7,w7,w0,w4,w6,w5,w11,w1] (.nd (.nd (.nd .lf [7,w7,w0,w4,w6,w5,wq,w1] .lf) [7,w7,w0,w4,w6,w5,wr,w1] (.nd .lf [7,w7,w0,w4,w6,w5,wf,w1] .lf)) [7,w7,w0,w4,w6,w5,w1f,w1] (.nd (.nd .lf [7,w7,w0,w4,w6,wz,w3,w1] .lf) [7,w7,w0,w4,w6,w10,w3,w1] .lf))) [7,w7,w0,w4,w6,wn,w3,w1] (.nd (.nd (.nd (.nd .lf [7,w7,w0,w4,w6,wv,w3,w1] .lf) [7,w7,w0,w4,w6,w3,wu,w1] (.nd .lf [7,w7,w0,w4,w6,w3,w1i,w1] .lf)) [7,w7,w0,w4,w6,w3,wf,w1] (.nd (.nd .lf [7,w7,w0,w4,w6,w3,w1f,w1] .lf) [7,w7,w0,w4,w6,w3,w1,wh] (.nd .lf [7,w7,w0,w4,w6,w3,w1,w19] .lf))) [7,w7,w0,w4,w1b,w5,w3,w1] (.nd (.nd (.nd .lf [7,w7,w0,w4,w1a,w5,w3,w1] .lf) [7,w7,w0,w4,w1r,w5,w3,w1] (.nd .lf [7,w7,w0,w4,ww,w5,w3,w1] .lf)) [7,w7,w0,w4,w5,w13,w3,w1] (.nd (.nd .lf [7,w7,w0,w4,w5,wv,w3,w1] .lf) [7,w7,w0,w4,w5,w3,wu,w1] .lf))))
def t117 : BT := .nd t118 [7,w7,w0,w4,w6,w5,w13,w1] t119
def t113 : BT := .nd t114 [7,w7,w0,w2,w6,w3,wq,w1] t117
def t122 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w7,w0,w4,w5,w3,w1m,w1] .lf) [7,w7,w0,w4,w5,w3,w1f,w1] (.nd .lf [7,w7,w0,w4,w5,w3,w1,wh] .lf)) [7,w7,w0,w4,w5,w3,w1,wt] (.nd (.nd .lf [7,w7,w0,wl,w6,w5,w3,w1] .lf) [7,w7,w0,w6,wg,w5,w3,w1] (.nd .lf [7,w7,w0,w6,ww,w5,w3,w1] .lf))) [7,w7,w0,w6,w5,w13,w3,w1] (.nd (.nd (.nd .lf [7,w7,w0,w6,w5,wn,w3,w1] .lf) [7,w7,w0,w6,w5,w3,wu,w1] (.nd .lf [7,w7,w0,w6,w5,w3,wq,w1] .lf)) [7,w7,w0,w6,w5,w3,w1l,w1] (.nd (.nd .lf [7,w7,w0,w6,w5,w3,w1f,w1] .lf) [7,w7,w0,w6,w5,w3,w1,wh] .lf))) [7,w7,w0,w6,w5,w3,w1,w8] (.nd (.nd (.nd (.nd .lf [7,w7,w0,w6,w5,w3,w8] .lf) [7,w7,wx,w2,w4,w6,w5,w1] (.nd .lf [7,w7,wx,w2,w4,w6,w3,w1] .lf)) [7,w7,wx,w2,w4,w5,w3,w1] (.nd (.nd .lf [7,w7,wx,w2,w6,w5,w3,w1] .lf) [7,w7,wx,w4,w6,w5,w3,w1] (.nd .lf [7,w7,w2,w4,w6,w5,wc,w1] .lf))) [7,w7,w2,w4,w6,w5,w9,w1] (.nd (.nd (.nd .lf [7,w7,w2,w4,w6,w5,w1,w14] .lf) [7,w7,w2,w4,w6,w5,w1,wk] (.nd .lf [7,w7,w2,w4,w6,wc,w3,w1] .lf)) [7,w7,w2,w4,w6,wc,w1] (.nd (.nd .lf [7,w7,w2,w4,w6,w3,w9,w1] .lf) [7,w7,w2,w4,w6,w3,w1,w14] .lf))))
def t123 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w7,w2,w4,w6,w9,w1] .lf) [7,w7,w2,w4,w5,wc,w3,w1] (.nd .lf [7,w7,w2,w4,w5,w3,w9,w1] .lf)) [7,w7,w2,w4,w5,w3,w1,w14] (.nd (.nd .lf [7,w7,w2,w4,w5,w3,w1,wk] .lf) [7,w7,w2,w6,w5,wc,w3,w1] (.nd .lf [7,w7,w2,w6,w5,w3,w9,w1] .lf))) [7,w7,w2,w6,w5,w3,w1,w14] (.nd (.nd (.nd .lf [7,w7,w2,w6,w5,w3,w1,wk] .lf) [7,w7,w2,w6,w5,w9,w1] (.nd .lf [7,w7,w2,w6,wc,w3,w1] .lf)) [7,w7,w4,w6,w5,wc,w3,w1] (.nd (.nd .lf [7,w7,w4,w6,w5,w3,w9,w1] .lf) [7,w7,w4,w6,w5,w3,w1,w14] .lf))) [7,w7,w4,w6,w5,w3,w1,wk] (.nd (.nd (.nd (.nd .lf [7,w0,wx,w2,w4,w6,w5,w1] .lf) [7,w0,wx,w2,w4,w6,w3,w1] (.nd .lf [7,w0,wx,w2,w4,w5,w3,w1] .lf)) [7,w0,wx,w2,w6,w5,w3,w1] (.nd (.nd .lf [7,w0,wx,w4,w6,w5,w3,w1] .lf) [7,w0,w2,w4,wl,w6,w5,w1] (.nd .lf [7,w0,w2,w4,wl,w6,w3,w1] .lf))) [7,w0,w2,w4,wl,w5,w3,w1] (.nd (.nd (.nd .lf [7,w0,w2,w4,w6,wa,w5,w1] .lf) [7,w0,w2,w4,w6,wa,w3,w1] (.nd .lf [7,w0,w2,w4,w6,w5,wd,w1] .lf)) [7,w0,w2,w4,w6,w5,wb,w1] (.nd (.nd .lf [7,w0,w2,w4,w6,w5,w1,ws] .lf) [7,w0,w2,w4,w6,w5,w1,w1p] .lf))))
def t121 : BT := .nd t122 [7,w7,w2,w4,w6,w3,w1,wk] t123
def t125 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w0,w2,w4,w6,wd,w1] .lf) [7,w0,w2,w4,w6,w3,wb,w1] (.nd .lf [7,w0,w2,w4,w6,w3,w1,ws] .lf)) [7,w0,w2,w4,w6,w3,w1,w1p] (.nd (.nd .lf [7,w0,w2,w4,w6,wb,w1] .lf) [7,w0,w2,w4,wa,w5,w3,w1] (.nd .lf [7,w0,w2,w4,wa,w5,w1] .lf))) [7,w0,w2,w4,wa,w3,w1] (.nd (.nd (.nd .lf [7,w0,w2,w4,w5,wd,w3,w1] .lf) [7,w0,w2,w4,w5,w3,wb,w1] (.nd .lf [7,w0,w2,w4,w5,w3,w1,ws] .lf)) [7,w0,w2,w4,w5,w3,w1,w1p] (.nd (.nd .lf [7,w0,w2,w4,w5,wb,w1] .lf) [7,w0,w2,w4,wd,w3,w1] .lf))) [7,w0,w2,wl,w6,w5,w3,w1] (.nd (.nd (.nd (.nd .lf [7,w0,w2,w6,wa,w5,w3,w1] .lf) [7,w0,w2,w6,w5,wd,w3,w1] (.nd .lf [7,w0,w2,w6,w5,w3,wb,w1] .lf)) [7,w0,w2,w6,w5,w3,w1,ws] (.nd (.nd .lf [7,w0,w2,w6,w5,w3,w1,w1p] .lf) [7,w0,w4,wl,w6,w5,w3,w1] (.nd .lf [7,w0,w4,w6,wa,w5,w3,w1] .lf))) [7,w0,w4,w6,w5,wd,w3,w1] (.nd (.nd (.nd .lf [7,w0,w4,w6,w5,w3,wb,w1] .lf) [7,w0,w4,w6,w5,w3,w1,ws] (.nd .lf [7,w0,w4,w6,w5,w3,w1,w1p] .lf)) [7,w0,wl,w6,w5,w3,w1] (.nd (.nd .lf [8,31,992,w7,w0,w2,w4,w6,w5] .lf) [8,31,992,w7,w0,w2,w4,w6,w5,w1] .lf))))
def t126 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,31,992,w7,w0,w2,w4,w5,w3] .lf) [8,31,992,w7,w0,w2,w6,w5,w3] (.nd .lf [8,31,992,w7,w0,w4,w6,w5,w3] .lf)) [8,31,992,w7,w2,w4,w6,w5,w1] (.nd (.nd .lf [8,31,992,w7,w2,w4,w6,w3,w1] .lf) [8,31,992,w7,w2,w4,w5,w3,w1] (.nd .lf [8,31,992,w7,w2,w6,w5,w3,w1] .lf))) [8,31,992,w7,w4,w6,w5,w3,w1] (.nd (.nd (.nd .lf [8,31,992,w0,w2,w4,w6,w5,w1] .lf) [8,31,992,w0,w2,w4,w6,w3,w1] (.nd .lf [8,31,992,w0,w2,w4,w5,w3,w1] .lf)) [8,31,992,w0,w2,w6,w5,w3,w1] (.nd (.nd .lf [8,31,992,w0,w4,w6,w5,w3,w1] .lf) [8,31,w7,w0,w2,w4,w6,w5,w1] .lf))) [8,31,w7,w0,w2,w4,w6,w3,w1] (.nd (.nd (.nd (.nd .lf [8,31,w7,w0,w2,w4,w5,w3,w1] .lf) [8,31,w7,w0,w2,w6,w5,w3,w1] (.nd .lf [8,31,w7,w0,w4,w6,w5,w3,w1] .lf)) [8,992,w7,w0,w2,w4,w6,w5,w1] (.nd (.nd .lf [8,992,w7,w0,w2,w4,w6,w3,w1] .lf) [8,992,w7,w0,w2,w4,w5,w3,w1] (.nd .lf [8,992,w7,w0,w2,w6,w5,w3,w1] .lf))) [8,992,w7,w0,w4,w6,w5,w3,w1] (.nd (.nd (.nd .lf [8,w7,w0,w2,w4,w6,w5,w3,w1] .lf) [8,w7,w0,w2,w4,w6,w5,w1] (.nd .lf [8,w7,w0,w2,w4,w6,w3,w1] .lf)) [8,w7,w0,w2,w4,w5,w3,w1] (.nd (.nd .lf [8,w7,w0,w2,w6,w5,w3,w1] .lf) [8,w7,w0,w4,w6,w5,w3,w1] .lf))))
def t124 : BT := .nd t125 [8,31,992,w7,w0,w2,w4,w6,w3] t126
def t120 : BT := .nd t121 [7,w0,w2,w4,w6,wd,w3,w1] t124
def t112 : BT := .nd t113 [7,w7,w0,w4,w5,w3,wr,w1] t120
def t96 : BT := .nd t97 [7,w7,w0,w2,w4,w6,wu,w1] t112
def t64 : BT := .nd t65 [6,wx,w2,w4,w6,w5,wk] t96
def t0 : BT := .nd t1 [6,w7,w0,w6,w13,wu,w1] t64

def chk (k : List ℕ) := stepOK M_ Y_ PD_ PM_ G_ t0 k []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h6 : treeTest chk t6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h7 : treeTest chk t7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : treeTest chk t5 = true := treeTest_node (by decide +kernel) h6 h7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h9 : treeTest chk t9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h10 : treeTest chk t10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h8 : treeTest chk t8 = true := treeTest_node (by decide +kernel) h9 h10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : treeTest chk t4 = true := treeTest_node (by decide +kernel) h5 h8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h13 : treeTest chk t13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 : treeTest chk t14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 : treeTest chk t12 = true := treeTest_node (by decide +kernel) h13 h14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h16 : treeTest chk t16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h17 : treeTest chk t17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h15 : treeTest chk t15 = true := treeTest_node (by decide +kernel) h16 h17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h11 : treeTest chk t11 = true := treeTest_node (by decide +kernel) h12 h15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : treeTest chk t3 = true := treeTest_node (by decide +kernel) h4 h11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h21 : treeTest chk t21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h22 : treeTest chk t22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h20 : treeTest chk t20 = true := treeTest_node (by decide +kernel) h21 h22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h24 : treeTest chk t24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h25 : treeTest chk t25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h23 : treeTest chk t23 = true := treeTest_node (by decide +kernel) h24 h25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h19 : treeTest chk t19 = true := treeTest_node (by decide +kernel) h20 h23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h28 : treeTest chk t28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h29 : treeTest chk t29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h27 : treeTest chk t27 = true := treeTest_node (by decide +kernel) h28 h29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h31 : treeTest chk t31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h32 : treeTest chk t32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h30 : treeTest chk t30 = true := treeTest_node (by decide +kernel) h31 h32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h26 : treeTest chk t26 = true := treeTest_node (by decide +kernel) h27 h30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h18 : treeTest chk t18 = true := treeTest_node (by decide +kernel) h19 h26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : treeTest chk t2 = true := treeTest_node (by decide +kernel) h3 h18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h37 : treeTest chk t37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h38 : treeTest chk t38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h36 : treeTest chk t36 = true := treeTest_node (by decide +kernel) h37 h38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h40 : treeTest chk t40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h41 : treeTest chk t41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h39 : treeTest chk t39 = true := treeTest_node (by decide +kernel) h40 h41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h35 : treeTest chk t35 = true := treeTest_node (by decide +kernel) h36 h39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h44 : treeTest chk t44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h45 : treeTest chk t45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h43 : treeTest chk t43 = true := treeTest_node (by decide +kernel) h44 h45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h47 : treeTest chk t47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h48 : treeTest chk t48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h46 : treeTest chk t46 = true := treeTest_node (by decide +kernel) h47 h48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h42 : treeTest chk t42 = true := treeTest_node (by decide +kernel) h43 h46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h34 : treeTest chk t34 = true := treeTest_node (by decide +kernel) h35 h42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h52 : treeTest chk t52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h53 : treeTest chk t53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h51 : treeTest chk t51 = true := treeTest_node (by decide +kernel) h52 h53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h55 : treeTest chk t55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h56 : treeTest chk t56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h54 : treeTest chk t54 = true := treeTest_node (by decide +kernel) h55 h56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h50 : treeTest chk t50 = true := treeTest_node (by decide +kernel) h51 h54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h59 : treeTest chk t59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h60 : treeTest chk t60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h58 : treeTest chk t58 = true := treeTest_node (by decide +kernel) h59 h60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h62 : treeTest chk t62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h63 : treeTest chk t63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h61 : treeTest chk t61 = true := treeTest_node (by decide +kernel) h62 h63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h57 : treeTest chk t57 = true := treeTest_node (by decide +kernel) h58 h61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h49 : treeTest chk t49 = true := treeTest_node (by decide +kernel) h50 h57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h33 : treeTest chk t33 = true := treeTest_node (by decide +kernel) h34 h49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : treeTest chk t1 = true := treeTest_node (by decide +kernel) h2 h33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h69 : treeTest chk t69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h70 : treeTest chk t70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h68 : treeTest chk t68 = true := treeTest_node (by decide +kernel) h69 h70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h72 : treeTest chk t72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h73 : treeTest chk t73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h71 : treeTest chk t71 = true := treeTest_node (by decide +kernel) h72 h73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h67 : treeTest chk t67 = true := treeTest_node (by decide +kernel) h68 h71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h76 : treeTest chk t76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h77 : treeTest chk t77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h75 : treeTest chk t75 = true := treeTest_node (by decide +kernel) h76 h77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h79 : treeTest chk t79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h80 : treeTest chk t80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h78 : treeTest chk t78 = true := treeTest_node (by decide +kernel) h79 h80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h74 : treeTest chk t74 = true := treeTest_node (by decide +kernel) h75 h78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h66 : treeTest chk t66 = true := treeTest_node (by decide +kernel) h67 h74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h84 : treeTest chk t84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h85 : treeTest chk t85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h83 : treeTest chk t83 = true := treeTest_node (by decide +kernel) h84 h85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h87 : treeTest chk t87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h88 : treeTest chk t88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h86 : treeTest chk t86 = true := treeTest_node (by decide +kernel) h87 h88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h82 : treeTest chk t82 = true := treeTest_node (by decide +kernel) h83 h86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h91 : treeTest chk t91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h92 : treeTest chk t92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h90 : treeTest chk t90 = true := treeTest_node (by decide +kernel) h91 h92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h94 : treeTest chk t94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h95 : treeTest chk t95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h93 : treeTest chk t93 = true := treeTest_node (by decide +kernel) h94 h95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h89 : treeTest chk t89 = true := treeTest_node (by decide +kernel) h90 h93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h81 : treeTest chk t81 = true := treeTest_node (by decide +kernel) h82 h89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h65 : treeTest chk t65 = true := treeTest_node (by decide +kernel) h66 h81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h100 : treeTest chk t100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h101 : treeTest chk t101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h99 : treeTest chk t99 = true := treeTest_node (by decide +kernel) h100 h101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h103 : treeTest chk t103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h104 : treeTest chk t104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h102 : treeTest chk t102 = true := treeTest_node (by decide +kernel) h103 h104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h98 : treeTest chk t98 = true := treeTest_node (by decide +kernel) h99 h102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h107 : treeTest chk t107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h108 : treeTest chk t108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h106 : treeTest chk t106 = true := treeTest_node (by decide +kernel) h107 h108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h110 : treeTest chk t110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h111 : treeTest chk t111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h109 : treeTest chk t109 = true := treeTest_node (by decide +kernel) h110 h111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h105 : treeTest chk t105 = true := treeTest_node (by decide +kernel) h106 h109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h97 : treeTest chk t97 = true := treeTest_node (by decide +kernel) h98 h105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h115 : treeTest chk t115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h116 : treeTest chk t116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h114 : treeTest chk t114 = true := treeTest_node (by decide +kernel) h115 h116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h118 : treeTest chk t118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h119 : treeTest chk t119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h117 : treeTest chk t117 = true := treeTest_node (by decide +kernel) h118 h119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h113 : treeTest chk t113 = true := treeTest_node (by decide +kernel) h114 h117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h122 : treeTest chk t122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h123 : treeTest chk t123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h121 : treeTest chk t121 = true := treeTest_node (by decide +kernel) h122 h123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h125 : treeTest chk t125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h126 : treeTest chk t126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h124 : treeTest chk t124 = true := treeTest_node (by decide +kernel) h125 h126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h120 : treeTest chk t120 = true := treeTest_node (by decide +kernel) h121 h124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h112 : treeTest chk t112 = true := treeTest_node (by decide +kernel) h113 h120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h96 : treeTest chk t96 = true := treeTest_node (by decide +kernel) h97 h112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h64 : treeTest chk t64 = true := treeTest_node (by decide +kernel) h65 h96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : treeTest chk t0 = true := treeTest_node (by decide +kernel) h1 h64

theorem hT : ∀ x, t0.mem x = true → ∃ h, stepOK M_ Y_ PD_ PM_ G_ t0 x h = true := by
  intro x hx
  exact ⟨[], treeTest_sound t0 h0 x (BT.mem_toList t0 x hx)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound (f : BFn 10) (hy : encL f L_ = Y_) (hnc : ∃ a b : Fin 10 → Bool, f a ≠ f b) :
    ∀ s, HasCircuitSize 10 f s → 9 ≤ s :=
  lb_cert f L_ M_ Y_ XS_ PD_ PM_ G_ t0 8 9 rfl (by decide +kernel) hy (by decide +kernel)
    hnc (by decide +kernel) (by decide +kernel) hT (by decide +kernel)

theorem oneEach_point : ∀ i j : Fin 5,
    List.ofFn (pt 10 (2 ^ i.val + 2 ^ (5 + j.val))) = PEqualNP.Represents.oneEach i j := by
  decide +kernel

theorem lowerS (C : PEqualNP.CircuitLowerBounds.Circuit) (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895618 (5 * i.val + j.val)) C) : 9 ≤ C.size := by
  let f : BFn 10 := fun x => C.eval (List.ofFn x)
  have p (i j : Fin 5) : f (pt 10 (2 ^ i.val + 2 ^ (5 + j.val))) = Nat.testBit 15895618 (5 * i.val + j.val) := by
    change C.eval _ = _
    rw [oneEach_point i j]
    exact hrep i j
  have e0 : f (pt 10 33) = false := p 0 0
  have e1 : f (pt 10 65) = true := p 0 1
  have e2 : f (pt 10 129) = false := p 0 2
  have e3 : f (pt 10 257) = false := p 0 3
  have e4 : f (pt 10 513) = false := p 0 4
  have e5 : f (pt 10 34) = false := p 1 0
  have e6 : f (pt 10 66) = true := p 1 1
  have e7 : f (pt 10 130) = false := p 1 2
  have e8 : f (pt 10 258) = false := p 1 3
  have e9 : f (pt 10 514) = false := p 1 4
  have e10 : f (pt 10 36) = true := p 2 0
  have e11 : f (pt 10 68) = true := p 2 1
  have e12 : f (pt 10 132) = false := p 2 2
  have e13 : f (pt 10 260) = false := p 2 3
  have e14 : f (pt 10 516) = false := p 2 4
  have e15 : f (pt 10 40) = true := p 3 0
  have e16 : f (pt 10 72) = false := p 3 1
  have e17 : f (pt 10 136) = true := p 3 2
  have e18 : f (pt 10 264) = false := p 3 3
  have e19 : f (pt 10 520) = false := p 3 4
  have e20 : f (pt 10 48) = true := p 4 0
  have e21 : f (pt 10 80) = true := p 4 1
  have e22 : f (pt 10 144) = true := p 4 2
  have e23 : f (pt 10 272) = true := p 4 3
  have e24 : f (pt 10 528) = false := p 4 4
  have hy : encL f L_ = Y_ := by
    simp only [L_, encL, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24]
    decide +kernel
  have hnc : ∃ a b : Fin 10 → Bool, f a ≠ f b :=
    ⟨pt 10 65, pt 10 33, by rw [e1, e0]; decide⟩
  exact bound f hy hnc C.size ⟨C, hfan, le_refl _, fun _ => rfl⟩

end StateData

def okOp : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | GateOp.not => true
  | _ => false

def shapeB (C : Circuit) : Bool :=
  C.gates.all fun g => okOp g.op && decide (g.inputs.length ≤ 2)

theorem shapeB_sound {C : Circuit} (h : shapeB C = true) : FanInTwo C := by
  intro g hg
  have := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.2⟩
  cases hop : g.op <;> simp_all [okOp]

def circ : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [10, 5]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [13, 17]⟩], 18⟩
theorem fits : FanInTwo circ := shapeB_sound (by decide)
theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circ := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
set_option maxRecDepth 100000 in
theorem right : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895618 (5 * i.val + j.val)) circ := by
  decide +kernel

end PEqualNP.Outside.V_meta_123816__k9_aux

theorem PEqualNP.Outside.V_meta_123816__k9 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895618 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895618 (5 * i.val + j.val)) C →
  9 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_123816__k9_aux.circ, PEqualNP.Outside.V_meta_123816__k9_aux.fits, PEqualNP.Outside.V_meta_123816__k9_aux.back, by decide, PEqualNP.Outside.V_meta_123816__k9_aux.right⟩, ?_⟩
  intro C hfan _ hrep
  exact PEqualNP.Outside.V_meta_123816__k9_aux.StateData.lowerS C hfan hrep
