import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123718__k9_aux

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
def Y_ : ℕ := 11768964
def XS_ : List ℕ := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def PD_ : List (ℕ × ℕ) := [(1,15359686),(2,2060709),(3,2483732),(4,1617356),(5,395296),(6,88790),(7,193453),(8,75536),(9,52558),(10,14433),(11,758),(12,8125),(13,280),(14,1610),(15,483),(16,55),(17,221),(18,40),(19,18),(20,15),(21,1),(22,6),(23,1)]
def PM_ : List (ℕ × ℕ) := [(0,11768964),(1,11768964),(3,11768964),(4,11768964),(5,11768964),(6,11768964),(8,11768964),(9,11768964),(11,11768964),(13,11768964),(14,11768964),(18,11768964),(19,11768964),(22,11768964),(24,11768964)]
def G_ : List (List ℕ) := []

abbrev w0 : ℕ := 32505856
abbrev w1 : ℕ := 4329604
abbrev w2 : ℕ := 1015808
abbrev w3 : ℕ := 8659208
abbrev w4 : ℕ := 17318416
abbrev w5 : ℕ := 1082401
abbrev w6 : ℕ := 31744
abbrev w7 : ℕ := 2164802
abbrev w8 : ℕ := 5214340
abbrev w9 : ℕ := 17333776
abbrev wa : ℕ := 8682760
abbrev wb : ℕ := 2194498
abbrev wc : ℕ := 33047056
abbrev wd : ℕ := 25977624
abbrev we : ℕ := 1024
abbrev wf : ℕ := 17809936
abbrev wg : ℕ := 32506880
abbrev wh : ℕ := 9412872
abbrev wi : ℕ := 5412005
abbrev wj : ℕ := 3247203
abbrev wk : ℕ := 1023
abbrev wl : ℕ := 33521664
abbrev wm : ℕ := 32539681
abbrev wn : ℕ := 4357252
abbrev wo : ℕ := 4330628
abbrev wp : ℕ := 17318896
abbrev wq : ℕ := 17318431
abbrev wr : ℕ := 21648020
abbrev ws : ℕ := 1016832
abbrev wt : ℕ := 1047552
abbrev wu : ℕ := 10824010
abbrev wv : ℕ := 6494406
abbrev ww : ℕ := 12988812
abbrev wx : ℕ := 32641156
abbrev wy : ℕ := 32537600
abbrev wz : ℕ := 8659231
abbrev w10 : ℕ := 8659944
abbrev w11 : ℕ := 2065441
abbrev w12 : ℕ := 19483218
abbrev w13 : ℕ := 9741609
abbrev w14 : ℕ := 32573506
abbrev w15 : ℕ := 18400817
abbrev w16 : ℕ := 17318911
abbrev w17 : ℕ := 1048575
abbrev w18 : ℕ := 5215364
abbrev w19 : ℕ := 8660232
abbrev w1a : ℕ := 2165730
abbrev w1b : ℕ := 2164831
abbrev w1c : ℕ := 17319440
abbrev w1d : ℕ := 32776456
abbrev w1e : ℕ := 65536
abbrev w1f : ℕ := 4395140
abbrev w1g : ℕ := 24895223
abbrev w1h : ℕ := 3115074
abbrev w1i : ℕ := 22008468
abbrev w1j : ℕ := 16236015
abbrev w1k : ℕ := 32538623
abbrev w1l : ℕ := 2048
abbrev w1m : ℕ := 29224827
abbrev w1n : ℕ := 8659967
abbrev w1o : ℕ := 17825296
abbrev w1p : ℕ := 32472030
abbrev w1q : ℕ := 13611404
abbrev w1r : ℕ := 31389629
abbrev w1s : ℕ := 32571392
abbrev w1t : ℕ := 262144
abbrev w1u : ℕ := 1147937
abbrev w1v : ℕ := 17320464
abbrev w1w : ℕ := 8661256
abbrev w1x : ℕ := 5241988
abbrev w1y : ℕ := 1082431
abbrev w1z : ℕ := 1083361
abbrev w20 : ℕ := 33522687
abbrev w21 : ℕ := 17580560
abbrev w22 : ℕ := 6520006
abbrev w23 : ℕ := 1113121
abbrev w24 : ℕ := 32768000
abbrev w25 : ℕ := 2165759
abbrev w26 : ℕ := 21659284
abbrev w27 : ℕ := 25984792
abbrev w28 : ℕ := 33048080
abbrev w29 : ℕ := 33792
abbrev w2a : ℕ := 13008268
abbrev w2b : ℕ := 2165826
abbrev w2c : ℕ := 33062416
abbrev w2d : ℕ := 9436424
abbrev w2e : ℕ := 32605217
abbrev w2f : ℕ := 4363396
abbrev w2g : ℕ := 98304
abbrev w2h : ℕ := 753664
abbrev w2i : ℕ := 21649044
abbrev w2j : ℕ := 17810960
abbrev w2k : ℕ := 32800767
abbrev w2l : ℕ := 32507904
abbrev w2m : ℕ := 32604160
abbrev w2n : ℕ := 32539648
abbrev w2o : ℕ := 4427908
abbrev w2p : ℕ := 9437183
abbrev w2q : ℕ := 12989836
abbrev w2r : ℕ := 9413896
abbrev w2s : ℕ := 28340091
abbrev w2t : ℕ := 135300
abbrev w2u : ℕ := 33522688
abbrev w2v : ℕ := 33538576
abbrev w2w : ℕ := 10845514
abbrev w2x : ℕ := 19496530
abbrev w2y : ℕ := 4952196
abbrev w2z : ℕ := 22009492
abbrev w30 : ℕ := 28602235
abbrev w31 : ℕ := 2079
abbrev w32 : ℕ := 3040
abbrev w33 : ℕ := 32603202
abbrev w34 : ℕ := 32769024
abbrev w35 : ℕ := 13612428
abbrev w36 : ℕ := 263168
abbrev w37 : ℕ := 3246179
abbrev w38 : ℕ := 1047551
abbrev w39 : ℕ := 17320944
abbrev w3a : ℕ := 17320479
abbrev w3b : ℕ := 8661279
abbrev w3c : ℕ := 8661992
abbrev w3d : ℕ := 32523264
abbrev w3e : ℕ := 32777480
abbrev w3f : ℕ := 5120
abbrev w3g : ℕ := 9216
abbrev w3h : ℕ := 17408
abbrev w3i : ℕ := 29696
abbrev w3j : ℕ := 1083391
abbrev w3k : ℕ := 1081377
abbrev w3l : ℕ := 15728640
abbrev w3m : ℕ := 17825791
abbrev w3n : ℕ := 21106820
abbrev w3o : ℕ := 32473054
abbrev w3p : ℕ := 9471009
abbrev w3q : ℕ := 32800008
abbrev w3r : ℕ := 1049600
abbrev w3s : ℕ := 9404416
abbrev w3t : ℕ := 17793024
abbrev w3u : ℕ := 33524735
abbrev w3v : ℕ := 33553407
abbrev w3w : ℕ := 6263973
abbrev w3x : ℕ := 16220655
abbrev w3y : ℕ := 24871671
abbrev w3z : ℕ := 8388608
abbrev w40 : ℕ := 16777216
abbrev w41 : ℕ := 31359933
def t6 : BT := (.nd (.nd (.nd (.nd (.nd .lf [3,w1,w4,32605184] .lf) [3,w1,w16,w2e] (.nd .lf [3,wo,w4,w2m] .lf)) [3,w2f,w4,w1s] (.nd (.nd .lf [3,w1f,w4,w2n] .lf) [3,w1f,w16,wm] .lf)) [3,w2o,w4,wg] (.nd (.nd (.nd .lf [3,4428932,w4,w0] .lf) [3,w2y,w4,wg] (.nd .lf [3,4953220,w4,w0] .lf)) [3,w8,w4,w34] (.nd (.nd .lf [3,w8,w21,wg] .lf) [3,w18,w4,w24] .lf))) [3,w18,w21,w0] (.nd (.nd (.nd (.nd .lf [3,w3,w1i,w28] .lf) [3,w3,w2z,wc] (.nd .lf [3,w1q,wd,wg] .lf)) [3,w35,wd,w0] (.nd (.nd .lf [3,w4,28601211,w0] .lf) [3,w4,w30,wg] .lf)) [3,w1i,wd,wg] (.nd (.nd (.nd .lf [3,w2z,wd,w0] .lf) [4,31,w1,wp,w2e] (.nd .lf [4,31,w1f,wp,wm] .lf)) [4,992,w1,wq,w2e] (.nd (.nd .lf [4,992,w1f,wq,wm] .lf) [4,wk,w1,w4,w2e] .lf))))
def t7 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,we,w1,w4,w2m] .lf) [4,we,w2o,w4,w0] (.nd .lf [4,we,w2y,w4,w0] .lf)) [4,we,w8,w4,w24] (.nd (.nd .lf [4,we,w8,w21,w0] .lf) [4,we,w3,w1i,wc] .lf)) [4,we,w1q,wd,w0] (.nd (.nd (.nd .lf [4,we,w4,w30,w0] .lf) [4,we,w1i,wd,w0] (.nd .lf [4,w29,w1,w4,w1s] .lf)) [4,w29,w1f,w4,w0] (.nd (.nd .lf [4,w1e,w1,w4,w2n] .lf) [4,w1e,w1,w16,wm] .lf))) [4,w1e,w2f,w4,w0] (.nd (.nd (.nd (.nd .lf [4,w2g,w1,w4,wg] .lf) [4,w2g,wo,w4,w0] (.nd .lf [4,99328,w1,w4,w0] .lf)) [4,w1t,w8,w4,wg] (.nd (.nd .lf [4,w1t,w18,w4,w0] .lf) [4,w36,w8,w4,w0] .lf)) [4,w2h,w1,w4,wg] (.nd (.nd (.nd .lf [4,w2h,wo,w4,w0] .lf) [4,754688,w1,w4,w0] .lf) [4,w2,w5,w25,wa,wx] (.nd (.nd .lf [4,w2,w5,wb,w1n,wx] .lf) [4,w2,w5,wb,w2p,wx] .lf))))
def t5 : BT := .nd t6 [4,wk,w1f,w4,wm] t7
def t9 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,w2,wj,w3,w28] .lf) [4,w2,wj,w19,wc] (.nd .lf [4,w2,w1,w4,w34] .lf)) [4,w2,w1,w21,wg] (.nd (.nd .lf [4,w2,wo,w4,w24] .lf) [4,w2,wo,w21,w0] .lf)) [4,w2,w3,wr,w28] (.nd (.nd (.nd .lf [4,w2,w3,w2i,wc] .lf) [4,w2,ww,wr,wg] (.nd .lf [4,w2,ww,wd,wg] .lf)) [4,w2,w2q,w2i,w0] (.nd (.nd .lf [4,w2,w2q,wd,w0] .lf) [4,w2,wr,wd,wg] .lf))) [4,w2,w2i,wd,w0] (.nd (.nd (.nd (.nd .lf [4,ws,wj,w3,wc] .lf) [4,ws,w1,w4,w24] (.nd .lf [4,ws,w1,w21,w0] .lf)) [4,ws,w3,wr,wc] (.nd (.nd .lf [4,ws,ww,wr,w0] .lf) [4,ws,ww,wd,w0] .lf)) [4,ws,wr,wd,w0] (.nd (.nd (.nd .lf [4,w38,w8,w3,w4] .lf) [4,w17,w18,w3,w4] .lf) [4,w5,w1,w16,w1s] (.nd (.nd .lf [4,w5,w1,w9,w2m] .lf) [4,w5,w1f,w16,w0] .lf))))
def t10 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,w5,w2o,w9,w0] .lf) [4,w1u,w1,w16,w0] (.nd .lf [4,w1u,w1,w1o,w0] .lf)) [4,w7,w2f,wf,w0] (.nd (.nd .lf [4,wj,w1,wh,wg] .lf) [4,wj,w1,w2r,w0] .lf)) [4,wj,w1,wf,wg] (.nd (.nd (.nd .lf [4,wj,w1,w2j,w0] .lf) [4,wj,wo,wh,w0] (.nd .lf [4,wj,wo,wf,w0] .lf)) [4,w1,w3,17320959,w0] (.nd (.nd .lf [4,w1,w3,wf,w28] .lf) [4,w1,w3,w2j,wc] .lf))) [4,w1,wz,w39,w0] (.nd (.nd (.nd (.nd .lf [4,w1,w10,w3a,w0] .lf) [4,w1,w1n,w1v,w0] (.nd .lf [4,w1,w1w,w16,w0] .lf)) [4,w1,w3b,wp,w0] (.nd (.nd .lf [4,w1,w3c,wq,w0] .lf) [4,w1,8662015,w4,w0] .lf)) [4,w1,wa,w16,wm] (.nd (.nd (.nd .lf [4,w1,wh,wd,wg] .lf) [4,w1,w2r,wd,w0] .lf) [4,w1,w4,w0,32799743] (.nd (.nd .lf [4,w1,w4,wg,w2k] .lf) [4,w1,wf,wd,wg] .lf))))
def t8 : BT := .nd t9 [4,w5,w1f,w1o,w0] t10
def t4 : BT := .nd t5 [4,w2,w37,w3,wc] t8
def t13 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,wo,w3,wf,wc] .lf) [4,wo,wh,wd,w0] (.nd .lf [4,wo,w4,w0,w2k] .lf)) [4,wo,wf,wd,w0] (.nd (.nd .lf [4,w8,w3,w1j,wg] .lf) [4,w8,w3,w4,wg] .lf)) [4,w8,w3,w4,w3d] (.nd (.nd (.nd .lf [4,w8,w3,w4,w28] .lf) [4,w8,w3,w1c,wc] (.nd .lf [4,w8,w3,wd,wg] .lf)) [4,w8,w19,w4,wg] (.nd (.nd .lf [4,w8,w19,w1c,w0] .lf) [4,w8,w19,wd,w0] .lf))) [4,w8,w4,w1g,wg] (.nd (.nd (.nd (.nd .lf [4,w8,w4,wd,wg] .lf) [4,w8,w4,wg,w1d] (.nd .lf [4,w8,w4,wg,w3e] .lf)) [4,w8,w1c,wd,w0] (.nd (.nd .lf [4,w18,w3,w1j,w0] .lf) [4,w18,w3,w4,w0] .lf)) [4,w18,w3,w4,wc] (.nd (.nd (.nd .lf [4,w18,w3,wd,w0] .lf) [4,w18,w4,w1g,w0] .lf) [4,w18,w4,wd,w0] (.nd (.nd .lf [4,w18,w4,w0,w1d] .lf) [4,5223556,w3,w4,w0] .lf))))
def t14 : BT := (.nd (.nd (.nd (.nd (.nd .lf [4,5239940,w3,w4,w0] .lf) [4,w1x,w3,w4,w2l] (.nd .lf [4,w1x,w3,w1v,w0] .lf)) [4,w1x,w1w,w4,w0] (.nd (.nd .lf [4,w3,w1q,w4,wg] .lf) [4,w3,w35,w4,w0] .lf)) [4,w3,w4,w1i,wg] (.nd (.nd (.nd .lf [4,w3,w4,w2z,w0] .lf) [4,w3,w4,28339067,w0] (.nd .lf [4,w3,w4,w2s,wg] .lf)) [4,w3,w1c,w1i,w0] (.nd (.nd .lf [4,w19,w1q,w4,w0] .lf) [5,31,992,w1,w4,w2e] .lf))) [5,31,992,w1f,w4,wm] (.nd (.nd (.nd (.nd .lf [5,31,w1e,w1,wp,wm] .lf) [5,31,w2,w5,w1a,wa,wx] (.nd .lf [5,31,w2,w5,wb,w10,wx] .lf)) [5,31,w5,w1,wp,w1s] (.nd (.nd .lf [5,31,w5,w1f,wp,w0] .lf) [5,31,w1u,w1,wp,w0] .lf)) [5,31,w1,w3,w39,w0] (.nd (.nd (.nd .lf [5,31,w1,w10,w1v,w0] .lf) [5,31,w1,w1w,wp,w0] .lf) [5,31,w1,w3c,w4,w0] (.nd (.nd .lf [5,31,w1,wa,wp,wm] .lf) [5,31,w8,w3,w4,wg] .lf))))
def t12 : BT := .nd t13 [4,5231748,w3,w4,w0] t14
def t16 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,992,w1e,w1,wq,wm] .lf) [5,992,w2,w5,w1b,wa,wx] (.nd .lf [5,992,w2,w5,wb,wz,wx] .lf)) [5,992,w5,w1,wq,w1s] (.nd (.nd .lf [5,992,w5,w1f,wq,w0] .lf) [5,992,w1u,w1,wq,w0] .lf)) [5,992,w1,w3,w3a,w0] (.nd (.nd (.nd .lf [5,992,w1,wz,w1v,w0] .lf) [5,992,w1,w1w,wq,w0] (.nd .lf [5,992,w1,w3b,w4,w0] .lf)) [5,992,w1,wa,wq,wm] (.nd (.nd .lf [5,992,w8,w3,w4,wg] .lf) [5,992,w18,w3,w4,w0] .lf))) [5,wk,w6,w5,w7,wh,wx] (.nd (.nd (.nd (.nd .lf [5,wk,w1e,w1,w4,wm] .lf) [5,wk,w2,w5,w7,wa,wx] (.nd .lf [5,wk,w2,w5,wb,w3,wx] .lf)) [5,wk,w5,w1,w4,w1s] (.nd (.nd .lf [5,wk,w5,w1,w9,w14] .lf) [5,wk,w5,w1f,w4,w0] .lf)) [5,wk,w1u,w1,w4,w0] (.nd (.nd (.nd .lf [5,wk,w1,w3,w1v,w0] .lf) [5,wk,w1,w1w,w4,w0] .lf) [5,wk,w1,wa,w4,wm] (.nd (.nd .lf [5,wk,wn,w3,w4,w14] .lf) [5,we,w2g,w1,w4,w0] .lf))))
def t17 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,we,w2h,w1,w4,w0] .lf) [5,we,w2,wj,w3,wc] (.nd .lf [5,we,w2,w1,w4,w24] .lf)) [5,we,w2,w1,w21,w0] (.nd (.nd .lf [5,we,w2,w3,wr,wc] .lf) [5,we,w2,ww,wr,w0] .lf)) [5,we,w2,ww,wd,w0] (.nd (.nd (.nd .lf [5,we,w2,wr,wd,w0] .lf) [5,we,w17,w8,w3,w4] (.nd .lf [5,we,wj,w1,wh,w0] .lf)) [5,we,wj,w1,wf,w0] (.nd (.nd .lf [5,we,w1,w3,wf,wc] .lf) [5,we,w1,wh,wd,w0] .lf))) [5,we,w1,w4,w0,w2k] (.nd (.nd (.nd (.nd .lf [5,we,w1,wf,wd,w0] .lf) [5,we,w8,w3,w1j,w0] (.nd .lf [5,we,w8,w3,w4,w0] .lf)) [5,we,w8,w3,w4,wg] (.nd (.nd .lf [5,we,w8,w3,w4,wc] .lf) [5,we,w8,w3,w1c,w0] .lf)) [5,we,w8,w3,wd,w0] (.nd (.nd (.nd .lf [5,we,w8,w19,w4,w0] .lf) [5,we,w8,w4,w1g,w0] .lf) [5,we,w8,w4,wd,w0] (.nd (.nd .lf [5,we,w8,w4,w0,w1d] .lf) [5,we,w18,w3,w4,w0] .lf))))
def t15 : BT := .nd t16 [5,we,w1t,w8,w4,w0] t17
def t11 : BT := .nd t12 [5,31,w18,w3,w4,w0] t15
def t3 : BT := .nd t4 [4,w1,w2j,wd,w0] t11
def t21 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,we,w3,w4,w1i,w0] .lf) [5,we,w3,w4,w2s,w0] (.nd .lf [5,w1l,w1,w3,w16,w0] .lf)) [5,w1l,w1,wz,wp,w0] (.nd (.nd .lf [5,w1l,w1,w10,wq,w0] .lf) [5,w1l,w1,w1n,w4,w0] .lf)) [5,w1l,w1x,w3,w4,w0] (.nd (.nd (.nd .lf [5,w31,w1,w3,wp,w0] .lf) [5,w31,w1,w10,w4,w0] (.nd .lf [5,w32,w1,w3,wq,w0] .lf)) [5,w32,w1,wz,w4,w0] (.nd (.nd .lf [5,3071,w1,w3,w4,w0] .lf) [5,w3f,w8,w3,w4,w0] .lf))) [5,w3g,w8,w3,w4,w0] (.nd (.nd (.nd (.nd .lf [5,w3h,w8,w3,w4,w0] .lf) [5,w3i,w8,w3,w4,w0] (.nd .lf [5,w6,w2t,w5,w7,wh,w0] .lf)) [5,w6,w2,w5,w7,w1n,wx] (.nd (.nd .lf [5,w6,w2,w5,w7,w2p,wx] .lf) [5,w6,w2,w5,w1b,w10,wx] .lf)) [5,w6,w2,w5,w1a,wz,wx] (.nd (.nd (.nd .lf [5,w6,w2,w5,w25,w3,wx] .lf) [5,w6,w2,w1y,w7,w10,wx] (.nd .lf [5,w6,w2,w1y,w1a,w3,wx] .lf)) [5,w6,w2,w1z,w7,wz,wx] (.nd (.nd .lf [5,w6,w2,w1z,w1b,w3,wx] .lf) [5,w6,w2,w3j,w7,w3,wx] .lf))))
def t22 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w6,w2,wj,wu,wc] .lf) [5,w6,w2,w13,wu,wc] (.nd .lf [5,w6,w17,w5,w7,wh,wx] .lf)) [5,w6,w5,w1,w4,w2m] (.nd (.nd .lf [5,w6,w5,w1,w16,w14] .lf) [5,w6,w5,w1f,wf,w0] .lf)) [5,w6,w5,w2o,w4,w0] (.nd (.nd (.nd .lf [5,w6,w5,w2y,w4,w0] .lf) [5,w6,w5,w8,w4,w24] (.nd .lf [5,w6,w5,w8,w21,w0] .lf)) [5,w6,w5,wv,w1q,w0] (.nd (.nd .lf [5,w6,w5,wv,w1i,w0] .lf) [5,w6,w5,w3,w1i,wc] .lf))) [5,w6,w5,w1q,wd,w0] (.nd (.nd (.nd (.nd .lf [5,w6,w5,w4,w30,w0] .lf) [5,w6,w5,w1i,wd,w0] (.nd .lf [5,w6,w1u,w1,wf,w0] .lf)) [5,w6,w11,w1h,w3,wc] (.nd (.nd .lf [5,w6,w11,w1,w3,w16] .lf) [5,w6,w7,w1,w16,wm] .lf)) [5,w6,w7,wi,w1q,w0] (.nd (.nd (.nd .lf [5,w6,w7,wi,w1i,w0] .lf) [5,w6,w7,w3,w1i,wc] .lf) [5,w6,w7,w1q,wd,w0] (.nd (.nd .lf [5,w6,w7,w1i,wd,w0] .lf) [5,w6,w1h,w1,w3,w16] .lf))))
def t20 : BT := .nd t21 [5,w6,w2,wj,w13,wc] t22
def t24 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w6,wj,wi,wf,w0] .lf) [5,w6,wj,wv,wh,w0] (.nd .lf [5,w6,wj,wv,wf,w0] .lf)) [5,w6,w1,w3,w16,wm] (.nd (.nd .lf [5,w6,w1,w3,w16,w14] .lf) [5,w6,w1,wf,wm,w14] .lf)) [5,w6,w8,w3,w4,wg] (.nd (.nd (.nd .lf [5,w6,w8,w3,w4,w2l] .lf) [5,w6,w8,w3,w1v,w0] (.nd .lf [5,w6,w8,w1w,w4,w0] .lf)) [5,w6,w8,w13,w15,w0] (.nd (.nd .lf [5,w6,w8,w13,wd,w0] .lf) [5,w6,w8,wu,w12,w0] .lf))) [5,w6,w8,wu,wd,w0] (.nd (.nd (.nd (.nd .lf [5,w6,w8,w4,wm,w1d] .lf) [5,w6,w8,w4,w14,w1d] (.nd .lf [5,w6,w8,w15,wd,w0] .lf)) [5,w6,w8,w12,wd,w0] (.nd (.nd .lf [5,w6,w18,w3,w4,w0] .lf) [5,w6,wi,wv,wh,w0] .lf)) [5,w6,wi,wv,wf,w0] (.nd (.nd (.nd .lf [5,w29,w1e,w1,w4,w0] .lf) [5,w29,w7,w1,wf,w0] .lf) [5,w29,w8,w3,w4,w0] (.nd (.nd .lf [5,w1e,w5,w1,w16,w0] .lf) [5,w1e,w5,w1,w1o,w0] .lf))))
def t25 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w2t,w2,w5,w7,wa,w0] .lf) [5,w2t,w2,w5,wb,w3,w0] (.nd .lf [5,w1t,w2,w1,w4,wg] .lf)) [5,w1t,w2,wo,w4,w0] (.nd (.nd .lf [5,w1t,ws,w1,w4,w0] .lf) [5,w36,w2,w1,w4,w0] .lf)) [5,w2h,w5,w1,w9,w0] (.nd (.nd (.nd .lf [5,w2,w38,w1,w3,w4] .lf) [5,w2,w17,w5,w7,wa,wx] (.nd .lf [5,w2,w17,w5,wb,w3,wx] .lf)) [5,w2,w17,wo,w3,w4] (.nd (.nd .lf [5,w2,w3k,w7,w3,wc] .lf) [5,w2,w5,w7,w3,w28] .lf))) [5,w2,w5,w7,w19,wc] (.nd (.nd (.nd (.nd .lf [5,w2,w5,w25,w1,wa,w0] .lf) [5,w2,w5,w2b,w3,wc] (.nd .lf [5,w2,w5,wb,w1,w1n,w0] .lf)) [5,w2,w5,wb,w1,w2p,w0] (.nd (.nd .lf [5,w2,w5,wb,w1,w3l] .lf) [5,w2,w5,wb,w1,w3m] .lf)) [5,w2,w5,wb,wu,wc] (.nd (.nd (.nd .lf [5,w2,w5,wb,w3n,w0] .lf) [5,w2,w5,wb,wr,wc] .lf) [5,w2,w5,w1,10583106,w0] (.nd (.nd .lf [5,w2,w5,w1,w9,w1s] .lf) [5,w2,w5,w1,w9,w24] .lf))))
def t23 : BT := .nd t24 [5,w2g,w5,w1,w9,w0] t25
def t19 : BT := .nd t20 [5,w6,wj,wi,wh,w0] t23
def t28 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w2,w5,w1f,w9,w0] .lf) [5,w2,w5,wa,wu,wc] (.nd .lf [5,w2,w5,wa,wr,wc] .lf)) [5,w2,w1u,w1,w9,w0] (.nd (.nd .lf [5,w2,w7,w1,w4,w2n] .lf) [5,w2,w7,w1,w16,wm] .lf)) [5,w2,w7,w2f,w4,w0] (.nd (.nd (.nd .lf [5,w2,w7,wi,w2a,w0] .lf) [5,w2,w7,wi,w26,w0] (.nd .lf [5,w2,w7,w3,w26,wc] .lf)) [5,w2,w7,w3,w3o,wc] (.nd (.nd .lf [5,w2,w7,w2a,wd,w0] .lf) [5,w2,w7,w26,wd,w0] .lf))) [5,w2,wb,w1,w3p,w0] (.nd (.nd (.nd (.nd .lf [5,w2,wb,wi,w13,w0] .lf) [5,w2,wb,wi,ww,w0] (.nd .lf [5,w2,wb,wi,w15,w0] .lf)) [5,w2,wb,wi,wr,w0] (.nd (.nd .lf [5,w2,wb,w13,ww,w0] .lf) [5,w2,wb,w15,wr,w0] .lf)) [5,w2,w37,w3,w4,w0] (.nd (.nd (.nd .lf [5,w2,wj,w1,w3,wg] .lf) [5,w2,wj,w1,w19,w0] .lf) [5,w2,wj,w1,w4,wg] (.nd (.nd .lf [5,w2,wj,w1,w1c,w0] .lf) [5,w2,wj,wo,w3,w0] .lf))))
def t29 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w2,wj,wi,wa,w0] .lf) [5,w2,wj,wi,w9,w0] (.nd .lf [5,w2,wj,wv,wa,w0] .lf)) [5,w2,wj,wv,w9,w0] (.nd (.nd .lf [5,w2,wj,w3,w4,wg] .lf) [5,w2,wj,w3,w1c,w0] .lf)) [5,w2,wj,w19,w4,w0] (.nd (.nd (.nd .lf [5,w2,w1,w3,w1j,wg] .lf) [5,w2,w1,w3,w4,wg] (.nd .lf [5,w2,w1,w3,w4,w3d] .lf)) [5,w2,w1,w3,w4,w2n] (.nd (.nd .lf [5,w2,w1,w3,w4,w28] .lf) [5,w2,w1,w3,w4,w2u] .lf))) [5,w2,w1,w3,wq,wg] (.nd (.nd (.nd (.nd .lf [5,w2,w1,w3,wp,wg] .lf) [5,w2,w1,w3,w16,wm] (.nd .lf [5,w2,w1,w3,w1c,wc] .lf)) [5,w2,w1,w3,wr,wg] (.nd (.nd .lf [5,w2,w1,w3,wd,wg] .lf) [5,w2,w1,wz,w4,wg] .lf)) [5,w2,w1,w10,w4,wg] (.nd (.nd (.nd .lf [5,w2,w1,w19,w4,wg] .lf) [5,w2,w1,w19,w1c,w0] .lf) [5,w2,w1,w19,wd,w0] (.nd (.nd .lf [5,w2,w1,wa,w4,wg] .lf) [5,w2,w1,ww,w4,wg] .lf))))
def t27 : BT := .nd t28 [5,w2,wj,wo,w4,w0] t29
def t31 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w2,w1,w4,wd,wg] .lf) [5,w2,w1,w4,wg,w1d] (.nd .lf [5,w2,w1,w4,wg,w3e] .lf)) [5,w2,w1,w4,wm,w33] (.nd (.nd .lf [5,w2,w1,w4,wm,w3q] .lf) [5,w2,w1,w1c,wd,w0] .lf)) [5,w2,w1,w9,wm,w14] (.nd (.nd (.nd .lf [5,w2,w1,w9,wm,w1d] .lf) [5,w2,wo,w3,w1j,w0] (.nd .lf [5,w2,wo,w3,w4,w0] .lf)) [5,w2,wo,w3,w4,wc] (.nd (.nd .lf [5,w2,wo,w3,w4,wl] .lf) [5,w2,wo,w3,wq,w0] .lf))) [5,w2,wo,w3,wp,w0] (.nd (.nd (.nd (.nd .lf [5,w2,wo,w3,w1c,w0] .lf) [5,w2,wo,w3,w9,w0] (.nd .lf [5,w2,wo,w3,wr,w0] .lf)) [5,w2,wo,w3,w2i,w0] (.nd (.nd .lf [5,w2,wo,w3,wd,w0] .lf) [5,w2,wo,wz,w4,w0] .lf)) [5,w2,wo,w10,w4,w0] (.nd (.nd (.nd .lf [5,w2,wo,w19,w4,w0] .lf) [5,w2,wo,wa,w4,w0] .lf) [5,w2,wo,ww,w4,w0] (.nd (.nd .lf [5,w2,wo,w2q,w4,w0] .lf) [5,w2,wo,w4,w1g,w0] .lf))))
def t32 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w2,wo,w4,w0,w1d] .lf) [5,w2,4338820,w3,w4,w0] (.nd .lf [5,w2,4347012,w3,w4,w0] .lf)) [5,w2,4355204,w3,w4,w0] (.nd (.nd .lf [5,w2,wn,w3,w4,w2l] .lf) [5,w2,wn,w3,w1v,w0] .lf)) [5,w2,wn,w1w,w4,w0] (.nd (.nd (.nd .lf [5,w2,wn,wu,w12,w0] .lf) [5,w2,wn,wu,wd,w0] (.nd .lf [5,w2,wn,w4,w14,w1d] .lf)) [5,w2,wn,w12,wd,w0] (.nd (.nd .lf [5,w2,w2f,w3,w4,w0] .lf) [5,w2,w8,w3,w4,wg] .lf))) [5,w2,w18,w3,w4,w0] (.nd (.nd (.nd (.nd .lf [5,w2,wi,wv,wa,w0] .lf) [5,w2,wi,wv,w9,w0] (.nd .lf [5,w2,wi,w22,w3,w0] .lf)) [5,w2,wi,w22,w4,w0] (.nd (.nd .lf [5,w2,wi,w3,w26,w0] .lf) [5,w2,wi,wa,w15,w0] .lf)) [5,w2,wi,wa,wr,w0] (.nd (.nd (.nd .lf [5,w2,wi,w13,w9,w0] .lf) [5,w2,wi,ww,w9,w0] .lf) [5,w2,wi,w2a,w4,w0] (.nd (.nd .lf [5,w2,w22,w3,w12,w0] .lf) [5,w2,w22,wu,w4,w0] .lf))))
def t30 : BT := .nd t31 [5,w2,wo,w4,wd,w0] t32
def t26 : BT := .nd t27 [5,w2,w1,w4,w1g,wg] t30
def t18 : BT := .nd t19 [5,w2,w5,w1,17595920,w0] t26
def t2 : BT := .nd t3 [5,we,w3,w1q,w4,w0] t18
def t37 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w2,w3,w2q,w4,w0] .lf) [5,w2,w3,w4,wr,wg] (.nd .lf [5,w2,w3,w4,w2i,w0] .lf)) [5,w2,w3,w4,29199227,w0] (.nd (.nd .lf [5,w2,w3,w4,29223803,w0] .lf) [5,w2,w3,w4,w1m,wg] .lf)) [5,w2,w3,w1c,wr,w0] (.nd (.nd (.nd .lf [5,w2,w3,w12,w26,w0] .lf) [5,w2,w19,ww,w4,w0] (.nd .lf [5,w2,wa,w15,wr,w0] .lf)) [5,w2,w13,ww,w9,w0] (.nd (.nd .lf [5,w2,wu,w2a,w4,w0] .lf) [5,ws,w17,w1,w3,w4] .lf))) [5,ws,w5,w7,w3,wc] (.nd (.nd (.nd (.nd .lf [5,ws,wj,w1,w3,w0] .lf) [5,ws,wj,w1,w4,w0] (.nd .lf [5,ws,wj,w3,w4,w0] .lf)) [5,ws,w1,w3,w1j,w0] (.nd (.nd .lf [5,ws,w1,w3,w4,w0] .lf) [5,ws,w1,w3,w4,wg] .lf)) [5,ws,w1,w3,w4,wc] (.nd (.nd (.nd .lf [5,ws,w1,w3,w4,wl] .lf) [5,ws,w1,w3,w4,w2u] (.nd .lf [5,ws,w1,w3,wq,w0] .lf)) [5,ws,w1,w3,wp,w0] (.nd (.nd .lf [5,ws,w1,w3,wr,w0] .lf) [5,ws,w1,w3,wd,w0] .lf))))
def t38 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,ws,w1,w10,w4,w0] .lf) [5,ws,w1,ww,w4,w0] (.nd .lf [5,ws,w1,w4,w1g,w0] .lf)) [5,ws,w1,w4,wd,w0] (.nd (.nd .lf [5,ws,w1,w4,w0,w1d] .lf) [5,ws,wo,w3,w4,w0] .lf)) [5,ws,w8,w3,w4,w0] (.nd (.nd (.nd .lf [5,ws,w18,w3,w4,w0] .lf) [5,ws,w3,ww,w4,w0] (.nd .lf [5,ws,w3,w4,wr,w0] .lf)) [5,ws,w3,w4,w1m,w0] (.nd (.nd .lf [5,1020928,w1,w3,w4,w0] .lf) [5,1025024,w1,w3,w4,w0] .lf))) [5,1033216,w1,w3,w4,w0] (.nd (.nd (.nd (.nd .lf [5,1045504,w1,w3,w4,w0] .lf) [5,wt,w5,w1,w4,w1s] (.nd .lf [5,wt,w5,w1f,w4,w0] .lf)) [5,wt,w23,w7,w3,wc] (.nd (.nd .lf [5,wt,w1u,w1,w4,w0] .lf) [5,wt,w11,w7,w3,wc] .lf)) [5,wt,w1,w3,w4,w2l] (.nd (.nd (.nd .lf [5,wt,w1,w3,w1v,w0] .lf) [5,wt,w1,w1w,w4,w0] .lf) [5,w3r,w8,w3,w4,w0] (.nd (.nd .lf [5,w5,w7,w1,wh,wg] .lf) [5,w5,w7,w1,w2r,w0] .lf))))
def t36 : BT := .nd t37 [5,ws,w1,wz,w4,w0] t38
def t40 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w5,w7,w1,w2j,w0] .lf) [5,w5,w7,w1,w1o,wy] (.nd .lf [5,w5,w7,w1,w1o,w2c] .lf)) [5,w5,w7,w1,w1o,wl] (.nd (.nd .lf [5,w5,w7,w1,w1o,w2v] .lf) [5,w5,w7,wo,wh,w0] .lf)) [5,w5,w7,wo,wf,w0] (.nd (.nd (.nd .lf [5,w5,w7,w3,w2c,w2v] .lf) [5,w5,w7,wa,wh,wc] (.nd .lf [5,w5,w2b,w1,wh,w0] .lf)) [5,w5,w2b,w1,wf,w0] (.nd (.nd .lf [5,w5,wb,w1,w3s,w0] .lf) [5,w5,wb,w1,w3t,w0] .lf))) [5,w5,wb,w1,wf,wc] (.nd (.nd (.nd (.nd .lf [5,w5,wb,w1,wf,wl] .lf) [5,w5,w1,w3,w1o,w2c] (.nd .lf [5,w5,w1,w1n,w9,w0] .lf)) [5,w5,w1,wa,w16,w0] (.nd (.nd .lf [5,w5,w1,wa,wf,wc] .lf) [5,w5,w1,wh,w27,w0] .lf)) [5,w5,w1,w2d,w27,w0] (.nd (.nd (.nd .lf [5,w5,w1,w4,w33,wl] .lf) [5,w5,w1,w9,w0,w2k] .lf) [5,w5,w1,w9,w14,wl] (.nd (.nd .lf [5,w5,w1,wf,w27,w0] .lf) [5,w5,w1,w1o,w27,w0] .lf))))
def t41 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w5,w8,wv,w9,w0] .lf) [5,w5,w8,w22,w3,w0] (.nd .lf [5,w5,w8,w22,w4,w0] .lf)) [5,w5,w8,w3,w4,wg] (.nd (.nd .lf [5,w5,w8,w3,w1c,w0] .lf) [5,w5,w8,w3,w9,wy] .lf)) [5,w5,w8,w3,w9,wc] (.nd (.nd (.nd .lf [5,w5,w8,w19,w4,w0] .lf) [5,w5,w8,wa,w9,w0] (.nd .lf [5,w5,w8,wa,wd,w0] .lf)) [5,w5,w8,w9,wd,w0] (.nd (.nd .lf [5,w5,w18,w3,w4,w0] .lf) [5,2065408,w1,w3,w4,w0] .lf))) [5,w11,w1,w3,w16,w0] (.nd (.nd (.nd (.nd .lf [5,w11,w1,w3,w9,wl] .lf) [5,w11,w1,wz,wp,w0] (.nd .lf [5,w11,w1,w10,wq,w0] .lf)) [5,w11,w1,w1n,w4,w0] (.nd (.nd .lf [5,w11,w1,wa,w4,wl] .lf) [5,w11,w8,w3,w9,w0] .lf)) [5,w11,w8,wa,w4,w0] (.nd (.nd (.nd .lf [5,w7,w1,w9,wm,wl] .lf) [5,w7,w1,wf,wy,wm] .lf) [5,w7,wn,wi,wh,w0] (.nd (.nd .lf [5,w7,wn,wi,wf,w0] .lf) [5,w7,wn,w3,wf,wc] .lf))))
def t39 : BT := .nd t40 [5,w5,w8,wv,wa,w0] t41
def t35 : BT := .nd t36 [5,w5,w7,w1,wf,wg] t39
def t44 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w7,wn,wf,wd,w0] .lf) [5,w7,w8,wi,wa,w0] (.nd .lf [5,w7,w8,wi,w9,w0] .lf)) [5,w7,w8,w3,w4,wg] (.nd (.nd .lf [5,w7,w8,w3,w9,wc] .lf) [5,w7,w8,wa,wd,w0] .lf)) [5,w7,w8,w9,wd,w0] (.nd (.nd (.nd .lf [5,w7,w18,w3,w4,w0] .lf) [5,w25,w8,w3,w4,w0] (.nd .lf [5,wb,w1,w4,wm,wl] .lf)) [5,wb,w8,wi,w3,w0] (.nd (.nd .lf [5,wb,w8,wi,w4,w0] .lf) [5,wb,w8,w3,w12,w0] .lf))) [5,wb,w8,wu,w4,w0] (.nd (.nd (.nd (.nd .lf [5,w1h,wn,w3,w4,wl] .lf) [5,w1,w8,w3,w4,wg] (.nd .lf [5,w1,w18,w3,w4,w0] .lf)) [5,w1,w3,wh,w4,wg] (.nd (.nd .lf [5,w1,w3,w2r,w4,w0] .lf) [5,w1,w3,w4,wf,wg] .lf)) [5,w1,w3,w4,w2j,w0] (.nd (.nd (.nd .lf [5,w1,w3,w4,w0,32537599] .lf) [5,w1,w3,w4,w0,w2u] .lf) [5,w1,w3,w4,wg,w1k] (.nd (.nd .lf [5,w1,w3,w4,wg,wl] .lf) [5,w1,w3,w4,wg,w2u] .lf))))
def t45 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w1,w3,w9,wm,wl] .lf) [5,w1,w19,wh,w4,w0] (.nd .lf [5,w1,wa,w4,wm,wl] .lf)) [5,wo,w8,w3,w4,w0] (.nd (.nd .lf [5,wo,w18,w3,w4,w0] .lf) [5,wo,w3,wh,w4,w0] .lf)) [5,wo,w3,w4,wf,w0] (.nd (.nd (.nd .lf [5,wo,w3,w4,w0,w1k] .lf) [5,wo,w3,w4,w0,wl] (.nd .lf [5,wn,w3,w4,w14,wl] .lf)) [5,w8,w18,w3,w4,w0] (.nd (.nd .lf [5,w8,wi,w3,w9,w0] .lf) [5,w8,wi,wa,w4,w0] .lf))) [5,w8,w3,w19,w4,w0] (.nd (.nd (.nd (.nd .lf [5,w8,w3,w4,w1c,w0] .lf) [5,w8,w3,w4,w0,wg] (.nd .lf [5,w8,w3,w4,w0,w3u] .lf)) [5,w8,w3,w4,w0,w3v] (.nd (.nd .lf [5,w8,w3,w4,wg] .lf) [5,w8,w3,w4,wy,wm] .lf)) [5,w8,w3,w9,w12,w0] (.nd (.nd (.nd .lf [5,w8,wa,wu,w4,w0] .lf) [5,w18,w3,w4,w0] .lf) [5,w1x,w3w,w3,w4,w0] (.nd (.nd .lf [6,31,992,w6,w5,w7,wh,wx] .lf) [6,31,992,w1e,w1,w4,wm] .lf))))
def t43 : BT := .nd t44 [5,w1,w3,w1c,wf,w0] t45
def t47 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,31,992,w2,w5,wb,w3,wx] .lf) [6,31,992,w5,w1,w4,w1s] (.nd .lf [6,31,992,w5,w1,w9,w14] .lf)) [6,31,992,w5,w1f,w4,w0] (.nd (.nd .lf [6,31,992,w1u,w1,w4,w0] .lf) [6,31,992,w1,w3,w1v,w0] .lf)) [6,31,992,w1,w1w,w4,w0] (.nd (.nd (.nd .lf [6,31,992,w1,wa,w4,wm] .lf) [6,31,992,wn,w3,w4,w14] (.nd .lf [6,31,we,w8,w3,w4,w0] .lf)) [6,31,w1l,w1,w3,wp,w0] (.nd (.nd .lf [6,31,w1l,w1,w10,w4,w0] .lf) [6,31,w32,w1,w3,w4,w0] .lf))) [6,31,w6,w2,w5,w7,w10,wx] (.nd (.nd (.nd (.nd .lf [6,31,w6,w2,w5,w1a,w3,wx] .lf) [6,31,w6,w2,w1z,w7,w3,wx] (.nd .lf [6,31,w6,w5,w1,wp,w14] .lf)) [6,31,w6,w11,w1,w3,wp] (.nd (.nd .lf [6,31,w6,w7,w1,wp,wm] .lf) [6,31,w6,w1h,w1,w3,wp] .lf)) [6,31,w6,w1,w3,wp,wm] (.nd (.nd (.nd .lf [6,31,w6,w1,w3,wp,w14] .lf) [6,31,w1e,w5,w1,wp,w0] .lf) [6,31,w2,w5,w1a,w1,wa,w0] (.nd (.nd .lf [6,31,w2,w5,wb,w1,w10,w0] .lf) [6,31,w2,w7,w1,wp,wm] .lf))))
def t48 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,31,w2,w1,w3,wp,wm] .lf) [6,31,w2,wo,w3,w4,w0] (.nd .lf [6,31,ws,w1,w3,w4,w0] .lf)) [6,31,w5,w1,w10,w9,w0] (.nd (.nd .lf [6,31,w5,w1,wa,wp,w0] .lf) [6,31,w11,w1,w3,wp,w0] .lf)) [6,31,w11,w1,w10,w4,w0] (.nd (.nd (.nd .lf [6,31,w1a,w8,w3,w4,w0] .lf) [6,992,we,w8,w3,w4,w0] (.nd .lf [6,992,w1l,w1,w3,wq,w0] .lf)) [6,992,w1l,w1,wz,w4,w0] (.nd (.nd .lf [6,992,w31,w1,w3,w4,w0] .lf) [6,992,w6,w2,w5,w7,wz,wx] .lf))) [6,992,w6,w2,w5,w1b,w3,wx] (.nd (.nd (.nd (.nd .lf [6,992,w6,w2,w1y,w7,w3,wx] .lf) [6,992,w6,w5,w1,wq,w14] (.nd .lf [6,992,w6,w11,w1,w3,wq] .lf)) [6,992,w6,w7,w1,wq,wm] (.nd (.nd .lf [6,992,w6,w1h,w1,w3,wq] .lf) [6,992,w6,w1,w3,wq,wm] .lf)) [6,992,w6,w1,w3,wq,w14] (.nd (.nd (.nd .lf [6,992,w1e,w5,w1,wq,w0] .lf) [6,992,w2,w5,w1b,w1,wa,w0] .lf) [6,992,w2,w5,wb,w1,wz,w0] (.nd (.nd .lf [6,992,w2,w7,w1,wq,wm] .lf) [6,992,w2,w1,w3,w4,wg] .lf))))
def t46 : BT := .nd t47 [6,31,w2,w1,w3,w4,wg] t48
def t42 : BT := .nd t43 [6,31,992,w2,w5,w7,wa,wx] t46
def t34 : BT := .nd t35 [5,w7,wn,wh,wd,w0] t42
def t52 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,992,w2,wo,w3,w4,w0] .lf) [6,992,ws,w1,w3,w4,w0] (.nd .lf [6,992,w5,w1,wz,w9,w0] .lf)) [6,992,w5,w1,wa,wq,w0] (.nd (.nd .lf [6,992,w11,w1,w3,wq,w0] .lf) [6,992,w11,w1,wz,w4,w0] .lf)) [6,992,w1b,w8,w3,w4,w0] (.nd (.nd (.nd .lf [6,wk,w1l,w1,w3,w4,w0] .lf) [6,wk,w6,w2,w5,w7,w3,wx] (.nd .lf [6,wk,w6,w5,w7,w1,wh,w0] .lf)) [6,wk,w6,w5,w7,w1,wf] (.nd (.nd .lf [6,wk,w6,w5,w7,w3,wc] .lf) [6,wk,w6,w5,w1h,w3,w4] .lf))) [6,wk,w6,w5,w1,w4,w14] (.nd (.nd (.nd (.nd .lf [6,wk,w6,w11,w7,w3,w4] .lf) [6,wk,w6,w11,w1,w3,w4] (.nd .lf [6,wk,w6,w7,w1,w4,wm] .lf)) [6,wk,w6,w1h,w1,w3,w4] (.nd (.nd .lf [6,wk,w6,w1,w3,w4,wm] .lf) [6,wk,w6,w1,w3,w4,w14] .lf)) [6,wk,w1e,w5,w1,w4,w0] (.nd (.nd (.nd .lf [6,wk,w2,w5,w7,w1,wa,w0] .lf) [6,wk,w2,w5,w7,w1,w9] (.nd .lf [6,wk,w2,w5,w7,w3,wc] .lf)) [6,wk,w2,w5,wb,w1,w3,w0] (.nd (.nd .lf [6,wk,w2,w5,w1,w3,w9] .lf) [6,wk,w2,w23,w7,w3,w4] .lf))))
def t53 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,wk,w2,w1,w3,w4,wm] .lf) [6,wk,w5,w7,w1,wa,w0] (.nd .lf [6,wk,w5,w7,w1,wh,w0] .lf)) [6,wk,w5,w7,w1,w9,w0] (.nd (.nd .lf [6,wk,w5,w7,w1,wf,w0] .lf) [6,wk,w5,w1,w3,w9,w0] .lf)) [6,wk,w5,w1,wa,w4,w0] (.nd (.nd (.nd .lf [6,wk,w5,w8,w3,w4,w0] .lf) [6,wk,w23,w7,w3,w4,w0] (.nd .lf [6,wk,w11,w7,w3,w4,w0] .lf)) [6,wk,w11,w1,w3,w4,w0] (.nd (.nd .lf [6,wk,w7,wn,w3,w4,w0] .lf) [6,wk,w7,w8,w3,w4,w0] .lf))) [6,we,w6,w8,w3,w4,w0] (.nd (.nd (.nd (.nd .lf [6,we,w1t,w2,w1,w4,w0] .lf) [6,we,w2,w17,w1,w3,w4] (.nd .lf [6,we,w2,w5,w7,w3,wc] .lf)) [6,we,w2,wj,w1,w3,w0] (.nd (.nd .lf [6,we,w2,wj,w1,w4,w0] .lf) [6,we,w2,wj,w3,w4,w0] .lf)) [6,we,w2,w1,w3,w1j,w0] (.nd (.nd (.nd .lf [6,we,w2,w1,w3,w4,w0] .lf) [6,we,w2,w1,w3,w4,wg] .lf) [6,we,w2,w1,w3,w4,wc] (.nd (.nd .lf [6,we,w2,w1,w3,w4,wl] .lf) [6,we,w2,w1,w3,wq,w0] .lf))))
def t51 : BT := .nd t52 [6,wk,w2,w7,w1,w4,wm] t53
def t55 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,we,w2,w1,w3,w1c,w0] .lf) [6,we,w2,w1,w3,w9,w0] (.nd .lf [6,we,w2,w1,w3,wr,w0] .lf)) [6,we,w2,w1,w3,wd,w0] (.nd (.nd .lf [6,we,w2,w1,wz,w4,w0] .lf) [6,we,w2,w1,w10,w4,w0] .lf)) [6,we,w2,w1,w19,w4,w0] (.nd (.nd (.nd .lf [6,we,w2,w1,wa,w4,w0] .lf) [6,we,w2,w1,ww,w4,w0] (.nd .lf [6,we,w2,w1,w4,w1g,w0] .lf)) [6,we,w2,w1,w4,wd,w0] (.nd (.nd .lf [6,we,w2,w1,w4,w0,w1d] .lf) [6,we,w2,wo,w3,w4,w0] .lf))) [6,we,w2,w8,w3,w4,w0] (.nd (.nd (.nd (.nd .lf [6,we,w2,w3,ww,w4,w0] .lf) [6,we,w2,w3,w4,wr,w0] (.nd .lf [6,we,w2,w3,w4,w1m,w0] .lf)) [6,we,ws,w1,w3,w4,w0] (.nd (.nd .lf [6,we,w5,w7,w1,wh,w0] .lf) [6,we,w5,w7,w1,wf,w0] .lf)) [6,we,w5,w8,w3,w4,w0] (.nd (.nd (.nd .lf [6,we,w7,w8,w3,w4,w0] .lf) [6,we,w1,w8,w3,w4,w0] .lf) [6,we,w1,w3,wh,w4,w0] (.nd (.nd .lf [6,we,w1,w3,w4,wf,w0] .lf) [6,we,w1,w3,w4,w0,w1k] .lf))))
def t56 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,we,w8,w3,w4,w0] .lf) [6,w1l,w6,w8,w3,w4,w0] (.nd .lf [6,w1l,w2,wn,w3,w4,w0] .lf)) [6,w1l,wt,w1,w3,w4,w0] (.nd (.nd .lf [6,w3f,w2,w1,w3,w4,w0] .lf) [6,w3g,w2,w1,w3,w4,w0] .lf)) [6,w3h,w2,w1,w3,w4,w0] (.nd (.nd (.nd .lf [6,w3i,w2,w1,w3,w4,w0] .lf) [6,w6,w1e,w5,w1,wf,w0] (.nd .lf [6,w6,w2g,w5,w1,w4,w0] .lf)) [6,w6,w2t,w2,w5,w7,w3,w0] (.nd (.nd .lf [6,w6,w1t,w5,w8,w4,w0] .lf) [6,w6,507375,w2,w5,w7,w3] .lf))) [6,w6,w2h,w5,w1,w4,w0] (.nd (.nd (.nd (.nd .lf [6,w6,w2,w17,w5,w7,w3,wx] .lf) [6,w6,w2,w5,w7,w1,w1n,w0] (.nd .lf [6,w6,w2,w5,w7,w1,w2p,w0] .lf)) [6,w6,w2,w5,w7,w1,w3l] (.nd (.nd .lf [6,w6,w2,w5,w7,w1,w16] .lf) [6,w6,w2,w5,w7,w1,w3m] .lf)) [6,w6,w2,w5,w7,w3,wc] (.nd (.nd (.nd .lf [6,w6,w2,w5,w7,w13,wc] .lf) [6,w6,w2,w5,w7,wu,wc] .lf) [6,w6,w2,w5,w7,w3n,w0] (.nd (.nd .lf [6,w6,w2,w5,w7,wr,wc] .lf) [6,w6,w2,w5,w7,w1g,wc] .lf))))
def t54 : BT := .nd t55 [6,we,w1,w3,w4,w0,wl] t56
def t50 : BT := .nd t51 [6,we,w2,w1,w3,wp,w0] t54
def t59 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w6,w2,w5,w1a,w1,wz,w0] .lf) [6,w6,w2,w5,w25,w1,w3,w0] (.nd .lf [6,w6,w2,w5,w1h,w3,wc] .lf)) [6,w6,w2,w5,wj,w3,wc] (.nd (.nd .lf [6,w6,w2,w5,w1,w3,w16] .lf) [6,w6,w2,w5,w1,10553410,w0] .lf)) [6,w6,w2,w5,w1,w4,w1s] (.nd (.nd (.nd .lf [6,w6,w2,w5,w1,w4,w24] .lf) [6,w6,w2,w5,w1,w21,w0] (.nd .lf [6,w6,w2,w5,w1f,w4,w0] .lf)) [6,w6,w2,w5,wv,wu,w0] (.nd (.nd .lf [6,w6,w2,w5,wv,ww,w0] .lf) [6,w6,w2,w5,wv,w12,w0] .lf))) [6,w6,w2,w5,wv,wr,w0] (.nd (.nd (.nd (.nd .lf [6,w6,w2,w5,w3,wu,wc] .lf) [6,w6,w2,w5,w3,wr,wc] (.nd .lf [6,w6,w2,w5,w3,w1r,wc] .lf)) [6,w6,w2,w5,wu,ww,w0] (.nd (.nd .lf [6,w6,w2,w5,wu,w12,w0] .lf) [6,w6,w2,w5,wu,wd,w0] .lf)) [6,w6,w2,w5,ww,wr,w0] (.nd (.nd (.nd .lf [6,w6,w2,w5,ww,wd,w0] .lf) [6,w6,w2,w5,w12,wr,w0] .lf) [6,w6,w2,w5,w12,wd,w0] (.nd (.nd .lf [6,w6,w2,w5,wr,wd,w0] .lf) [6,w6,w2,w1y,w7,w1,w10,w0] .lf))))
def t60 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w6,w2,w1z,w7,w1,wz,w0] .lf) [6,w6,w2,w1z,w1b,w1,w3,w0] (.nd .lf [6,w6,w2,w3j,w7,w1,w3,w0] .lf)) [6,w6,w2,w23,w7,w3,wc] (.nd (.nd .lf [6,w6,w2,w1u,w1,w4,w0] .lf) [6,w6,w2,w11,w7,w3,wc] .lf)) [6,w6,w2,w7,wj,w3,wc] (.nd (.nd (.nd .lf [6,w6,w2,w7,w1,w3,w16] .lf) [6,w6,w2,w7,w1,w3p,w0] (.nd .lf [6,w6,w2,w7,wi,w13,w0] .lf)) [6,w6,w2,w7,wi,ww,w0] (.nd (.nd .lf [6,w6,w2,w7,wi,w15,w0] .lf) [6,w6,w2,w7,wi,wr,w0] .lf))) [6,w6,w2,w7,w3,w13,wc] (.nd (.nd (.nd (.nd .lf [6,w6,w2,w7,w3,wr,wc] .lf) [6,w6,w2,w7,w3,w1p,wc] (.nd .lf [6,w6,w2,w7,w13,ww,w0] .lf)) [6,w6,w2,w7,w13,w15,w0] (.nd (.nd .lf [6,w6,w2,w7,w13,wd,w0] .lf) [6,w6,w2,w7,ww,wr,w0] .lf)) [6,w6,w2,w7,ww,wd,w0] (.nd (.nd (.nd .lf [6,w6,w2,w7,w15,wr,w0] .lf) [6,w6,w2,w7,w15,wd,w0] .lf) [6,w6,w2,w7,wr,wd,w0] (.nd (.nd .lf [6,w6,w2,wj,w1,w13,w0] .lf) [6,w6,w2,wj,w1,wu,w0] .lf))))
def t58 : BT := .nd t59 [6,w6,w2,w1y,w1a,w1,w3,w0] t60
def t62 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w6,w2,wj,w1,w12,w0] .lf) [6,w6,w2,wj,wi,w3,w0] (.nd .lf [6,w6,w2,wj,wi,w4,w0] .lf)) [6,w6,w2,wj,wv,w3,w0] (.nd (.nd .lf [6,w6,w2,wj,wv,w4,w0] .lf) [6,w6,w2,wj,w3,w15,w0] .lf)) [6,w6,w2,wj,w3,w12,w0] (.nd (.nd (.nd .lf [6,w6,w2,wj,w13,w4,w0] .lf) [6,w6,w2,wj,wu,w4,w0] (.nd .lf [6,w6,w2,w1,w3,w4,wg] .lf)) [6,w6,w2,w1,w3,w4,w2l] (.nd (.nd .lf [6,w6,w2,w1,w3,w1v,w0] .lf) [6,w6,w2,w1,w1w,w4,w0] .lf))) [6,w6,w2,w1,w13,wu,w0] (.nd (.nd (.nd (.nd .lf [6,w6,w2,w1,w13,w15,w0] .lf) [6,w6,w2,w1,w13,wd,w0] (.nd .lf [6,w6,w2,w1,wu,w12,w0] .lf)) [6,w6,w2,w1,wu,wd,w0] (.nd (.nd .lf [6,w6,w2,w1,w4,wm,w14] .lf) [6,w6,w2,w1,w4,wm,w1d] .lf)) [6,w6,w2,w1,w4,w14,w1d] (.nd (.nd (.nd .lf [6,w6,w2,w1,w15,w12,w0] .lf) [6,w6,w2,w1,w15,wd,w0] .lf) [6,w6,w2,w1,w12,wd,w0] (.nd (.nd .lf [6,w6,w2,wo,w3,w4,w0] .lf) [6,w6,w2,wi,wv,w3,w0] .lf))))
def t63 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w6,w2,wi,w3,w15,w0] .lf) [6,w6,w2,wi,w3,wr,w0] (.nd .lf [6,w6,w2,wi,w13,w4,w0] .lf)) [6,w6,w2,wi,ww,w4,w0] (.nd (.nd .lf [6,w6,w2,wv,w3,w12,w0] .lf) [6,w6,w2,wv,w3,wr,w0] .lf)) [6,w6,w2,wv,wu,w4,w0] (.nd (.nd (.nd .lf [6,w6,w2,wv,ww,w4,w0] .lf) [6,w6,w2,w3,w15,w12,w0] (.nd .lf [6,w6,w2,w3,w15,wr,w0] .lf)) [6,w6,w2,w3,w12,wr,w0] (.nd (.nd .lf [6,w6,w2,w13,wu,w4,w0] .lf) [6,w6,w2,w13,ww,w4,w0] .lf))) [6,w6,w2,wu,ww,w4,w0] (.nd (.nd (.nd (.nd .lf [6,w6,ws,w1,w3,w4,w0] .lf) [6,w6,1017856,w1,w3,w4,w0] (.nd .lf [6,w6,wt,w5,w7,w3,wc] .lf)) [6,w6,w17,w5,w7,w1,wh] (.nd (.nd .lf [6,w6,w17,w5,w7,w1,wh,w0] .lf) [6,w6,w17,w5,w7,w1,wf] .lf)) [6,w6,w17,w5,w8,w3,w4] (.nd (.nd (.nd .lf [6,w6,w17,w7,w8,w3,w4] .lf) [6,w6,w5,w7,w1,w1n,w0] .lf) [6,w6,w5,w7,w1,w3s,w0] (.nd (.nd .lf [6,w6,w5,w7,w1,wh,w0] .lf) [6,w6,w5,w7,w1,wh,wy] .lf))))
def t61 : BT := .nd t62 [6,w6,w2,wi,wv,w4,w0] t63
def t57 : BT := .nd t58 [6,w6,w2,wj,w1,w15,w0] t61
def t49 : BT := .nd t50 [6,w6,w2,w5,w1b,w1,w10,w0] t57
def t33 : BT := .nd t34 [6,992,w2,w1,w3,wq,wm] t49
def t1 : BT := .nd t2 [5,w2,w3,ww,w4,wg] t33
def t69 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w6,w5,w7,w1,w1q,w0] .lf) [6,w6,w5,w7,w1,15744495,w0] (.nd .lf [6,w6,w5,w7,w1,w16,w0] .lf)) [6,w6,w5,w7,w1,w3t,w0] (.nd (.nd .lf [6,w6,w5,w7,w1,wf,w0] .lf) [6,w6,w5,w7,w1,wf,wy] .lf)) [6,w6,w5,w7,w1,wf,wc] (.nd (.nd (.nd .lf [6,w6,w5,w7,w1,wf,wl] .lf) [6,w6,w5,w7,w1,wf,w2v] (.nd .lf [6,w6,w5,w7,w1,w1o,w0] .lf)) [6,w6,w5,w7,w1,w1i,w0] (.nd (.nd .lf [6,w6,w5,w7,w1,24141559,w0] .lf) [6,w6,w5,w7,w8,w3,wc] .lf))) [6,w6,w5,w7,wi,wh,w0] (.nd (.nd (.nd (.nd .lf [6,w6,w5,w7,wi,wf,w0] .lf) [6,w6,w5,w7,wv,wh,w0] (.nd .lf [6,w6,w5,w7,wv,wf,w0] .lf)) [6,w6,w5,w7,w3,wh,wc] (.nd (.nd .lf [6,w6,w5,w7,w3,wf,wc] .lf) [6,w6,w5,w7,w3,w1k,wc] .lf)) [6,w6,w5,w7,w3,wc,wl] (.nd (.nd (.nd .lf [6,w6,w5,w7,w3,wc,w2v] .lf) [6,w6,w5,w7,wh,wd,w0] (.nd .lf [6,w6,w5,w7,wh,w1m,w0] .lf)) [6,w6,w5,w7,wh,w0,wx] (.nd (.nd .lf [6,w6,w5,w7,wf,wd,w0] .lf) [6,w6,w5,w7,wf,w1m,w0] .lf))))
def t70 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w6,w5,wb,w1,wf,w0] .lf) [6,w6,w5,w1h,w3,w4,wl] (.nd .lf [6,w6,w5,wj,w1,wh,w0] .lf)) [6,w6,w5,wj,w1,wf,w0] (.nd (.nd .lf [6,w6,w5,w1,wv,wh,w0] .lf) [6,w6,w5,w1,wv,wf,w0] .lf)) [6,w6,w5,w1,w3,w16,w0] (.nd (.nd (.nd .lf [6,w6,w5,w1,w3,wf,wc] .lf) [6,w6,w5,w1,wz,wp,w0] (.nd .lf [6,w6,w5,w1,w10,wq,w0] .lf)) [6,w6,w5,w1,w1n,w4,w0] (.nd (.nd .lf [6,w6,w5,w1,wh,wd,w0] .lf) [6,w6,w5,w1,wh,w1r,w0] .lf))) [6,w6,w5,w1,w4,w0,w2k] (.nd (.nd (.nd (.nd .lf [6,w6,w5,w1,w4,w14,wl] .lf) [6,w6,w5,w1,wf,wd,w0] (.nd .lf [6,w6,w5,w1,wf,w1r,w0] .lf)) [6,w6,w5,w1,wf,w0,w14] (.nd (.nd .lf [6,w6,w5,w8,wv,w3,w0] .lf) [6,w6,w5,w8,wv,w4,w0] .lf)) [6,w6,w5,w8,w3,w1j,w0] (.nd (.nd (.nd .lf [6,w6,w5,w8,w3,w4,w0] .lf) [6,w6,w5,w8,w3,w4,wy] .lf) [6,w6,w5,w8,w3,w4,wc] (.nd (.nd .lf [6,w6,w5,w8,w3,w9,w0] .lf) [6,w6,w5,w8,w3,w15,w0] .lf))))
def t68 : BT := .nd t69 [6,w6,w5,wb,w1,wh,w0] t70
def t72 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w6,w5,w8,wa,w4,w0] .lf) [6,w6,w5,w8,w13,w4,w0] (.nd .lf [6,w6,w5,w8,w4,w1g,w0] .lf)) [6,w6,w5,w8,w4,wd,w0] (.nd (.nd .lf [6,w6,w5,w8,w4,w0,w1d] .lf) [6,w6,w5,w3,w1q,w4,w0] .lf)) [6,w6,w5,w3,w4,w1i,w0] (.nd (.nd (.nd .lf [6,w6,w5,w3,w4,w2s,w0] .lf) [6,w6,w1y,w8,w3,w4,w0] (.nd .lf [6,w6,w1z,w8,w3,w4,w0] .lf)) [6,w6,w11,w7,w3,w4,wl] (.nd (.nd .lf [6,w6,w11,w1h,w3,w4,w0] .lf) [6,w6,w11,w1,w3,w4,wl] .lf))) [6,w6,w11,w8,w3,w4,w0] (.nd (.nd (.nd (.nd .lf [6,w6,w7,wj,w1,wh,w0] .lf) [6,w6,w7,wj,w1,wf,w0] (.nd .lf [6,w6,w7,w1,wi,wh,w0] .lf)) [6,w6,w7,w1,wi,wf,w0] (.nd (.nd .lf [6,w6,w7,w1,w3,w16,w0] .lf) [6,w6,w7,w1,w3,wf,wc] .lf)) [6,w6,w7,w1,wz,wp,w0] (.nd (.nd (.nd .lf [6,w6,w7,w1,w10,wq,w0] .lf) [6,w6,w7,w1,w1n,w4,w0] .lf) [6,w6,w7,w1,wh,wd,w0] (.nd (.nd .lf [6,w6,w7,w1,wh,w1p,w0] .lf) [6,w6,w7,w1,w4,wm,wl] .lf))))
def t73 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w6,w7,w1,wf,w1p,w0] .lf) [6,w6,w7,w1,wf,w0,wm] (.nd .lf [6,w6,w7,w8,wi,w3,w0] .lf)) [6,w6,w7,w8,wi,w4,w0] (.nd (.nd .lf [6,w6,w7,w8,w3,w1j,w0] .lf) [6,w6,w7,w8,w3,w4,w0] .lf)) [6,w6,w7,w8,w3,w4,wy] (.nd (.nd (.nd .lf [6,w6,w7,w8,w3,w4,wc] .lf) [6,w6,w7,w8,w3,w12,w0] (.nd .lf [6,w6,w7,w8,w3,wd,w0] .lf)) [6,w6,w7,w8,wu,w4,w0] (.nd (.nd .lf [6,w6,w7,w8,w4,w1g,w0] .lf) [6,w6,w7,w8,w4,wd,w0] .lf))) [6,w6,w7,w8,w4,w0,w1d] (.nd (.nd (.nd (.nd .lf [6,w6,w7,w1x,w3,w4,w0] .lf) [6,w6,w7,w3,w1q,w4,w0] (.nd .lf [6,w6,w7,w3,w4,w1i,w0] .lf)) [6,w6,w7,w3,w4,w2s,w0] (.nd (.nd .lf [6,w6,w1b,w8,w3,w4,w0] .lf) [6,w6,w1a,w8,w3,w4,w0] .lf)) [6,w6,w1h,w1,w3,w4,wl] (.nd (.nd (.nd .lf [6,w6,w1h,w8,w3,w4,w0] .lf) [6,w6,w1,w3,w4,wm,wl] .lf) [6,w6,w1,w3,w4,w14,wl] (.nd (.nd .lf [6,w6,w8,wi,w3,w4,w0] .lf) [6,w6,w8,w3w,w3,w4,w0] .lf))))
def t71 : BT := .nd t72 [6,w6,w7,w1,wf,wd,w0] t73
def t67 : BT := .nd t68 [6,w6,w5,w8,w3,wd,w0] t71
def t76 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w6,w8,7313606,w3,w4,w0] .lf) [6,w6,w8,w3,w13,w4,w0] (.nd .lf [6,w6,w8,w3,wu,w4,w0] .lf)) [6,w6,w8,w3,w4,w15,w0] (.nd (.nd .lf [6,w6,w8,w3,w4,w12,w0] .lf) [6,w6,w8,w3,w4,w1r,w0] .lf)) [6,w6,w8,w3,w4,w1p,w0] (.nd (.nd (.nd .lf [6,w6,w8,w3,w4,w0,wm] .lf) [6,w6,w8,w3,w4,w0,w14] (.nd .lf [6,w29,w2,w7,w1,w4,w0] .lf)) [6,w29,w2,w1,w3,w4,w0] (.nd (.nd .lf [6,w1e,w2,w5,w1,w9,w0] .lf) [6,w1e,wt,w5,w1,w4,w0] .lf))) [6,97280,w2,w5,w1,w4,w0] (.nd (.nd (.nd (.nd .lf [6,w1t,w2,w5,w1,w9,w0] .lf) [6,293888,w2,w5,w1,w4,w0] (.nd .lf [6,w2,ws,w1,w3,w4,w0] .lf)) [6,w2,wt,w5,w7,w3,wc] (.nd (.nd .lf [6,w2,w17,w5,w7,w1,wa] .lf) [6,w2,w17,w5,w7,w1,wa,w0] .lf)) [6,w2,w17,w5,w7,w1,w9] (.nd (.nd (.nd .lf [6,w2,w17,w5,wb,w1,w3] .lf) [6,w2,w17,w5,wb,w1,w3,w0] .lf) [6,w2,w17,w5,wb,w1,w4] (.nd (.nd .lf [6,w2,w17,w5,w1,w3,w9] .lf) [6,w2,w17,w5,w1,wa,w4] .lf))))
def t77 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w2,w3r,w1,w3,w4,w0] .lf) [6,w2,w3k,w7,w3,w4,w0] (.nd .lf [6,w2,w5,w7,wb,w3,wc] .lf)) [6,w2,w5,w7,w1,8420352,w0] (.nd (.nd .lf [6,w2,w5,w7,w1,w3,wg] .lf) [6,w2,w5,w7,w1,w1n,w0] .lf)) [6,w2,w5,w7,w1,w19,w0] (.nd (.nd (.nd .lf [6,w2,w5,w7,w1,wa,w0] .lf) [6,w2,w5,w7,w1,wa,wl] (.nd .lf [6,w2,w5,w7,w1,w2d,w0] .lf)) [6,w2,w5,w7,w1,w2w,w0] (.nd (.nd .lf [6,w2,w5,w7,w1,w2a,w0] .lf) [6,w2,w5,w7,w1,w3x,w0] .lf))) [6,w2,w5,w7,w1,16808960,w0] (.nd (.nd (.nd (.nd .lf [6,w2,w5,w7,w1,w4,wg] .lf) [6,w2,w5,w7,w1,w16,w0] (.nd .lf [6,w2,w5,w7,w1,w1c,w0] .lf)) [6,w2,w5,w7,w1,w9,w0] (.nd (.nd .lf [6,w2,w5,w7,w1,w9,wy] .lf) [6,w2,w5,w7,w1,w9,wc] .lf)) [6,w2,w5,w7,w1,w9,w2c] (.nd (.nd (.nd .lf [6,w2,w5,w7,w1,w9,wl] .lf) [6,w2,w5,w7,w1,w1o,w0] .lf) [6,w2,w5,w7,w1,w2x,w0] (.nd (.nd .lf [6,w2,w5,w7,w1,w26,w0] .lf) [6,w2,w5,w7,w1,w3y,w0] .lf))))
def t75 : BT := .nd t76 [6,w2,w17,w7,wn,w3,w4] t77
def t79 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w2,w5,w7,wo,w4,w0] .lf) [6,w2,w5,w7,wn,w3,wc] (.nd .lf [6,w2,w5,w7,wi,wa,w0] .lf)) [6,w2,w5,w7,wi,w9,w0] (.nd (.nd .lf [6,w2,w5,w7,wv,wa,w0] .lf) [6,w2,w5,w7,wv,w9,w0] .lf)) [6,w2,w5,w7,w3,wa,wc] (.nd (.nd (.nd .lf [6,w2,w5,w7,w3,w4,wg] .lf) [6,w2,w5,w7,w3,w1c,w0] (.nd .lf [6,w2,w5,w7,w3,w9,wc] .lf)) [6,w2,w5,w7,w3,wy,wc] (.nd (.nd .lf [6,w2,w5,w7,w3,wc,w2c] .lf) [6,w2,w5,w7,w3,wc,w20] .lf))) [6,w2,w5,w7,w19,w4,w0] (.nd (.nd (.nd (.nd .lf [6,w2,w5,w7,wa,wd,w0] .lf) [6,w2,w5,w7,wa,w1m,w0] (.nd .lf [6,w2,w5,w7,wa,w0,wx] .lf)) [6,w2,w5,w7,w9,wd,w0] (.nd (.nd .lf [6,w2,w5,w7,w9,w1m,w0] .lf) [6,w2,w5,w1b,w1,w10,w0] .lf)) [6,w2,w5,w1b,w1,wa,w0] (.nd (.nd (.nd .lf [6,w2,w5,w1b,w1,wp,w0] .lf) [6,w2,w5,w1b,w1,w9,w0] .lf) [6,w2,w5,w1a,w1,wz,w0] (.nd (.nd .lf [6,w2,w5,w1a,w1,wa,w0] .lf) [6,w2,w5,w1a,w1,wq,w0] .lf))))
def t80 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w2,w5,w25,w1,w3,w0] .lf) [6,w2,w5,w25,w1,w4,w0] (.nd .lf [6,w2,w5,w2b,w1,w3,w0] .lf)) [6,w2,w5,w2b,w1,w4,w0] (.nd (.nd .lf [6,w2,w5,w2b,w3,w4,w0] .lf) [6,w2,w5,wb,w1,w3z,w0] .lf)) [6,w2,w5,wb,w1,w3,w0] (.nd (.nd (.nd .lf [6,w2,w5,wb,w1,w3,wl] .lf) [6,w2,w5,wb,w1,wz,w0] (.nd .lf [6,w2,w5,wb,w1,w10,w0] .lf)) [6,w2,w5,wb,w1,wa,w0] (.nd (.nd .lf [6,w2,w5,wb,w1,wh,w0] .lf) [6,w2,w5,wb,w1,w13,w0] .lf))) [6,w2,w5,wb,w1,wu,w0] (.nd (.nd (.nd (.nd .lf [6,w2,w5,wb,w1,w2w,w0] .lf) [6,w2,w5,wb,w1,ww,w0] (.nd .lf [6,w2,w5,wb,w1,w1j,w0] .lf)) [6,w2,w5,wb,w1,w40,w0] (.nd (.nd .lf [6,w2,w5,wb,w1,w4,w0] .lf) [6,w2,w5,wb,w1,w4,wc] .lf)) [6,w2,w5,wb,w1,w4,wl] (.nd (.nd (.nd .lf [6,w2,w5,wb,w1,wq,w0] .lf) [6,w2,w5,wb,w1,wp,w0] .lf) [6,w2,w5,wb,w1,w9,w0] (.nd (.nd .lf [6,w2,w5,wb,w1,wf,w0] .lf) [6,w2,w5,wb,w1,w15,w0] .lf))))
def t78 : BT := .nd t79 [6,w2,w5,w1a,w1,w9,w0] t80
def t74 : BT := .nd t75 [6,w2,w5,w7,wo,w3,w0] t78
def t66 : BT := .nd t67 [6,w6,w8,wv,w3,w4,w0] t74
def t84 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w2,w5,wb,w1,w2x,w0] .lf) [6,w2,w5,wb,w1,wr,w0] (.nd .lf [6,w2,w5,wb,w1,w1g,w0] .lf)) [6,w2,w5,wb,wi,w3,w0] (.nd (.nd .lf [6,w2,w5,wb,wi,w4,w0] .lf) [6,w2,w5,wb,w3,ww,w0] .lf)) [6,w2,w5,wb,w3,w12,w0] (.nd (.nd (.nd .lf [6,w2,w5,wb,w3,w1m,w0] .lf) [6,w2,w5,wb,w3,w0,wx] (.nd .lf [6,w2,w5,wb,wu,w4,w0] .lf)) [6,w2,w5,wb,w4,wr,w0] (.nd (.nd .lf [6,w2,w5,wb,w4,w1m,w0] .lf) [6,w2,w5,wj,w1,wa,w0] .lf))) [6,w2,w5,wj,w1,w9,w0] (.nd (.nd (.nd (.nd .lf [6,w2,w5,w1,wv,wa,w0] .lf) [6,w2,w5,w1,wv,w9,w0] (.nd .lf [6,w2,w5,w1,w22,w3,w0] .lf)) [6,w2,w5,w1,w22,w4,w0] (.nd (.nd .lf [6,w2,w5,w1,w3,w2w,w0] .lf) [6,w2,w5,w1,w3,w3x,w0] .lf)) [6,w2,w5,w1,w3,w4,wg] (.nd (.nd (.nd .lf [6,w2,w5,w1,w3,w16,w0] .lf) [6,w2,w5,w1,w3,w1c,w0] (.nd .lf [6,w2,w5,w1,w3,w9,w0] .lf)) [6,w2,w5,w1,w3,w9,wy] (.nd (.nd .lf [6,w2,w5,w1,w3,w9,wc] .lf) [6,w2,w5,w1,w3,w9,w2c] .lf))))
def t85 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w2,w5,w1,w3,w26,w0] .lf) [6,w2,w5,w1,w3,w27,w0] (.nd .lf [6,w2,w5,w1,w3,w41,w0] .lf)) [6,w2,w5,w1,wz,wp,w0] (.nd (.nd .lf [6,w2,w5,w1,wz,w9,w0] .lf) [6,w2,w5,w1,w10,wq,w0] .lf)) [6,w2,w5,w1,w10,w9,w0] (.nd (.nd (.nd .lf [6,w2,w5,w1,w1n,w4,w0] .lf) [6,w2,w5,w1,w19,w4,w0] (.nd .lf [6,w2,w5,w1,wa,wu,w0] .lf)) [6,w2,w5,w1,wa,w2w,w0] (.nd (.nd .lf [6,w2,w5,w1,wa,w1j,w0] .lf) [6,w2,w5,w1,wa,w4,w0] .lf))) [6,w2,w5,w1,wa,w4,wc] (.nd (.nd (.nd (.nd .lf [6,w2,w5,w1,wa,w4,wl] .lf) [6,w2,w5,w1,wa,wq,w0] (.nd .lf [6,w2,w5,w1,wa,wp,w0] .lf)) [6,w2,w5,w1,wa,w9,w0] (.nd (.nd .lf [6,w2,w5,w1,wa,w15,w0] .lf) [6,w2,w5,w1,wa,wr,w0] .lf)) [6,w2,w5,w1,wa,wd,w0] (.nd (.nd (.nd .lf [6,w2,w5,w1,wa,w27,w0] .lf) [6,w2,w5,w1,wa,w1r,w0] .lf) [6,w2,w5,w1,w13,w9,w0] (.nd (.nd .lf [6,w2,w5,w1,ww,w9,w0] .lf) [6,w2,w5,w1,w2a,w4,w0] .lf))))
def t83 : BT := .nd t84 [6,w2,w5,w1,w3,w9,wl] t85
def t87 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w2,w5,w1,w4,w3y,w0] .lf) [6,w2,w5,w1,w4,w27,w0] (.nd .lf [6,w2,w5,w1,w4,w41,w0] .lf)) [6,w2,w5,w1,w4,w0,w33] (.nd (.nd .lf [6,w2,w5,w1,w4,w0,w3q] .lf) [6,w2,w5,w1,w9,w12,w0] .lf)) [6,w2,w5,w1,w9,w2x,w0] (.nd (.nd (.nd .lf [6,w2,w5,w1,w9,w1g,w0] .lf) [6,w2,w5,w1,w9,wd,w0] (.nd .lf [6,w2,w5,w1,w9,w27,w0] .lf)) [6,w2,w5,w1,w9,w1r,w0] (.nd (.nd .lf [6,w2,w5,w1,w9,w0,w14] .lf) [6,w2,w5,w1,w9,w0,w1d] .lf))) [6,w2,w5,wo,w3,w4,w0] (.nd (.nd (.nd (.nd .lf [6,w2,w5,w8,w3,w9,w0] .lf) [6,w2,w5,w8,wa,w4,w0] (.nd .lf [6,w2,w5,wi,w3,w9,w0] .lf)) [6,w2,w5,wi,wa,w4,w0] (.nd (.nd .lf [6,w2,w5,w3,ww,w9,w0] .lf) [6,w2,w5,w3,w9,w12,w0] .lf)) [6,w2,w5,w3,w9,w1m,w0] (.nd (.nd (.nd .lf [6,w2,w5,wa,wu,w4,w0] .lf) [6,w2,w5,wa,w4,wr,w0] .lf) [6,w2,w5,wa,w4,w1m,w0] (.nd (.nd .lf [6,w2,w23,w7,w3,w4,wy] .lf) [6,w2,w11,w1,w3,w9,w0] .lf))))
def t88 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w2,w7,wj,w1,wa,w0] .lf) [6,w2,w7,wj,w1,w9,w0] (.nd .lf [6,w2,w7,w1,wi,wa,w0] .lf)) [6,w2,w7,w1,wi,w9,w0] (.nd (.nd .lf [6,w2,w7,w1,w3,w4,wg] .lf) [6,w2,w7,w1,w3,w16,w0] .lf)) [6,w2,w7,w1,w3,w9,wc] (.nd (.nd (.nd .lf [6,w2,w7,w1,wz,wp,w0] .lf) [6,w2,w7,w1,w10,wq,w0] (.nd .lf [6,w2,w7,w1,w1n,w4,w0] .lf)) [6,w2,w7,w1,wa,wd,w0] (.nd (.nd .lf [6,w2,w7,w1,wa,w1p,w0] .lf) [6,w2,w7,w1,w4,wy,wm] .lf))) [6,w2,w7,w1,w9,wd,w0] (.nd (.nd (.nd (.nd .lf [6,w2,w7,w1,w9,w1p,w0] .lf) [6,w2,w7,w1,w9,w0,wm] (.nd .lf [6,w2,w7,wo,w3,w4,w0] .lf)) [6,w2,w7,wn,wi,w3,w0] (.nd (.nd .lf [6,w2,w7,wn,wi,w4,w0] .lf) [6,w2,w7,wn,w3,w1j,w0] .lf)) [6,w2,w7,wn,w3,w4,w0] (.nd (.nd (.nd .lf [6,w2,w7,wn,w3,w4,wc] .lf) [6,w2,w7,wn,w3,w4,wl] .lf) [6,w2,w7,wn,w3,w12,w0] (.nd (.nd .lf [6,w2,w7,wn,w3,wd,w0] .lf) [6,w2,w7,wn,wu,w4,w0] .lf))))
def t86 : BT := .nd t87 [6,w2,w11,w1,wa,w4,w0] t88
def t82 : BT := .nd t83 [6,w2,w5,w1,w4,w2x,w0] t86
def t91 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w2,w7,wn,w4,wd,w0] .lf) [6,w2,w7,wn,w4,w0,w1d] (.nd .lf [6,w2,w7,w1x,w3,w4,w0] .lf)) [6,w2,w7,w22,w3,w4,w0] (.nd (.nd .lf [6,w2,w7,w3,w2a,w4,w0] .lf) [6,w2,w7,w3,w4,w26,w0] .lf)) [6,w2,w7,w3,w4,29197179,w0] (.nd (.nd (.nd .lf [6,w2,w7,w3,w4,w3o,w0] .lf) [6,w2,w1b,w1,w3,wp,w0] (.nd .lf [6,w2,w1b,w1,w10,w4,w0] .lf)) [6,w2,w1a,w1,w3,wq,w0] (.nd (.nd .lf [6,w2,w1a,w1,wz,w4,w0] .lf) [6,w2,w25,w1,w3,w4,w0] .lf))) [6,w2,wb,w1,wi,w3,w0] (.nd (.nd (.nd (.nd .lf [6,w2,wb,w1,wi,w4,w0] .lf) [6,w2,wb,w1,w3,w13,w0] (.nd .lf [6,w2,wb,w1,w3,w12,w0] .lf)) [6,w2,wb,w1,w3,w1p,w0] (.nd (.nd .lf [6,w2,wb,w1,wu,w4,w0] .lf) [6,w2,wb,w1,w4,w15,w0] .lf)) [6,w2,wb,w1,w4,w1p,w0] (.nd (.nd (.nd .lf [6,w2,wb,w1,w4,w0,wm] .lf) [6,w2,w1h,wn,w3,w4,w0] .lf) [6,w2,w1,wo,w3,w4,w0] (.nd (.nd .lf [6,w2,w1,wi,w3,w9,w0] .lf) [6,w2,w1,wi,wa,w4,w0] .lf))))
def t92 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w2,w1,w3,w13,w9,w0] .lf) [6,w2,w1,w3,w4,w1c,w0] (.nd .lf [6,w2,w1,w3,w4,w0,wg] .lf)) [6,w2,w1,w3,w4,w0,w3u] (.nd (.nd .lf [6,w2,w1,w3,w4,w0,w3v] .lf) [6,w2,w1,w3,w4,wg] .lf)) [6,w2,w1,w3,w4,wy,wm] (.nd (.nd (.nd .lf [6,w2,w1,w3,w9,w12,w0] .lf) [6,w2,w1,w3,w9,w1p,w0] (.nd .lf [6,w2,w1,w3,w9,w0,wm] .lf)) [6,w2,w1,wa,wu,w4,w0] (.nd (.nd .lf [6,w2,w1,wa,w4,w15,w0] .lf) [6,w2,w1,wa,w4,w1p,w0] .lf))) [6,w2,w1,wa,w4,w0,wm] (.nd (.nd (.nd (.nd .lf [6,w2,wo,w3,w4,w0] .lf) [6,w2,wn,wi,w3,w4,w0] (.nd .lf [6,w2,wn,w3,wu,w4,w0] .lf)) [6,w2,wn,w3,w4,w12,w0] (.nd (.nd .lf [6,w2,wn,w3,w4,w1r,w0] .lf) [6,w2,wn,w3,w4,w0,w14] .lf)) [6,ws,w5,w7,w1,w3,w0] (.nd (.nd (.nd .lf [6,ws,w5,w7,w1,w4,w0] .lf) [6,ws,w5,w7,w3,w4,w0] .lf) [6,ws,w5,w1,w3,w4,w0] (.nd (.nd .lf [6,ws,w7,w1,w3,w4,w0] .lf) [6,ws,w1,w3,w4,w0] .lf))))
def t90 : BT := .nd t91 [6,w2,w1,w3,w19,w4,w0] t92
def t94 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,wt,w5,w7,w1,w3,wl] .lf) [6,wt,w5,w7,w1,wa,w0] (.nd .lf [6,wt,w5,w7,w1,wh,w0] .lf)) [6,wt,w5,w7,w1,w4,wy] (.nd (.nd .lf [6,wt,w5,w7,w1,w4,wl] .lf) [6,wt,w5,w7,w1,w9,w0] .lf)) [6,wt,w5,w7,w1,wf,w0] (.nd (.nd (.nd .lf [6,wt,w5,w7,w3,w4,wy] .lf) [6,wt,w5,w7,w3,w4,wl] (.nd .lf [6,wt,w5,w1,w3,w4,wy] .lf)) [6,wt,w5,w1,w3,w4,wl] (.nd (.nd .lf [6,wt,w5,w1,w3,w9,w0] .lf) [6,wt,w5,w1,wa,w4,w0] .lf))) [6,wt,w5,w8,w3,w4,w0] (.nd (.nd (.nd (.nd .lf [6,wt,w23,w7,w3,w4,w0] .lf) [6,wt,w11,w7,w3,w4,w0] (.nd .lf [6,wt,w11,w1,w3,w4,w0] .lf)) [6,wt,w7,w1,w3,w4,wy] (.nd (.nd .lf [6,wt,w7,w1,w3,w4,wl] .lf) [6,wt,w7,wn,w3,w4,w0] .lf)) [6,wt,w7,w8,w3,w4,w0] (.nd (.nd (.nd .lf [6,w5,w7,wb,w1,wh,w0] .lf) [6,w5,w7,wb,w1,wf,w0] .lf) [6,w5,w7,w1,wn,wh,w0] (.nd (.nd .lf [6,w5,w7,w1,wn,wf,w0] .lf) [6,w5,w7,w1,w8,wa,w0] .lf))))
def t95 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w5,w7,w1,w3,wy,wl] .lf) [6,w5,w7,w1,wa,wh,w0] (.nd .lf [6,w5,w7,w1,wa,w2d,w0] .lf)) [6,w5,w7,w1,wa,wf,w0] (.nd (.nd .lf [6,w5,w7,w1,wa,w0,w1k] .lf) [6,w5,w7,w1,wa,w0,wl] .lf)) [6,w5,w7,w1,wh,w2d,w0] (.nd (.nd (.nd .lf [6,w5,w7,w1,wh,w9,w0] .lf) [6,w5,w7,w1,wh,w0,wy] (.nd .lf [6,w5,w7,w1,wh,w0,w20] .lf)) [6,w5,w7,w1,w4,wy,wl] (.nd (.nd .lf [6,w5,w7,w1,w9,wf,w0] .lf) [6,w5,w7,w1,w9,w1o,w0] .lf))) [6,w5,w7,w1,w9,w0,w1k] (.nd (.nd (.nd (.nd .lf [6,w5,w7,w1,w9,w0,wl] .lf) [6,w5,w7,w1,wf,w1o,w0] (.nd .lf [6,w5,w7,w1,wf,w0,wy] .lf)) [6,w5,w7,w1,wf,w0,w20] (.nd (.nd .lf [6,w5,w7,wn,w8,w3,w0] .lf) [6,w5,w7,wn,w8,w4,w0] .lf)) [6,w5,w7,w3,w4,wy,wl] (.nd (.nd (.nd .lf [6,w5,w7,w3,w9,wf,w0] .lf) [6,w5,w7,wa,wh,w4,w0] .lf) [6,w5,wb,w1,w8,w3,w0] (.nd (.nd .lf [6,w5,wb,w1,w8,w4,w0] .lf) [6,w5,wb,w1,w3,wh,w0] .lf))))
def t93 : BT := .nd t94 [6,w5,w7,w1,w8,w9,w0] t95
def t89 : BT := .nd t90 [6,wt,w5,w7,w1,w3,wy] t93
def t81 : BT := .nd t82 [6,w2,w7,wn,w4,w1g,w0] t89
def t65 : BT := .nd t66 [6,w2,w5,wb,w1,w12,w0] t81
def t100 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w5,wb,w1,w3,w0,wl] .lf) [6,w5,wb,w1,w4,wf,w0] (.nd .lf [6,w5,wb,w1,w4,w0,w1k] .lf)) [6,w5,wb,w1,w4,w0,wl] (.nd (.nd .lf [6,w5,wb,w8,w3,w4,w0] .lf) [6,w5,w1,w8,w3,w9,w0] .lf)) [6,w5,w1,w8,wa,w4,w0] (.nd (.nd (.nd .lf [6,w5,w1,w3,wh,w9,w0] .lf) [6,w5,w1,w3,w4,wy,wl] (.nd .lf [6,w5,w1,w3,w9,wf,w0] .lf)) [6,w5,w1,w3,w9,w1o,w0] (.nd (.nd .lf [6,w5,w1,w3,w9,w0,w1k] .lf) [6,w5,w1,w3,w9,w0,wl] .lf))) [6,w5,w1,wa,wh,w4,w0] (.nd (.nd (.nd (.nd .lf [6,w5,w1,wa,w2d,w4,w0] .lf) [6,w5,w1,wa,w4,wf,w0] (.nd .lf [6,w5,w1,wa,w4,w0,w1k] .lf)) [6,w5,w1,wa,w4,w0,wl] (.nd (.nd .lf [6,w5,wn,w8,w3,w4,w0] .lf) [6,w5,w8,w1x,w3,w4,w0] .lf)) [6,w5,w8,w3,wa,w4,w0] (.nd (.nd (.nd .lf [6,w5,w8,w3,w4,w9,w0] .lf) [6,w5,w8,w3,w4,w0,wy] (.nd .lf [6,w5,w8,w3,w4,w0,w20] .lf)) [6,w7,wb,w8,w3,w4,w0] (.nd (.nd .lf [6,w7,w1,w3,w4,wy,wl] .lf) [6,w7,w1,w3,w9,wf,w0] .lf))))
def t101 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w7,wn,w8,w3,w4,w0] .lf) [6,w7,wn,w1x,w3,w4,w0] (.nd .lf [6,w7,wn,w3,wh,w4,w0] .lf)) [6,w7,wn,w3,w4,wf,w0] (.nd (.nd .lf [6,w7,wn,w3,w4,w0,w1k] .lf) [6,w7,wn,w3,w4,w0,wl] .lf)) [6,w7,w8,w1x,w3,w4,w0] (.nd (.nd (.nd .lf [6,w7,w8,w3,wa,w4,w0] .lf) [6,w7,w8,w3,w4,w9,w0] (.nd .lf [6,w7,w8,w3,w4,w0,wy] .lf)) [6,w7,w8,w3,w4,w0,w20] (.nd (.nd .lf [7,31,992,w1l,w1,w3,w4,w0] .lf) [7,31,992,w6,w2,w5,w7,w3,wx] .lf))) [7,31,992,w6,w5,w7,w1,wh,w0] (.nd (.nd (.nd (.nd .lf [7,31,992,w6,w5,w7,w1,wf] .lf) [7,31,992,w6,w5,w7,w3,wc] (.nd .lf [7,31,992,w6,w5,w1h,w3,w4] .lf)) [7,31,992,w6,w5,w1,w4,w14] (.nd (.nd .lf [7,31,992,w6,w11,w7,w3,w4] .lf) [7,31,992,w6,w11,w1,w3,w4] .lf)) [7,31,992,w6,w7,w1,w4,wm] (.nd (.nd (.nd .lf [7,31,992,w6,w1h,w1,w3,w4] .lf) [7,31,992,w6,w1,w3,w4,wm] .lf) [7,31,992,w6,w1,w3,w4,w14] (.nd (.nd .lf [7,31,992,w1e,w5,w1,w4,w0] .lf) [7,31,992,w2,w5,w7,w1,wa,w0] .lf))))
def t99 : BT := .nd t100 [6,w7,w1,wa,wh,w4,w0] t101
def t103 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,31,992,w2,w5,w7,w3,wc] .lf) [7,31,992,w2,w5,wb,w1,w3,w0] (.nd .lf [7,31,992,w2,w5,w1,w3,w9] .lf)) [7,31,992,w2,w23,w7,w3,w4] (.nd (.nd .lf [7,31,992,w2,w7,w1,w4,wm] .lf) [7,31,992,w2,w1,w3,w4,wm] .lf)) [7,31,992,w5,w7,w1,wa,w0] (.nd (.nd (.nd .lf [7,31,992,w5,w7,w1,wh,w0] .lf) [7,31,992,w5,w7,w1,w9,w0] (.nd .lf [7,31,992,w5,w7,w1,wf,w0] .lf)) [7,31,992,w5,w1,w3,w9,w0] (.nd (.nd .lf [7,31,992,w5,w1,wa,w4,w0] .lf) [7,31,992,w5,w8,w3,w4,w0] .lf))) [7,31,992,w23,w7,w3,w4,w0] (.nd (.nd (.nd (.nd .lf [7,31,992,w11,w7,w3,w4,w0] .lf) [7,31,992,w11,w1,w3,w4,w0] (.nd .lf [7,31,992,w7,wn,w3,w4,w0] .lf)) [7,31,992,w7,w8,w3,w4,w0] (.nd (.nd .lf [7,31,we,w2,w1,w3,w4,w0] .lf) [7,31,w6,w2,w5,w7,w1,w10,w0] .lf)) [7,31,w6,w2,w5,w7,w1,wp] (.nd (.nd (.nd .lf [7,31,w6,w2,w5,w7,w3,wc] .lf) [7,31,w6,w2,w5,w1a,w1,w3,w0] .lf) [7,31,w6,w2,w5,w1,w3,wp] (.nd (.nd .lf [7,31,w6,w2,w1z,w7,w1,w3,w0] .lf) [7,31,w6,w2,w7,w1,w3,wp] .lf))))
def t104 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,31,w6,w5,w7,w1,wh,w0] .lf) [7,31,w6,w5,w7,w1,wp,w0] (.nd .lf [7,31,w6,w5,w7,w1,wf,w0] .lf)) [7,31,w6,w5,w1,w3,wp,w0] (.nd (.nd .lf [7,31,w6,w5,w1,w10,w4,w0] .lf) [7,31,w6,w5,w8,w3,w4,w0] .lf)) [7,31,w6,w7,w1,w3,wp,w0] (.nd (.nd (.nd .lf [7,31,w6,w7,w1,w10,w4,w0] .lf) [7,31,w6,w7,w8,w3,w4,w0] (.nd .lf [7,31,w2,w5,w7,w1,w10,w0] .lf)) [7,31,w2,w5,w7,w1,wa,w0] (.nd (.nd .lf [7,31,w2,w5,w7,w1,wp,w0] .lf) [7,31,w2,w5,w7,w1,w9,w0] .lf))) [7,31,w2,w5,w1a,w1,w3,w0] (.nd (.nd (.nd (.nd .lf [7,31,w2,w5,w1a,w1,w4,w0] .lf) [7,31,w2,w5,wb,w1,w3,w0] (.nd .lf [7,31,w2,w5,wb,w1,w4,w0] .lf)) [7,31,w2,w5,w1,w3,wp,w0] (.nd (.nd .lf [7,31,w2,w5,w1,w3,w9,w0] .lf) [7,31,w2,w5,w1,w10,w4,w0] .lf)) [7,31,w2,w5,w1,wa,w4,w0] (.nd (.nd (.nd .lf [7,31,w2,w7,w1,w3,wp,w0] .lf) [7,31,w2,w7,w1,w10,w4,w0] .lf) [7,31,w2,w7,wn,w3,w4,w0] (.nd (.nd .lf [7,31,w2,w1a,w1,w3,w4,w0] .lf) [7,992,we,w2,w1,w3,w4,w0] .lf))))
def t102 : BT := .nd t103 [7,31,w6,w5,w7,w1,w10,w0] t104
def t98 : BT := .nd t99 [7,31,992,w2,w5,w7,w1,w9] t102
def t107 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,992,w6,w2,w5,w7,w1,wq] .lf) [7,992,w6,w2,w5,w7,w3,wc] (.nd .lf [7,992,w6,w2,w5,w1b,w1,w3,w0] .lf)) [7,992,w6,w2,w5,w1,w3,wq] (.nd (.nd .lf [7,992,w6,w2,w1y,w7,w1,w3,w0] .lf) [7,992,w6,w2,w7,w1,w3,wq] .lf)) [7,992,w6,w5,w7,w1,wz,w0] (.nd (.nd (.nd .lf [7,992,w6,w5,w7,w1,wh,w0] .lf) [7,992,w6,w5,w7,w1,wq,w0] (.nd .lf [7,992,w6,w5,w7,w1,wf,w0] .lf)) [7,992,w6,w5,w1,w3,wq,w0] (.nd (.nd .lf [7,992,w6,w5,w1,wz,w4,w0] .lf) [7,992,w6,w5,w8,w3,w4,w0] .lf))) [7,992,w6,w7,w1,w3,wq,w0] (.nd (.nd (.nd (.nd .lf [7,992,w6,w7,w1,wz,w4,w0] .lf) [7,992,w6,w7,w8,w3,w4,w0] (.nd .lf [7,992,w2,w5,w7,w1,wz,w0] .lf)) [7,992,w2,w5,w7,w1,wa,w0] (.nd (.nd .lf [7,992,w2,w5,w7,w1,wq,w0] .lf) [7,992,w2,w5,w7,w1,w9,w0] .lf)) [7,992,w2,w5,w1b,w1,w3,w0] (.nd (.nd (.nd .lf [7,992,w2,w5,w1b,w1,w4,w0] .lf) [7,992,w2,w5,wb,w1,w3,w0] .lf) [7,992,w2,w5,wb,w1,w4,w0] (.nd (.nd .lf [7,992,w2,w5,w1,w3,wq,w0] .lf) [7,992,w2,w5,w1,w3,w9,w0] .lf))))
def t108 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,992,w2,w5,w1,wa,w4,w0] .lf) [7,992,w2,w7,w1,w3,wq,w0] (.nd .lf [7,992,w2,w7,w1,wz,w4,w0] .lf)) [7,992,w2,w7,wn,w3,w4,w0] (.nd (.nd .lf [7,992,w2,w1b,w1,w3,w4,w0] .lf) [7,wk,w6,w2,w5,w7,w1,w3] .lf)) [7,wk,w6,w2,w5,w7,w1,w3,w0] (.nd (.nd (.nd .lf [7,wk,w6,w2,w5,w7,w1,w4] .lf) [7,wk,w6,w2,w5,w7,w3,w4] (.nd .lf [7,wk,w6,w2,w5,w1,w3,w4] .lf)) [7,wk,w6,w2,w7,w1,w3,w4] (.nd (.nd .lf [7,wk,w6,w5,w7,w1,w3,w0] .lf) [7,wk,w6,w5,w7,w1,w4,w0] .lf))) [7,wk,w6,w5,w7,w3,w4,w0] (.nd (.nd (.nd (.nd .lf [7,wk,w6,w5,w1,w3,w4,w0] .lf) [7,wk,w6,w7,w1,w3,w4,w0] (.nd .lf [7,wk,w2,w5,w7,w1,w3,w0] .lf)) [7,wk,w2,w5,w7,w1,w4,w0] (.nd (.nd .lf [7,wk,w2,w5,w7,w3,w4,w0] .lf) [7,wk,w2,w5,w1,w3,w4,w0] .lf)) [7,wk,w2,w7,w1,w3,w4,w0] (.nd (.nd (.nd .lf [7,we,w6,w2,w1,w3,w4,w0] .lf) [7,we,w2,w5,w7,w1,w3,w0] .lf) [7,we,w2,w5,w7,w1,w4,w0] (.nd (.nd .lf [7,we,w2,w5,w7,w3,w4,w0] .lf) [7,we,w2,w5,w1,w3,w4,w0] .lf))))
def t106 : BT := .nd t107 [7,992,w2,w5,w1,wz,w4,w0] t108
def t110 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,we,w2,w1,w3,w4,w0] .lf) [7,w1l,w6,w2,w1,w3,w4,w0] (.nd .lf [7,w6,w1e,w2,w5,w1,w4,w0] .lf)) [7,w6,w1t,w2,w5,w1,w4,w0] (.nd (.nd .lf [7,w6,w2,w17,w5,w7,w1,w3] .lf) [7,w6,w2,w17,w5,w7,w1,w3,w0] .lf)) [7,w6,w2,w17,w5,w7,w1,w4] (.nd (.nd (.nd .lf [7,w6,w2,w17,w5,w7,w3,w4] .lf) [7,w6,w2,w17,w5,w1,w3,w4] (.nd .lf [7,w6,w2,w17,w7,w1,w3,w4] .lf)) [7,w6,w2,w5,w7,w1,w3z,w0] (.nd (.nd .lf [7,w6,w2,w5,w7,w1,w3,w0] .lf) [7,w6,w2,w5,w7,w1,w3,wy] .lf))) [7,w6,w2,w5,w7,w1,w3,wc] (.nd (.nd (.nd (.nd .lf [7,w6,w2,w5,w7,w1,w3,wl] .lf) [7,w6,w2,w5,w7,w1,wz,w0] (.nd .lf [7,w6,w2,w5,w7,w1,w10,w0] .lf)) [7,w6,w2,w5,w7,w1,wa,w0] (.nd (.nd .lf [7,w6,w2,w5,w7,w1,wh,w0] .lf) [7,w6,w2,w5,w7,w1,w13,w0] .lf)) [7,w6,w2,w5,w7,w1,wu,w0] (.nd (.nd (.nd .lf [7,w6,w2,w5,w7,w1,ww,w0] .lf) [7,w6,w2,w5,w7,w1,w1j,w0] .lf) [7,w6,w2,w5,w7,w1,w40,w0] (.nd (.nd .lf [7,w6,w2,w5,w7,w1,w4,w0] .lf) [7,w6,w2,w5,w7,w1,w4,wy] .lf))))
def t111 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w6,w2,w5,w7,w1,w4,wl] .lf) [7,w6,w2,w5,w7,w1,wq,w0] (.nd .lf [7,w6,w2,w5,w7,w1,wp,w0] .lf)) [7,w6,w2,w5,w7,w1,w9,w0] (.nd (.nd .lf [7,w6,w2,w5,w7,w1,wf,w0] .lf) [7,w6,w2,w5,w7,w1,w15,w0] .lf)) [7,w6,w2,w5,w7,w1,w12,w0] (.nd (.nd (.nd .lf [7,w6,w2,w5,w7,w1,wr,w0] .lf) [7,w6,w2,w5,w7,w1,w1g,w0] (.nd .lf [7,w6,w2,w5,w7,wi,w3,w0] .lf)) [7,w6,w2,w5,w7,wi,w4,w0] (.nd (.nd .lf [7,w6,w2,w5,w7,wv,w3,w0] .lf) [7,w6,w2,w5,w7,wv,w4,w0] .lf))) [7,w6,w2,w5,w7,w3,ww,w0] (.nd (.nd (.nd (.nd .lf [7,w6,w2,w5,w7,w3,w1j,w0] .lf) [7,w6,w2,w5,w7,w3,w4,w0] (.nd .lf [7,w6,w2,w5,w7,w3,w4,wy] .lf)) [7,w6,w2,w5,w7,w3,w4,wc] (.nd (.nd .lf [7,w6,w2,w5,w7,w3,w4,wl] .lf) [7,w6,w2,w5,w7,w3,w15,w0] .lf)) [7,w6,w2,w5,w7,w3,w12,w0] (.nd (.nd (.nd .lf [7,w6,w2,w5,w7,w3,wd,w0] .lf) [7,w6,w2,w5,w7,w3,w1m,w0] .lf) [7,w6,w2,w5,w7,w3,w0,wx] (.nd (.nd .lf [7,w6,w2,w5,w7,w3,w0,wc] .lf) [7,w6,w2,w5,w7,w3,wc] .lf))))
def t109 : BT := .nd t110 [7,w6,w2,w5,w7,w1,w4,wc] t111
def t105 : BT := .nd t106 [7,we,w2,w7,w1,w3,w4,w0] t109
def t97 : BT := .nd t98 [7,992,w6,w2,w5,w7,w1,wz,w0] t105
def t115 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w6,w2,w5,w7,wu,w4,w0] .lf) [7,w6,w2,w5,w7,w4,wr,w0] (.nd .lf [7,w6,w2,w5,w7,w4,w1g,w0] .lf)) [7,w6,w2,w5,w7,w4,wd,w0] (.nd (.nd .lf [7,w6,w2,w5,w7,w4,w1m,w0] .lf) [7,w6,w2,w5,w1b,w1,w3,w0] .lf)) [7,w6,w2,w5,w1b,w1,w4,w0] (.nd (.nd (.nd .lf [7,w6,w2,w5,w1a,w1,w3,w0] .lf) [7,w6,w2,w5,w1a,w1,w4,w0] (.nd .lf [7,w6,w2,w5,wb,w1,w3,w0] .lf)) [7,w6,w2,w5,wb,w1,w4,w0] (.nd (.nd .lf [7,w6,w2,w5,w1h,w3,w4,w0] .lf) [7,w6,w2,w5,wj,w1,w3,w0] .lf))) [7,w6,w2,w5,wj,w1,w4,w0] (.nd (.nd (.nd (.nd .lf [7,w6,w2,w5,wj,w3,w4,w0] .lf) [7,w6,w2,w5,w1,wv,w3,w0] (.nd .lf [7,w6,w2,w5,w1,wv,w4,w0] .lf)) [7,w6,w2,w5,w1,w3,wu,w0] (.nd (.nd .lf [7,w6,w2,w5,w1,w3,w1j,w0] .lf) [7,w6,w2,w5,w1,w3,w4,w0] .lf)) [7,w6,w2,w5,w1,w3,w4,wy] (.nd (.nd (.nd .lf [7,w6,w2,w5,w1,w3,w4,wc] .lf) [7,w6,w2,w5,w1,w3,w4,wl] .lf) [7,w6,w2,w5,w1,w3,wq,w0] (.nd (.nd .lf [7,w6,w2,w5,w1,w3,wp,w0] .lf) [7,w6,w2,w5,w1,w3,w9,w0] .lf))))
def t116 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w6,w2,w5,w1,w3,wr,w0] .lf) [7,w6,w2,w5,w1,w3,wd,w0] (.nd .lf [7,w6,w2,w5,w1,w3,w1r,w0] .lf)) [7,w6,w2,w5,w1,wz,w4,w0] (.nd (.nd .lf [7,w6,w2,w5,w1,w10,w4,w0] .lf) [7,w6,w2,w5,w1,wa,w4,w0] .lf)) [7,w6,w2,w5,w1,w13,w4,w0] (.nd (.nd (.nd .lf [7,w6,w2,w5,w1,ww,w4,w0] .lf) [7,w6,w2,w5,w1,w4,w12,w0] (.nd .lf [7,w6,w2,w5,w1,w4,w1g,w0] .lf)) [7,w6,w2,w5,w1,w4,wd,w0] (.nd (.nd .lf [7,w6,w2,w5,w1,w4,w1r,w0] .lf) [7,w6,w2,w5,w1,w4,w0,w14] .lf))) [7,w6,w2,w5,w1,w4,w0,w1d] (.nd (.nd (.nd (.nd .lf [7,w6,w2,w5,w8,w3,w4,w0] .lf) [7,w6,w2,w5,wi,w3,w4,w0] (.nd .lf [7,w6,w2,w5,w3,wu,w4,w0] .lf)) [7,w6,w2,w5,w3,ww,w4,w0] (.nd (.nd .lf [7,w6,w2,w5,w3,w4,w12,w0] .lf) [7,w6,w2,w5,w3,w4,wr,w0] .lf)) [7,w6,w2,w5,w3,w4,w1m,w0] (.nd (.nd (.nd .lf [7,w6,w2,w5,w3,w4,w1r,w0] .lf) [7,w6,w2,w1y,w7,w1,w3,w0] .lf) [7,w6,w2,w1y,w7,w1,w4,w0] (.nd (.nd .lf [7,w6,w2,w1y,w1,w3,w4,w0] .lf) [7,w6,w2,w1z,w7,w1,w3,w0] .lf))))
def t114 : BT := .nd t115 [7,w6,w2,w5,w1,w3,w15,w0] t116
def t118 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w6,w2,w1z,w1,w3,w4,w0] .lf) [7,w6,w2,w23,w7,w3,w4,w0] (.nd .lf [7,w6,w2,w11,w7,w3,w4,w0] .lf)) [7,w6,w2,w11,w1,w3,w4,w0] (.nd (.nd .lf [7,w6,w2,w7,wj,w1,w3,w0] .lf) [7,w6,w2,w7,wj,w1,w4,w0] .lf)) [7,w6,w2,w7,wj,w3,w4,w0] (.nd (.nd (.nd .lf [7,w6,w2,w7,w1,wi,w3,w0] .lf) [7,w6,w2,w7,w1,wi,w4,w0] (.nd .lf [7,w6,w2,w7,w1,w3,w13,w0] .lf)) [7,w6,w2,w7,w1,w3,w1j,w0] (.nd (.nd .lf [7,w6,w2,w7,w1,w3,w4,w0] .lf) [7,w6,w2,w7,w1,w3,w4,wy] .lf))) [7,w6,w2,w7,w1,w3,w4,wc] (.nd (.nd (.nd (.nd .lf [7,w6,w2,w7,w1,w3,w4,wl] .lf) [7,w6,w2,w7,w1,w3,wq,w0] (.nd .lf [7,w6,w2,w7,w1,w3,wp,w0] .lf)) [7,w6,w2,w7,w1,w3,w12,w0] (.nd (.nd .lf [7,w6,w2,w7,w1,w3,wr,w0] .lf) [7,w6,w2,w7,w1,w3,wd,w0] .lf)) [7,w6,w2,w7,w1,w3,w1p,w0] (.nd (.nd (.nd .lf [7,w6,w2,w7,w1,wz,w4,w0] .lf) [7,w6,w2,w7,w1,w10,w4,w0] .lf) [7,w6,w2,w7,w1,wu,w4,w0] (.nd (.nd .lf [7,w6,w2,w7,w1,ww,w4,w0] .lf) [7,w6,w2,w7,w1,w4,w15,w0] .lf))))
def t119 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w6,w2,w7,w1,w4,wd,w0] .lf) [7,w6,w2,w7,w1,w4,w1p,w0] (.nd .lf [7,w6,w2,w7,w1,w4,w0,wm] .lf)) [7,w6,w2,w7,w1,w4,w0,w1d] (.nd (.nd .lf [7,w6,w2,w7,wn,w3,w4,w0] .lf) [7,w6,w2,w7,w8,w3,w4,w0] .lf)) [7,w6,w2,w7,wv,w3,w4,w0] (.nd (.nd (.nd .lf [7,w6,w2,w7,w3,w13,w4,w0] .lf) [7,w6,w2,w7,w3,ww,w4,w0] (.nd .lf [7,w6,w2,w7,w3,w4,w15,w0] .lf)) [7,w6,w2,w7,w3,w4,wr,w0] (.nd (.nd .lf [7,w6,w2,w7,w3,w4,w1m,w0] .lf) [7,w6,w2,w7,w3,w4,w1p,w0] .lf))) [7,w6,w2,w1b,w1,w3,w4,w0] (.nd (.nd (.nd (.nd .lf [7,w6,w2,w1a,w1,w3,w4,w0] .lf) [7,w6,w2,w1h,w1,w3,w4,w0] (.nd .lf [7,w6,w2,w1,wi,w3,w4,w0] .lf)) [7,w6,w2,w1,wv,w3,w4,w0] (.nd (.nd .lf [7,w6,w2,w1,w3,w13,w4,w0] .lf) [7,w6,w2,w1,w3,wu,w4,w0] .lf)) [7,w6,w2,w1,w3,w4,w15,w0] (.nd (.nd (.nd .lf [7,w6,w2,w1,w3,w4,w12,w0] .lf) [7,w6,w2,w1,w3,w4,w1r,w0] .lf) [7,w6,w2,w1,w3,w4,w1p,w0] (.nd (.nd .lf [7,w6,w2,w1,w3,w4,w0,wm] .lf) [7,w6,w2,w1,w3,w4,w0,w14] .lf))))
def t117 : BT := .nd t118 [7,w6,w2,w7,w1,w4,w1g,w0] t119
def t113 : BT := .nd t114 [7,w6,w2,w1z,w7,w1,w4,w0] t117
def t122 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w6,wt,w5,w7,w1,w4,w0] .lf) [7,w6,wt,w5,w7,w3,w4,w0] (.nd .lf [7,w6,wt,w5,w1,w3,w4,w0] .lf)) [7,w6,wt,w7,w1,w3,w4,w0] (.nd (.nd .lf [7,w6,w5,w7,w1,w8,w3,w0] .lf) [7,w6,w5,w7,w1,w8,w4,w0] .lf)) [7,w6,w5,w7,w1,w3,wh,w0] (.nd (.nd (.nd .lf [7,w6,w5,w7,w1,w3,wf,w0] .lf) [7,w6,w5,w7,w1,w3,w0,w1k] (.nd .lf [7,w6,w5,w7,w1,w3,w0,wl] .lf)) [7,w6,w5,w7,w1,wh,w4,w0] (.nd (.nd .lf [7,w6,w5,w7,w1,wh,w0] .lf) [7,w6,w5,w7,w1,w4,wf,w0] .lf))) [7,w6,w5,w7,w1,w4,w0,w1k] (.nd (.nd (.nd (.nd .lf [7,w6,w5,w7,w1,w4,w0,wl] .lf) [7,w6,w5,w7,w1,wf,w0] (.nd .lf [7,w6,w5,w7,w8,w3,w4,w0] .lf)) [7,w6,w5,w7,w3,wh,w4,w0] (.nd (.nd .lf [7,w6,w5,w7,w3,w4,wf,w0] .lf) [7,w6,w5,w7,w3,w4,w0,w1k] .lf)) [7,w6,w5,w7,w3,w4,w0,wl] (.nd (.nd (.nd .lf [7,w6,w5,w1,w8,w3,w4,w0] .lf) [7,w6,w5,w1,w3,wh,w4,w0] .lf) [7,w6,w5,w1,w3,w4,wf,w0] (.nd (.nd .lf [7,w6,w5,w1,w3,w4,w0,w1k] .lf) [7,w6,w5,w1,w3,w4,w0,wl] .lf))))
def t123 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w6,w7,w1,w8,w3,w4,w0] .lf) [7,w6,w7,w1,w3,wh,w4,w0] (.nd .lf [7,w6,w7,w1,w3,w4,wf,w0] .lf)) [7,w6,w7,w1,w3,w4,w0,w1k] (.nd (.nd .lf [7,w6,w7,w1,w3,w4,w0,wl] .lf) [7,w6,w7,w8,w3,w4,w0] .lf)) [7,w2,wt,w5,w7,w1,w3,w0] (.nd (.nd (.nd .lf [7,w2,wt,w5,w7,w1,w4,w0] .lf) [7,w2,wt,w5,w7,w3,w4,w0] (.nd .lf [7,w2,wt,w5,w1,w3,w4,w0] .lf)) [7,w2,wt,w7,w1,w3,w4,w0] (.nd (.nd .lf [7,w2,w5,w7,wb,w1,w3,w0] .lf) [7,w2,w5,w7,wb,w1,w4,w0] .lf))) [7,w2,w5,w7,wb,w3,w4,w0] (.nd (.nd (.nd (.nd .lf [7,w2,w5,w7,w1,wn,w3,w0] .lf) [7,w2,w5,w7,w1,wn,w4,w0] (.nd .lf [7,w2,w5,w7,w1,w3,wa,w0] .lf)) [7,w2,w5,w7,w1,w3,w9,w0] (.nd (.nd .lf [7,w2,w5,w7,w1,w3,w0,wy] .lf) [7,w2,w5,w7,w1,w3,w0,w20] .lf)) [7,w2,w5,w7,w1,wa,w4,w0] (.nd (.nd (.nd .lf [7,w2,w5,w7,w1,wa,w0] .lf) [7,w2,w5,w7,w1,w4,w9,w0] .lf) [7,w2,w5,w7,w1,w4,w0,wy] (.nd (.nd .lf [7,w2,w5,w7,w1,w4,w0,w20] .lf) [7,w2,w5,w7,w1,w9,w0] .lf))))
def t121 : BT := .nd t122 [7,w6,w5,w8,w3,w4,w0] t123
def t125 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w2,w5,w7,w3,wa,w4,w0] .lf) [7,w2,w5,w7,w3,w4,w9,w0] (.nd .lf [7,w2,w5,w7,w3,w4,w0,wy] .lf)) [7,w2,w5,w7,w3,w4,w0,w20] (.nd (.nd .lf [7,w2,w5,wb,w1,w3,w4,w0] .lf) [7,w2,w5,wb,w1,w3,w0] .lf)) [7,w2,w5,wb,w1,w4,w0] (.nd (.nd (.nd .lf [7,w2,w5,w1,wn,w3,w4,w0] .lf) [7,w2,w5,w1,w3,wa,w4,w0] (.nd .lf [7,w2,w5,w1,w3,w4,w9,w0] .lf)) [7,w2,w5,w1,w3,w4,w0,wy] (.nd (.nd .lf [7,w2,w5,w1,w3,w4,w0,w20] .lf) [7,w2,w5,w1,w3,w9,w0] .lf))) [7,w2,w5,w1,wa,w4,w0] (.nd (.nd (.nd (.nd .lf [7,w2,w7,wb,w1,w3,w4,w0] .lf) [7,w2,w7,w1,wn,w3,w4,w0] (.nd .lf [7,w2,w7,w1,w3,wa,w4,w0] .lf)) [7,w2,w7,w1,w3,w4,w9,w0] (.nd (.nd .lf [7,w2,w7,w1,w3,w4,w0,wy] .lf) [7,w2,w7,w1,w3,w4,w0,w20] .lf)) [7,w2,w7,wn,w3,w4,w0] (.nd (.nd (.nd .lf [8,31,992,w6,w2,w5,w7,w1,w3] .lf) [8,31,992,w6,w2,w5,w7,w1,w3,w0] .lf) [8,31,992,w6,w2,w5,w7,w1,w4] (.nd (.nd .lf [8,31,992,w6,w2,w5,w7,w3,w4] .lf) [8,31,992,w6,w2,w5,w1,w3,w4] .lf))))
def t126 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,31,992,w6,w5,w7,w1,w3,w0] .lf) [8,31,992,w6,w5,w7,w1,w4,w0] (.nd .lf [8,31,992,w6,w5,w7,w3,w4,w0] .lf)) [8,31,992,w6,w5,w1,w3,w4,w0] (.nd (.nd .lf [8,31,992,w6,w7,w1,w3,w4,w0] .lf) [8,31,992,w2,w5,w7,w1,w3,w0] .lf)) [8,31,992,w2,w5,w7,w1,w4,w0] (.nd (.nd (.nd .lf [8,31,992,w2,w5,w7,w3,w4,w0] .lf) [8,31,992,w2,w5,w1,w3,w4,w0] (.nd .lf [8,31,992,w2,w7,w1,w3,w4,w0] .lf)) [8,31,w6,w2,w5,w7,w1,w3,w0] (.nd (.nd .lf [8,31,w6,w2,w5,w7,w1,w4,w0] .lf) [8,31,w6,w2,w5,w7,w3,w4,w0] .lf))) [8,31,w6,w2,w5,w1,w3,w4,w0] (.nd (.nd (.nd (.nd .lf [8,31,w6,w2,w7,w1,w3,w4,w0] .lf) [8,992,w6,w2,w5,w7,w1,w3,w0] (.nd .lf [8,992,w6,w2,w5,w7,w1,w4,w0] .lf)) [8,992,w6,w2,w5,w7,w3,w4,w0] (.nd (.nd .lf [8,992,w6,w2,w5,w1,w3,w4,w0] .lf) [8,992,w6,w2,w7,w1,w3,w4,w0] .lf)) [8,w6,w2,w5,w7,w1,w3,w4,w0] (.nd (.nd (.nd .lf [8,w6,w2,w5,w7,w1,w3,w0] .lf) [8,w6,w2,w5,w7,w1,w4,w0] .lf) [8,w6,w2,w5,w7,w3,w4,w0] (.nd (.nd .lf [8,w6,w2,w5,w1,w3,w4,w0] .lf) [8,w6,w2,w7,w1,w3,w4,w0] .lf))))
def t124 : BT := .nd t125 [8,31,992,w6,w2,w7,w1,w3,w4] t126
def t120 : BT := .nd t121 [7,w2,w5,w7,wn,w3,w4,w0] t124
def t112 : BT := .nd t113 [7,w6,wt,w5,w7,w1,w3,w0] t120
def t96 : BT := .nd t97 [7,w6,w2,w5,w7,w13,w4,w0] t112
def t64 : BT := .nd t65 [6,w5,wb,w1,w3,w0,w1k] t96
def t0 : BT := .nd t1 [6,w6,w5,w7,w1,w2d,w0] t64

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
    (hrep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768964 (5 * i.val + j.val)) C) : 9 ≤ C.size := by
  let f : BFn 10 := fun x => C.eval (List.ofFn x)
  have p (i j : Fin 5) : f (pt 10 (2 ^ i.val + 2 ^ (5 + j.val))) = Nat.testBit 11768964 (5 * i.val + j.val) := by
    change C.eval _ = _
    rw [oneEach_point i j]
    exact hrep i j
  have e0 : f (pt 10 33) = false := p 0 0
  have e1 : f (pt 10 65) = false := p 0 1
  have e2 : f (pt 10 129) = true := p 0 2
  have e3 : f (pt 10 257) = false := p 0 3
  have e4 : f (pt 10 513) = false := p 0 4
  have e5 : f (pt 10 34) = false := p 1 0
  have e6 : f (pt 10 66) = false := p 1 1
  have e7 : f (pt 10 130) = true := p 1 2
  have e8 : f (pt 10 258) = false := p 1 3
  have e9 : f (pt 10 514) = false := p 1 4
  have e10 : f (pt 10 36) = true := p 2 0
  have e11 : f (pt 10 68) = false := p 2 1
  have e12 : f (pt 10 132) = true := p 2 2
  have e13 : f (pt 10 260) = false := p 2 3
  have e14 : f (pt 10 516) = false := p 2 4
  have e15 : f (pt 10 40) = true := p 3 0
  have e16 : f (pt 10 72) = true := p 3 1
  have e17 : f (pt 10 136) = true := p 3 2
  have e18 : f (pt 10 264) = false := p 3 3
  have e19 : f (pt 10 520) = false := p 3 4
  have e20 : f (pt 10 48) = true := p 4 0
  have e21 : f (pt 10 80) = true := p 4 1
  have e22 : f (pt 10 144) = false := p 4 2
  have e23 : f (pt 10 272) = true := p 4 3
  have e24 : f (pt 10 528) = false := p 4 4
  have hy : encL f L_ = Y_ := by
    simp only [L_, encL, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24]
    decide +kernel
  have hnc : ∃ a b : Fin 10 → Bool, f a ≠ f b :=
    ⟨pt 10 129, pt 10 33, by rw [e2, e0]; decide⟩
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

def circ : Circuit := ⟨[⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [17, 13]⟩], 18⟩
theorem fits : FanInTwo circ := shapeB_sound (by decide)
theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circ := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
set_option maxRecDepth 100000 in
theorem right : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768964 (5 * i.val + j.val)) circ := by
  decide +kernel

end PEqualNP.Outside.V_meta_123718__k9_aux

theorem PEqualNP.Outside.V_meta_123718__k9 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768964 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768964 (5 * i.val + j.val)) C →
  9 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_123718__k9_aux.circ, PEqualNP.Outside.V_meta_123718__k9_aux.fits, PEqualNP.Outside.V_meta_123718__k9_aux.back, by decide, PEqualNP.Outside.V_meta_123718__k9_aux.right⟩, ?_⟩
  intro C hfan _ hrep
  exact PEqualNP.Outside.V_meta_123718__k9_aux.StateData.lowerS C hfan hrep
