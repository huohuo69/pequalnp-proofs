import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146163

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.and, [8, 9]⟩, ⟨GateOp.or, [10, 7]⟩], 11⟩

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
  have h1 := this.1
  cases hop : g.op <;> rw [hop] at h1 <;> simp_all [okOp]

theorem fits : FanInTwo circ := shapeB_sound (by decide)

theorem small : circ.size ≤ 6 := by decide

set_option maxRecDepth 100000 in
theorem right : ∀ x : Fin 6 → Bool, circ.eval (List.ofFn x) = (12315657095938179296 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_146163

theorem PEqualNP.Outside.L_meta_146163 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12315657095938179296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_146163.circ, PEqualNP.Outside.L_meta_146163.fits, PEqualNP.Outside.L_meta_146163.small, PEqualNP.Outside.L_meta_146163.right⟩
