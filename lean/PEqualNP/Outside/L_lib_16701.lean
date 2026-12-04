import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16701

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit := ⟨[⟨GateOp.and, [0, 3]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.and, [9, 5]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.and, [13, 7]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [15, 10]⟩], 16⟩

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

theorem small : circ.size ≤ 11 := by decide

set_option maxRecDepth 100000 in
theorem right : ∀ x : Fin 6 → Bool, circ.eval (List.ofFn x) = (1962173060915899008 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_lib_16701

theorem PEqualNP.Outside.L_lib_16701 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1962173060915899008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_lib_16701.circ, PEqualNP.Outside.L_lib_16701.fits, PEqualNP.Outside.L_lib_16701.small, PEqualNP.Outside.L_lib_16701.right⟩
