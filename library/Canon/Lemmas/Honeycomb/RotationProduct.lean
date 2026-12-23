/-
Kitaev's rotation of the links as a product of one-spin operators.
-/
import Canon.Honeycomb.LinkRotation
import Canon.Lemmas.Quantum.ProductOperator
import Mathlib.Data.Finset.NoncommProd

/-!
# Kitaev's rotation of the links as a product

* `Quantum.tensorOp_eq_noncommProd`: a product operator is the product of its one-spin operators.
* `Honeycomb.linkRotation_eq_prod`: formula (38) of Kitaev for the rotation of the links.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operators on different qubits commute. -/
theorem pairwise_commute_siteOp (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) (s : Set ι) :
    s.Pairwise (Function.onFun Commute fun e => siteOp e (u e)) :=
  fun _ _ _ _ h => siteOp_comm_of_ne h _ _

/-- A product operator is the product of commuting operators on one qubit each. -/
theorem tensorOp_eq_noncommProd (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorOp u =
      Finset.univ.noncommProd (fun e => siteOp e (u e)) (pairwise_commute_siteOp u _) := by
  have key : ∀ s : Finset ι, s.noncommProd (fun e => siteOp e (u e))
      (pairwise_commute_siteOp u _) = tensorOp fun e => if e ∈ s then u e else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [tensorOp_one]
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih, siteOp, tensorOp_mul]
      refine congrArg tensorOp (funext fun e => ?_)
      obtain rfl | h := eq_or_ne e a
      · simp [ha]
      · simp [h]
  simpa using (key Finset.univ).symm

end Quantum

namespace Honeycomb

open Quantum

/-- **Formula (38) of Kitaev.**  The rotation is the product over all links of the operators that
act on the spin of the link, by `X` on the horizontal and by `Y` on the vertical ones. -/
theorem linkRotation_eq_prod (L : ℕ) [NeZero L] (X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ) :
    linkRotation L X Y = Finset.univ.noncommProd
      (fun e : ZMod L × ZMod L × Fin 2 =>
        siteOp e (if e.2.2 = 0 then (X : Matrix (ZMod 2) (ZMod 2) ℂ) else Y))
      fun _ _ _ _ h => siteOp_comm_of_ne h _ _ :=
  tensorOp_eq_noncommProd _

end Honeycomb
