/-
The Hopf triplet of three Hopf algebras with trivial pairings.
-/
import Canon.Hopf.Triplet

/-!
# The triplet of the counits

The products of the counits are pairings that make any three Hopf algebras a Hopf triplet.

## Main definition

* `Hopf.counitPairing k A B`: the pairing `(a, b) ↦ ε(a) ε(b)`.

## Main result

* `Hopf.isTriplet_counitPairing`: the three pairings form a triplet.
-/

open Coalgebra TensorProduct

noncomputable section

namespace Hopf

variable (k A B C : Type*) [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
  [Ring C] [HopfAlgebra k C]

/-- The pairing of two Hopf algebras by their counits. -/
def counitPairing : A →ₗ[k] B →ₗ[k] k :=
  (LinearMap.mul k k).compl₁₂ (counit (R := k) (A := A)) (counit (R := k) (A := B))

variable {k A B C}

@[simp]
theorem counitPairing_apply (a : A) (b : B) :
    counitPairing k A B a b = counit (R := k) a * counit (R := k) b :=
  rfl

/-- The counit evaluated on both factors of a coproduct is the counit. -/
theorem mul'_map_smul_counit (s t : k) (a : A) :
    LinearMap.mul' k k (TensorProduct.map (s • counit (R := k) (A := A))
      (t • counit (R := k) (A := A)) (comul (R := k) a)) = s * t * counit a := by
  have e : ∀ z : A ⊗[k] A, LinearMap.mul' k k (TensorProduct.map (s • counit (R := k) (A := A))
      (t • counit (R := k) (A := A)) z) =
        s * t * counit (TensorProduct.lid k A ((counit (R := k) (A := A)).rTensor A z)) := by
    intro z
    induction z with
    | zero => simp
    | tmul p q => simp; ring
    | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  rw [e, rTensor_counit_comul]
  simp

/-- The pairing of the counits is a doublet pairing. -/
theorem isDoubletPairing_counitPairing : IsDoubletPairing (counitPairing k A B) := by
  have hl : ∀ a : A, counitPairing k A B a = counit (R := k) a • counit (R := k) (A := B) :=
    fun _ => rfl
  have hr : ∀ b : B, (counitPairing k A B).flip b = counit (R := k) b • counit (R := k) (A := A) :=
    fun b => LinearMap.ext fun a => mul_comm _ _
  refine ⟨fun x y b => ?_, fun x b c => ?_, fun b => by simp, fun x => by simp⟩
  · rw [hl x, hl y, mul'_map_smul_counit]
    simp
  · rw [hr b, hr c, mul'_map_smul_counit]
    simp
    ring

/-- The pairings of the counits form a triplet. -/
theorem isTriplet_counitPairing :
    IsTriplet (counitPairing k A B) (counitPairing k B C) (counitPairing k C A) :=
  ⟨isDoubletPairing_counitPairing, isDoubletPairing_counitPairing, isDoubletPairing_counitPairing,
    fun a b c => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by simp only [counitPairing_apply]; ring⟩

end Hopf

end
