import Canon.Hopf.DualBraided
import Canon.Lemmas.Hopf.BraidedAntipodeDrinfeld

/-!
# The antipode of the braided Hopf algebra of a quasitriangular Hopf algebra

A Hopf algebra `A` with a universal R-matrix `R = ∑ a ⊗ b` carries a second structure of a Hopf
algebra, in the braided category of its modules. Its antipode is written in two ways: as the map
`z ↦ ∑ b S(a ▷ z)`, which is `Hopf.braidedAntipode` at the tensor `R`, and as the last of the five
operations of `Hopf.dualBraidedHopf`. Here the two are identified.

## Main results

* `Published.Links.BraidedAntipode.antipode_dualBraidedHopf`: the two antipodes are equal.
-/

namespace Published.Links.BraidedAntipode

open Hopf HopfAlgebra TensorProduct

universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The product of the two factors of `∑ S(z b) ⊗ a` is `∑ S(b) S(z) a`, for `R = ∑ a ⊗ b`. -/
theorem mul_antipode_comm (R : A ⊗[k] A) (z : A) :
    LinearMap.mul' k A ((antipode k).rTensor A (z ⊗ₜ 1 * TensorProduct.comm k A A R)) =
      antipodeSandwich k R (antipode k z) := by
  induction R using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [antipode_mul_antidistrib]
  | add x y hx hy => simp [mul_add, hx, hy]

/-- **The braided antipodes agree.** For every universal R-matrix `R` of a Hopf algebra over a
field, the antipode of `Hopf.dualBraidedHopf` is `Hopf.braidedAntipode` at `R`. -/
theorem antipode_dualBraidedHopf (hR : IsUniversalRMatrix k R) :
    (dualBraidedHopf hR).2.2.2.2 = braidedAntipode k R :=
  LinearMap.ext fun z => (congrArg (Ring.inverse (drinfeldElement k R) * ·)
    (mul_antipode_comm R z)).trans (hR.braidedAntipode_apply z).symm

end Published.Links.BraidedAntipode
