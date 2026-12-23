import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CassonGordon.SliceCover.BranchedHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CassonGordon.SliceCover.CoverPieces
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.KroneckerBridge
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SingularHomology.IntToRat
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Have

/-!
# Rational cohomology when the integral homology is killed by a number

If a nonzero integer kills the integral homology in one degree, the rational cohomology vanishes
in that degree.

## Main results

* `FurtherProofs.DInvariant.CassonGordon.subsingleton_singularCohomologyB_of_zsmul_eq_zero`.
-/

open CategoryTheory AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.CassonGordon

/-- Integral homology killed by a nonzero integer has no rational cohomology. -/
theorem subsingleton_singularCohomologyB_of_zsmul_eq_zero {X : Type} [TopologicalSpace X] {k : ℕ}
    {m : ℤ} (hm : m ≠ 0) (h : ∀ x : (chainHomology k).obj (TopCat.of X), m • x = 0) :
    Subsingleton (singularCohomologyB ℚ X ℚ k) := by
  refine ⟨fun a b => (singularCohomologyRatEquivDual X k).injective (LinearMap.ext fun v => ?_)⟩
  obtain ⟨m', hm', z, hz⟩ := exists_int_smul_eq_singularHomologyIntToRat v
  have hz0 : m • z = 0 := by
    obtain ⟨x, rfl⟩ := (intCoeffEquiv k X).surjective z
    rw [← map_zsmul, h, map_zero]
  have hv : ((m : ℚ) * m') • v = 0 := by
    rw [mul_smul, hz, Int.cast_smul_eq_zsmul, ← map_zsmul, hz0, map_zero]
  rw [(smul_eq_zero.1 hv).resolve_left
    (mul_ne_zero (Int.cast_ne_zero.2 hm) (Int.cast_ne_zero.2 hm')), map_zero, map_zero]

end FurtherProofs.DInvariant.CassonGordon

end
