/-
The multiples of the boundary of the disc on the toric brane.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLink
import Canon.Lemmas.FurtherProofs.SkeinCount.LinkMultiple
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Curve

/-!
# Multiples of the boundary of the disc

## Main result

* `SkeinCount.ToricDisc.eq_of_smul_linkClass_eq`: a multiple `w z^k a^m` of the boundary of the disc
  determines `k`, `m` and `w`.
-/

open LaurentPolynomial Set

namespace SkeinCount

/-- A coefficient `w z^k a^m` that is not zero determines `k`, `m` and `w`. -/
theorem eq_of_single_eq {k k' m m' : ℤ} {w w' : ℚ} (hw : w ≠ 0)
    (h : (HahnSeries.single k (C w * T m) : Scalars) = HahnSeries.single k' (C w' * T m')) :
    k = k' ∧ m = m' ∧ w = w' := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T] at h
  have h0 : (AddMonoidAlgebra.single m w : LaurentPolynomial ℚ) ≠ 0 :=
    AddMonoidAlgebra.single_ne_zero.2 hw
  have hk : k = k' := by
    by_contra hne
    have h1 := congrArg (fun f : Scalars => f.coeff k) h
    simp only [HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne hne] at h1
    exact h0 h1
  subst hk
  rcases AddMonoidAlgebra.single_inj.1 (HahnSeries.single_injective k h) with h1 | h1
  exacts [⟨rfl, h1⟩, (hw h1.1).elim]

namespace ToricDisc

/-- A multiple of the boundary of the disc determines its coefficient. -/
theorem eq_of_smul_linkClass_eq {k k' m m' : ℤ} {w w' : ℚ} (hw : w ≠ 0)
    {D : Homfly.ClosedLink punctured} (hD : IsBoundaryLink torus (upward _) disc D)
    (h : (HahnSeries.single k (C w * T m) : Scalars) • linkClass core =
      (HahnSeries.single k' (C w' * T m') : Scalars) • linkClass D) :
    k = k' ∧ m = m' ∧ w = w' := by
  have hL := (isLagrangianEmbedding_brane isTube_punctured).1
  have h1 : linkClass D = linkClass core :=
    hD.mk_eq (hL.contMDiff.mdifferentiable (by simp)) hL.isEmbedding.injective hL.injective_mfderiv
      (contMDiff_disc.mdifferentiable (by simp)) isBoundaryLink_disc _ _ _
  rw [h1] at h
  exact eq_of_single_eq hw (smul_linkClass_injective core h)

end ToricDisc

end SkeinCount
