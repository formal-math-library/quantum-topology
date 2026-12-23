/-
The change of the preferred frame of the ghost vacua with the Lagrangian subgroup.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Surface
import Canon.Lemmas.FurtherNotions.Ghost.Line

/-!
# The change of the preferred frame

The preferred frames of the ghost vacua of a pointed curve for two Lagrangian subgroups differ, up
to a sign, by the determinant of the periods over the second of the one-forms normalised on the
first.

## Main results

* `FurtherNotions.Ghost.IsPreferredFrame.eq_det_smul`: the determinant.
* `FurtherNotions.Ghost.IsPreferredFrame.pow_four`: the fourth powers, by the frame exponent.
-/

open Set AlgebraicTopology BordismB FarTopology.ConformalBlocks
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Ghost

variable {S : MarkedSurface} {m : ℕ} {c : PointedCurve S m}
  {A B : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}

/-- **The change of the preferred frame**: if the one-forms with unit periods on `A` have the
periods `R` over `B`, the preferred frame of `A` is `det R` times that of `B`, up to a sign. -/
theorem IsPreferredFrame.eq_det_smul {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : letI := c.complexStructure.chartedSpace; IsPeriodRatio S.surface A B R)
    (hA : S.surface.IsCupLagrangian A) (hB : S.surface.IsCupLagrangian B)
    {e e' : Module.Dual ℂ (Fock (PointIndex S m))}
    (he : IsPreferredFrame c A e) (he' : IsPreferredFrame c B e') :
    e = R.det • e' ∨ e = -R.det • e' := by
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  obtain ⟨a, b, γ, δ, η, ha, hsa, hb, hsb, hdual, hη, hper⟩ := hR
  have hηA : HasUnitPeriods c A η :=
    ⟨hη, a, γ, ha, hsa, fun i => (hdual i).1, fun i j => (hper i j).1⟩
  choose θ hθ hcl hθper using fun j : Fin n => (finrank_eq_and_exists_periods_eq
    c.complexStructure hB hb hsb).2 fun i => if i = j then 1 else 0
  have hθδ : ∀ i j, pathIntegral (θ j) (δ i) = if i = j then 1 else 0 := fun i j =>
    ((hcl j).pathIntegral_eq_periodMap (hdual i).2).trans (hθper j i)
  have hθB : HasUnitPeriods c B θ := ⟨hθ, b, δ, hb, hsb, fun i => (hdual i).2, hθδ⟩
  obtain ⟨w, hw⟩ := hηA.exists_expansions
  obtain ⟨w', hw'⟩ := hθB.exists_expansions
  obtain ⟨h, q, hq⟩ := exists_componentPoints c
  obtain ⟨e₁, he₁, hv₁, -⟩ := hηA.exists_isPreferredFrame hA hw hq
  obtain ⟨e₂, he₂, hv₂, -⟩ := hθB.exists_isPreferredFrame hB hw' hq
  have h1 := hθB.eq_det_smul_or hB hw' (θ' := η) (A := R) (fun j => by
    rw [eq_sum_pathIntegral hB hθ hsb (fun i => (hdual i).2) hθδ (hη j)]
    exact Finset.sum_congr rfl fun i _ => by rw [(hper i j).2]) hw hq hq he₂.1 he₁.1 hv₂ hv₁
  rcases he.eq_or_eq_neg he₁ hA with rfl | rfl <;> rcases he'.eq_or_eq_neg he₂ hB with rfl | rfl <;>
    simpa [neg_eq_iff_eq_neg, or_comm] using h1

/-- **The frame exponent is a logarithm of the determinant**, up to a fourth root of unity. -/
theorem exp_four_mul_of_isFrameExponent (C : ComplexStructure S.surface) {Λ : ℂ}
    (hΛ : letI := C.chartedSpace; IsFrameExponent S.surface A B Λ) {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : letI := C.chartedSpace; IsPeriodRatio S.surface A B R) :
    Complex.exp (4 * Λ) = R.det ^ 4 := by
  let := C.chartedSpace
  obtain ⟨f, -, hf, -, rfl⟩ := (hR.isCuspLogarithm_iff C hΛ.2.1 hΛ.2.2.1).2 (hΛ.eq_frameExponent hR)
  exact (hf 1 le_rfl).trans (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.det ^ 4)
    (Matrix.ext fun i j => by simp))

/-- **The fourth powers of the preferred frames** differ by the exponential of the frame
exponent. -/
theorem IsPreferredFrame.pow_four {Λ : ℂ}
    (hΛ : letI := c.complexStructure.chartedSpace; IsFrameExponent S.surface A B Λ)
    {e e' : Module.Dual ℂ (Fock (PointIndex S m))}
    (he : IsPreferredFrame c A e) (he' : IsPreferredFrame c B e') (v : Fock (PointIndex S m)) :
    e v ^ 4 = Complex.exp (4 * Λ) * e' v ^ 4 := by
  obtain ⟨n, R, hR, -⟩ := hΛ.2.2.2
  rw [exp_four_mul_of_isFrameExponent c.complexStructure hΛ hR, ← mul_pow]
  rcases IsPreferredFrame.eq_det_smul hR hΛ.2.1 hΛ.2.2.1 he he' with rfl | rfl
  · rfl
  · rw [LinearMap.smul_apply, smul_eq_mul, neg_mul, Even.neg_pow (by decide)]

end FurtherNotions.Ghost

end
