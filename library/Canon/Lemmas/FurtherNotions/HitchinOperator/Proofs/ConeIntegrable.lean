/-
The density of homogeneous coordinates is integrable.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameLinear
import Canon.Lemmas.FurtherNotions.HitchinOperator.AffineVolume
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeAffine
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.DensityPole

/-!
# Integrability of the explicit Ricci potential

The negative of the logarithm of the density of homogeneous coordinates is an explicit Ricci
potential of the moduli space for `(2, 2, 0)`, up to a factor.  It is integrable.

## Main result

* `FurtherNotions.HitchinOperator.integrable_coneDensity`
-/

open FurtherTheory.Faithful MeasureTheory QuantumRep.SUn
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {N : ℕ} {Q : QuantumModuli 2 2 0} {C : TeichmullerCoordinates 2 N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}

/-- **The explicit Ricci potential is integrable**, for every Liouville measure. -/
theorem integrable_coneDensity (hF : IsHitchinFrame Q C V Z q)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ V)
    [MeasurableSpace (irreducibleModuli 2 2 0)] [BorelSpace (irreducibleModuli 2 2 0)] :
    letI := Q.charted
    letI := Q.isManifold
    ∀ vol : Manifold.LiouvilleMeasure (𝓡 (moduliDim 2 2))
      fun m => (2 * Real.pi) • Q.symplecticForm m,
        IsFiniteMeasure vol.μ ∧ Integrable (coneDensity Z y) vol.μ := by
  let := Q.charted
  have := Q.isManifold
  have := nonempty_irrTotal Q
  have h1 := hF.toIsMovingFrame.exists_projectiveFrame rfl hy
    (HitchinFormula.exists_projectiveFrame_log Q (C.isTeichmullerPoint_lift y)).choose
  have h2 := exists_polynomial_mul_det_le hF hy
  obtain ⟨F, hFZ⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have h3 := exists_isAffineChart F j
  rw [hFZ] at h3
  obtain ⟨c, hc⟩ := h3
  have h4 := hj c hc
  obtain ⟨P, B, hP, hPB⟩ := h4
  have hu : ContMDiff (𝓡 (moduliDim 2 2)) 𝓘(ℝ) ∞ (coneDensity Z y) :=
    isSmoothFunction_coneDensity hF hy rfl
  refine fun vol => ⟨isFiniteMeasure_liouville F vol, ?_⟩
  refine (hFZ.symm ▸ hc : IsAffineChart _ _ _ F.toFun j c).integrable_logDensity F hP
    hu.continuous.measurable hPB (fun p hp => ?_) vol
  rw [hFZ] at hp ⊢
  exact coneDensity_affineChart hF hy hc hp

end FurtherNotions.HitchinOperator
