import Canon.FloerAnalysis.Energy
import Canon.Lemmas.Riemannian.Surgery.Width.Energy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The energy of a map of the plane

For a map of the plane into a finite-dimensional space with a Riemannian metric, the energy used in
the proofs about Ricci flow is a real number, an integral that is zero if the density is not
integrable. The official energy is an extended real number, and the two agree.

## Main results

* `Published3.Links.Energy.energy_eq_toReal`: the energy of the proofs is the official one, as a
  real number.
-/

open MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace Published3.Links.Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option backward.isDefEq.respectTransparency false in
/-- A Riemannian metric on a normed space is a continuous function with values in the bilinear
forms. -/
theorem continuous_inner
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : E => TangentSpace 𝓘(ℝ, E) x) :
    Continuous (X := E) (Y := E →L[ℝ] E →L[ℝ] ℝ) g.inner := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have h := (Bundle.contMDiffAt_section x₀).1 (g.contMDiff x₀)
  have e : (fun x => (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : E => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀
        ⟨x, g.inner x⟩).2) = g.inner := by
    funext x
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
  rw [e] at h
  exact h.continuousAt

variable [FiniteDimensional ℝ E]

/-- The energy density of every map of the plane is a measurable function. -/
theorem measurable_meanDensity {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hG : Continuous G) (u : ℂ → E) :
    Measurable (Riemannian.Width.meanDensity G u) := by
  borelize E
  classical
  set D : Set ℂ := {z | DifferentiableAt ℝ u z}
  have hD : MeasurableSet D := measurableSet_of_differentiableAt ℝ u
  have hu : Measurable (D.piecewise u fun _ => 0) :=
    ContinuousOn.measurable_piecewise
      (fun z hz => (show DifferentiableAt ℝ u z from hz).continuousAt.continuousWithinAt)
      continuousOn_const hD
  have key : ∀ v : ℂ, Measurable fun z => G (u z) (fderiv ℝ u z v) (fderiv ℝ u z v) := by
    intro v
    have hc : Continuous fun p : E × E => G p.1 p.2 p.2 :=
      ((hG.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
    convert hc.measurable.comp (hu.prodMk (measurable_fderiv_apply_const ℝ u v)) using 1
    funext z
    by_cases hz : z ∈ D
    · simp only [Function.comp_apply, piecewise_eq_of_mem _ _ _ hz]
    · simp [fderiv_zero_of_not_differentiableAt hz]
  exact ((key 1).add (key Complex.I)).div_const 2

/-- **Energy.** For every map `u` of the plane into a finite-dimensional space with a Riemannian
metric, the energy of the proofs is the official energy over the whole plane, read as a real number:
it is zero if the official energy is infinite. -/
theorem energy_eq_toReal
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : E => TangentSpace 𝓘(ℝ, E) x)
    (u : ℂ → E) :
    Riemannian.Width.energy g.inner u = (FloerAnalysis.energy g univ u).toReal := by
  have hpos : ∀ z, 0 ≤ Riemannian.Width.meanDensity g.inner u z :=
    Riemannian.Width.meanDensity_nonneg (fun x v => by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (g.pos x v hv).le) u
  refine (integral_eq_lintegral_of_nonneg_ae (.of_forall hpos)
    (measurable_meanDensity (continuous_inner g) u).aestronglyMeasurable).trans ?_
  rw [FloerAnalysis.energy, Measure.restrict_univ, ← lintegral_const_mul' _ _ (by simp)]
  refine congrArg _ (lintegral_congr fun z => ?_)
  rw [mfderiv_eq_fderiv, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_mul (by positivity)]
  exact congrArg ENNReal.ofReal (div_eq_inv_mul _ _)

end Published3.Links.Energy
