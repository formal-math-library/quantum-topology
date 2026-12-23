import Canon.Lemmas.Links2.Proofs.Hyperbolic.IdealSphere
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.Barycentre
import Canon.Published2.ConformalBarycentre

/-!
# Barycentres of measures on the sphere at infinity

The proofs call a point of hyperbolic 3-space the barycentre of a measure on the sphere at infinity
if its form is the mean of the null forms that have product one with it. Only probability measures
have a barycentre in this sense, and for them it is the official conformal barycentre.

## Main results

* `Published2.Links.Barycentre.isBarycentre_iff`
-/

noncomputable section

open Canon.UpperHalfSpace3 (IdealSphere IsBarycentre formInner lorentzPoint)
open Hyperbolic.UpperHalfSpace (toOther)
open MeasureTheory
open Published2.Links.IdealSphere (form_toMinkowski sphereHomeomorph toMinkowski
  toMinkowski_lorentzPoint)
open Published2.LorentzModel (hyperboloidPoint)

namespace Published2.Links.Barycentre

/-- A measure with a barycentre has total mass one. -/
theorem isProbabilityMeasure {σ : Measure IdealSphere} {y : Canon.UpperHalfSpace3}
    (h : IsBarycentre σ y) : IsProbabilityMeasure σ := by
  have h₁ := h.integral_formInner (lorentzPoint y)
  simp only [div_self (IdealSphere.formInner_pos y _).ne',
    Canon.UpperHalfSpace3.formInner_lorentzPoint_self, integral_const, smul_eq_mul, mul_one,
    measureReal_def, ENNReal.toReal_eq_one_iff] at h₁
  exact ⟨h₁⟩

/-- **Barycentres agree.** Let `μ` be a finite measure on the official sphere at infinity and `p` a
point of hyperbolic 3-space. In the coordinates of the proofs `p` is a barycentre of `μ` in the
sense of `Canon.UpperHalfSpace3.IsBarycentre` exactly when `μ` has total mass one and `p` is a
conformal barycentre of `μ`. -/
theorem isBarycentre_iff (μ : FiniteMeasure (KleinModel.idealSphere 3))
    (p : Hyperbolic.UpperHalfSpace) :
    IsBarycentre ((μ : Measure _).map sphereHomeomorph.symm) (toOther p) ↔
      μ.mass = 1 ∧ IsConformalBarycentre μ (hyperboloidPoint p) := by
  have hmass : IsProbabilityMeasure ((μ : Measure _).map sphereHomeomorph.symm) ↔ μ.mass = 1 := by
    rw [isProbabilityMeasure_iff, Measure.map_apply sphereHomeomorph.symm.continuous.measurable
      MeasurableSet.univ, Set.preimage_univ, ← FiniteMeasure.ennreal_mass, ENNReal.coe_eq_one]
  rw [← and_iff_right_of_imp (hmass.1 ∘ isProbabilityMeasure)]
  refine and_congr_right fun h1 => ?_
  have hform : ∀ ξ : KleinModel.idealSphere 3, (MinkowskiSpace.form 4 (hyperboloidPoint p) ξ)⁻¹ •
      ξ.1 = toMinkowski ((formInner (lorentzPoint (toOther p)) (sphereHomeomorph.symm ξ).1)⁻¹ •
        (sphereHomeomorph.symm ξ).1) := fun ξ => by
    have e : toMinkowski (sphereHomeomorph.symm ξ).1 = ξ.1 :=
      congrArg Subtype.val (sphereHomeomorph.apply_symm_apply ξ)
    rw [map_smul, ← form_toMinkowski, toMinkowski_lorentzPoint, e]
  have hc : Continuous fun ξ : KleinModel.idealSphere 3 =>
      (MinkowskiSpace.form 4 (hyperboloidPoint p) ξ)⁻¹ • ξ.1 := by
    simp only [hform]
    exact toMinkowski.continuous.comp
      ((Canon.UpperHalfSpace3.continuous_scaled _).comp sphereHomeomorph.symm.continuous)
  have hself : MinkowskiSpace.form 4 (hyperboloidPoint p) (hyperboloidPoint p) = 1 := by
    rw [← toMinkowski_lorentzPoint, form_toMinkowski,
      Canon.UpperHalfSpace3.formInner_lorentzPoint_self]
  have hpos : 0 < hyperboloidPoint p 0 := by
    have hz := Complex.normSq_nonneg p.z
    have ht := p.t_pos
    simp only [hyperboloidPoint, Matrix.cons_val_zero]
    positivity
  have hreal : (μ : Measure (KleinModel.idealSphere 3)).real Set.univ = 1 := by
    rw [measureReal_def, ← FiniteMeasure.ennreal_mass, h1, ENNReal.coe_one, ENNReal.toReal_one]
  have := sphereHomeomorph.compactSpace
  rw [IsConformalBarycentre, and_iff_right hself, and_iff_right hpos, integral_sub
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _), integral_const, hreal, one_smul, sub_eq_zero]
  simp only [hform]
  rw [toMinkowski.integral_comp_comm, ← toMinkowski_lorentzPoint, toMinkowski.injective.eq_iff,
    IsBarycentre, integral_map sphereHomeomorph.symm.continuous.measurable.aemeasurable
      (Canon.UpperHalfSpace3.continuous_scaled _).aestronglyMeasurable]

end Published2.Links.Barycentre
