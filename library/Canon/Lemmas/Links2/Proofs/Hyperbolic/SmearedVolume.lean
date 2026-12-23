/-
The volume of the straightened image of a smeared simplex, in the proofs.
-/
import Canon.Lemmas.Links2.Proofs.Hyperbolic.StraightVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Comparison
import Canon.Published3.Hyperbolic.Smearing

/-!
# Smeared simplices

The proofs integrate the signed volumes of the straightened images of the translates of a simplex
over the matrices that carry the base point into a fundamental domain of a hyperbolic manifold, for
a Haar measure of `SL(2, ℂ)`.  This is the integral of the volume of the straightened image over the
smeared chain of the simplex, up to the normalisation of the Haar measure and the sign, as the
proofs orient the simplices in the other way.

## Main result

* `Published3.Links.Smearing.averageVolume_eq`
-/

noncomputable section

open Canon.UpperHalfSpace3 MeasureTheory Measure Metric Published2.LorentzModel
open Hyperbolic Published2.StraightSimplex Published3.Hyperbolic
open Published2.Links.StraightVolume (lorentzPoint_toOther straightVolume_eq_neg)
open Hyperbolic.UpperHalfSpace (basePoint toOther toOther_smul)
open scoped MatrixGroups

namespace Published3.Links.Smearing

attribute [local instance] borelSpecialLinear

/-- The signed volume of the straightened image of a translate of a simplex. -/
theorem imageVolume_eq_neg (F : Canon.UpperHalfSpace3 → Canon.UpperHalfSpace3)
    {x : Fin 4 → Fin 4 → ℝ} (hx : ∀ k, x k ∈ timelike) (g : SL(2, ℂ)) :
    imageVolume F x g = -signedVolume fun k =>
      hyperboloidPoint (toOther.symm (F (toOther (g • toOther.symm (rayPoint (x k)))))) := by
  have h (k : Fin 4) : coneLift F (congrCLM g (x k)) = √(formInner (x k) (x k)) •
      Published2.Links.StraightVolume.formVector (hyperboloidPoint
        (toOther.symm (F (toOther (g • toOther.symm (rayPoint (x k))))))) := by
    rw [← lorentzPoint_toOther, toOther.apply_symm_apply, toOther_smul, toOther.apply_symm_apply,
      coneLift, formInner_congrCLM g (hx k), rayPoint_congrCLM g (hx k)]
  rw [imageVolume, funext h,
    straightVolume_smul fun k => Real.sqrt_pos.2 (formInner_self_pos (hx k)), straightVolume_eq_neg]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace C(stdSimplex ℝ (Fin 4), X)]
  [BorelSpace C(stdSimplex ℝ (Fin 4), X)]

/-- **The volume of the straightened image of a smeared simplex.** Let `σ` be a singular simplex of
hyperbolic 3-space whose vertices lie on the rays of the forms `x k`, and let `f` be the volume of
the straightened image of the singular simplices of a hyperbolic manifold, under a map that lifts to
the map `F` of hyperbolic space.  Then the integral of the proofs is the negative of the integral of
`f` over the smeared chain of `σ`, up to the normalisation of the Haar measure. -/
theorem averageVolume_eq {S : CompleteStructure X} (hS : S.IsOriented) {D : Set UpperHalfSpace}
    (hD : IsFundamentalDomain S.Γ D) {σ : C(stdSimplex ℝ (Fin 4), UpperHalfSpace)}
    {x : Fin 4 → Fin 4 → ℝ} (hx : ∀ k, x k ∈ timelike)
    (hσ : ∀ k, toOther (σ (stdSimplex.vertex k)) = rayPoint (x k))
    (F : Canon.UpperHalfSpace3 → Canon.UpperHalfSpace3) {f : C(stdSimplex ℝ (Fin 4), X) → ℝ}
    (hf : AEStronglyMeasurable f (smear hS hD σ))
    (h : ∀ g, f (isometricCopy S σ g) = signedVolume fun k =>
      hyperboloidPoint (toOther.symm (F (toOther (g • σ (stdSimplex.vertex k)))))) :
    volume.real (closedBall basePoint 1) * averageVolume F (toOther '' D) x =
      -((haar : Measure SL(2, ℂ)).real smallMotions * ∫ τ, f τ ∂smear hS hD σ) := by
  have := Hyperbolic.FrameFlow.secondCountableTopology_G
  have := Hyperbolic.FrameFlow.locallyCompactSpace_G
  have hc : Continuous (isometricCopy S σ) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous fun y : SL(2, ℂ) × stdSimplex ℝ (Fin 4) => (y.1, σ y.2) := by fun_prop
    have h2 := @Continuous.comp _ _ _ _ _ _ _ _ UpperHalfSpace.continuous_sl_smul h1
    simp only [Function.comp_def] at h2
    exact S.homeomorph.symm.continuous.comp (continuous_quotient_mk'.comp h2)
  have hw : {g : SL(2, ℂ) | g • (default : Canon.UpperHalfSpace3) ∈ toOther '' D} =
      {g | g • basePoint ∈ D} := by
    ext g
    show g • (default : Canon.UpperHalfSpace3) ∈ toOther '' D ↔ g • basePoint ∈ D
    rw [show (default : Canon.UpperHalfSpace3) = toOther basePoint from rfl, ← toOther_smul,
      toOther.injective.mem_set_image]
  have hg (g : SL(2, ℂ)) : f (isometricCopy S σ g) = -imageVolume F x g := by
    rw [h, imageVolume_eq_neg F hx, neg_neg]
    simp only [← hσ, toOther.symm_apply_apply]
  rw [smear, integral_map hc.measurable.aemeasurable hf, averageVolume, hw, isometryMeasure,
    haarMeasure_unique (haar : Measure SL(2, ℂ)) smallMotions]
  simp only [hg, integral_neg, restrict_smul, integral_smul_measure, smul_eq_mul, measureReal_def,
    Measure.smul_apply, haarMeasure_self, mul_one]
  ring

end Published3.Links.Smearing

end
