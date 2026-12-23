/-
The mirror map with conjugated coefficients is the reflection of the skein algebra.
-/
import Canon.Lemmas.Skein.MirrorConj
import Canon.Published2.SkeinAlgebra.Reflection

/-!
# The mirror map of a skein algebra with conjugated coefficients

At a complex root `A` of absolute value one the proofs use the mirror map of the skein algebra
followed by the conjugation of the coefficients.  This is the official reflection for the complex
conjugation.

* `Published2.Links.QuantumRep.mirrorConj_eq_reflection`: the two maps are equal.
-/

open Skein
open scoped Manifold ContDiff

namespace Published2.Links.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The reflection sends the class of a framed link to that of its mirror image. -/
theorem reflection_mk (o : Manifold.Orientation I S) {R : Type*} [CommRing R] {A : Rˣ}
    (σ : R →+* R) (hσ : σ ((A⁻¹ : Rˣ) : R) = A) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    SkeinAlgebra.reflection o σ hσ (SkeinModule.mk (thickenedOrientation o) R A L) =
      SkeinModule.mk (thickenedOrientation o) R A (L.map heightMirror) := by
  refine Eq.trans (congrArg (Submodule.mapQ _ _ _ (SkeinModule.skeinSubmodule_neg_le_comap_mapRange
    (thickenedOrientation o) σ hσ)) (SkeinModule.map_mk contMDiff_heightMirror
      injective_heightMirror (preserves_heightMirror o) L)) ?_
  exact (Submodule.mapQ_apply _ _ _ _).trans
    (congrArg Submodule.Quotient.mk (SkeinModule.mapRange_single_one _ _))

/-- **The mirror map.** The map `QuantumRep.mirrorConj` of the proofs is the official reflection of
the skein algebra, for the complex conjugation as change of coefficients. -/
theorem mirrorConj_eq_reflection (o : Manifold.Orientation I S) {A : ℂˣ}
    (hc : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) :
    QuantumRep.mirrorConj o hc = SkeinAlgebra.reflection o (starRingEnd ℂ)
      (by rw [← hc, starRingEnd_self_apply]) := by
  refine LinearMap.ext fun x => ?_
  induction x using SkeinModule.induction_on with
  | hmk L =>
    exact (QuantumRep.mirrorConj_mk o hc (SkeinAlgebra.coe_map_heightMirror o L)).trans
      (reflection_mk o _ _ L).symm
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smulₛₗ, map_smulₛₗ, hx]

end Published2.Links.QuantumRep
