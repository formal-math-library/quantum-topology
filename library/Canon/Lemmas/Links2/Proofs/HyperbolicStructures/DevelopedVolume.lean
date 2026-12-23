/-
The volume of a hyperbolic structure that need not be complete, in the proofs and officially.
-/
import Canon.Lemmas.Links2.DevelopedVolume.FundamentalSet
import Canon.Lemmas.Links2.Proofs.FlatForm.HalfSpace
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.DevelopingPair
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain
import Canon.Other.Proofs.Manifold.Hyperbolic.DeformedVolume

/-!
# The volume of an incomplete hyperbolic structure

In the proofs a hyperbolic structure on the orbit space of a group `Δ` of isometries of hyperbolic
3-space has the volume `v` if for one set that meets every orbit of `Δ` once the integral over
hyperbolic space of the number of points of the set that develop to a point is `v`.  The official
volume is a supremum over the sets that meet every orbit at most once.  The two notions agree.

## Main results

* `Published2.Links.HyperbolicStructures.hasDevelopedVolume_toOther_iff`: the volumes of an official
  structure.
* `Published2.Links.HyperbolicStructures.hasDevelopedVolume_iff`: those of a structure of the
  proofs.
-/

open Hyperbolic (UpperHalfSpace CompleteStructure DevelopingPair otherGroup otherGroupEquiv
  otherGroupEquiv_smul)
open MeasureTheory Published2.DevelopedVolume Set
open scoped ENNReal

namespace Published2.Links.HyperbolicStructures

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The integral of the number of points of a set that develop to a point does not depend on the
model of hyperbolic 3-space. -/
theorem lintegral_encard_toOther (P : DevelopingPair S.homeomorph) (s : Set Canon.UpperHalfSpace3) :
    ∫⁻ y, ((s ∩ (toOther S P).developingMap ⁻¹' {y}).encard : ℝ≥0∞)
        ∂Canon.UpperHalfSpace3.hyperbolicMeasure =
      ∫⁻ x, ((UpperHalfSpace.toOther ⁻¹' s ∩ P.dev ⁻¹' {x}).encard : ℝ≥0∞) := by
  rw [← FlatForm.measurePreserving_toOther.lintegral_comp_emb
    UpperHalfSpace.toOther.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun x => ?_
  rw [← UpperHalfSpace.toOther.injective.encard_image]
  congr 2
  ext q
  obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
  simp [toOther]

/-- An official structure has the volume `v` in the sense of the proofs exactly when `v` is its
official volume. -/
theorem hasDevelopedVolume_toOther_iff (P : DevelopingPair S.homeomorph) {v : ℝ} :
    Canon.HasDevelopedVolume (toOther S P) v ↔ 0 ≤ v ∧ developedVolume P = ENNReal.ofReal v := by
  have key {s : Set Canon.UpperHalfSpace3} (hs : MeasurableSet s)
      (h : ∀ q, ∃! δ : otherGroup S.Γ, δ • q ∈ s) :
      ∫⁻ y, ((s ∩ (toOther S P).developingMap ⁻¹' {y}).encard : ℝ≥0∞)
        ∂Canon.UpperHalfSpace3.hyperbolicMeasure = developedVolume P := by
    rw [lintegral_encard_toOther, developedVolume_eq_of_existsUnique P]
    · rw [← BorelSpace.measurable_eq]
      exact UpperHalfSpace.toOther.continuous.measurable hs
    · intro p
      refine ((otherGroupEquiv S.Γ).toEquiv.existsUnique_congr fun {γ} => ?_).2
        (h (UpperHalfSpace.toOther p))
      exact iff_of_eq (congrArg (· ∈ s) (otherGroupEquiv_smul γ p).symm)
  refine and_congr_right fun _ => ⟨?_, fun hv => ?_⟩
  · rintro ⟨s, hs, h, hv⟩
    exact (key hs h).symm.trans hv
  · obtain ⟨s, hs, h⟩ := (toOther S P).isUniformizingGroup.exists_measurableSet_existsUnique
    exact ⟨s, hs, h, (key hs h).trans hv⟩

/-- **The volume of a hyperbolic structure.**  A structure of the proofs has the volume `v` exactly
when `v` is its official volume; it has no volume if the official volume is infinite. -/
theorem hasDevelopedVolume_iff (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)) {v : ℝ} :
    Canon.HasDevelopedVolume D v ↔
      0 ≤ v ∧ developedVolume (DevelopingPair.ofOther S D) = ENNReal.ofReal v := by
  rw [← hasDevelopedVolume_toOther_iff]
  exact iff_of_eq (congrArg (Canon.HasDevelopedVolume · v)
    ((developingPairEquiv S).apply_symm_apply D).symm)

end Published2.Links.HyperbolicStructures
