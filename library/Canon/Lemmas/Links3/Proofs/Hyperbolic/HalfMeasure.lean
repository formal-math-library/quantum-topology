/-
The invariant measure on the coordinate half-space is the official hyperbolic volume.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HalfMeasure

/-!
# The hyperbolic volume in the coordinates of Euclidean space

`Canon.halfMeasure` is the measure `dx dy dt / t³` on Euclidean three-space, zero outside the upper
half-space.  The official `Hyperbolic.UpperHalfSpace.hyperbolicVolume` is a measure on the space of
points `(z, t)` with `t > 0`.  The first is the image of the second under the coordinates
`(z, t) ↦ (re z, im z, t)`.

## Main results

* `Published3.Links.map_hyperbolicVolume_eq_halfMeasure`: the equality of the two measures.
* `Published3.Links.halfMeasure_image`: the measure of a set of points of hyperbolic space.
-/

open MeasureTheory Set

noncomputable section

namespace Published3.Links

/-- The coordinates `(re z, im z, t)` of a point of hyperbolic space. -/
def halfSpaceCoord (p : Hyperbolic.UpperHalfSpace) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.z.re, p.z.im, p.t]

/-- The points `(z, t)` with `t > 0` form a measurable subset of `ℂ × ℝ`. -/
theorem measurableEmbedding_coordPair :
    MeasurableEmbedding fun p : Hyperbolic.UpperHalfSpace => (p.z, p.t) :=
  MeasurableEmbedding.subtype_coe (isOpen_lt continuous_const continuous_snd).measurableSet

/-- The coordinates embed hyperbolic space measurably into Euclidean three-space. -/
theorem measurableEmbedding_halfSpaceCoord : MeasurableEmbedding halfSpaceCoord := by
  obtain ⟨ψ, -, hψ⟩ := Hyperbolic.UpperHalfSpace.exists_measurePreserving_euclidean
  have h := ψ.measurableEmbedding.comp measurableEmbedding_coordPair
  rwa [show halfSpaceCoord = ψ ∘ fun p : Hyperbolic.UpperHalfSpace => (p.z, p.t) from
    funext fun p => (hψ p.z p.t).symm]

/-- **The invariant measure in coordinates is the official hyperbolic volume**, carried to
Euclidean three-space by the coordinates `(z, t) ↦ (re z, im z, t)`. -/
theorem map_hyperbolicVolume_eq_halfMeasure :
    Measure.map halfSpaceCoord Hyperbolic.UpperHalfSpace.hyperbolicVolume = Canon.halfMeasure := by
  obtain ⟨ψ, hψ, hψe⟩ := Hyperbolic.UpperHalfSpace.exists_measurePreserving_euclidean
  have hg := measurableEmbedding_coordPair
  have hc : halfSpaceCoord = ψ ∘ fun p : Hyperbolic.UpperHalfSpace => (p.z, p.t) :=
    funext fun p => (hψe p.z p.t).symm
  have h2 : ∀ q : ℂ × ℝ, (ψ q) 2 = q.2 := fun q => by rw [hψe q.1 q.2]; rfl
  have hr : range (fun p : Hyperbolic.UpperHalfSpace => (p.z, p.t)) =
      ψ ⁻¹' Canon.EquivariantForm.upperHalf := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact lt_of_lt_of_eq p.2 (h2 (p.z, p.t)).symm
    · intro hq
      exact ⟨⟨q, lt_of_lt_of_eq hq (h2 q)⟩, rfl⟩
  rw [hc, ← Measure.map_map ψ.measurable hg.measurable, Hyperbolic.UpperHalfSpace.hyperbolicVolume,
    hg.map_comap, hr]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply ψ.measurable hs, Measure.restrict_apply (ψ.measurable hs),
    ← preimage_inter, Canon.halfMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs,
    withDensity_apply _ (ψ.measurable (hs.inter Canon.isOpen_upperHalf.measurableSet)),
    ← hψ.setLIntegral_comp_preimage_emb ψ.measurableEmbedding]
  exact lintegral_congr fun q => by rw [h2, one_div]

/-- The invariant measure of the coordinates of the points of a set is the official hyperbolic
volume of the set. -/
theorem halfMeasure_image (s : Set Hyperbolic.UpperHalfSpace) :
    Canon.halfMeasure (halfSpaceCoord '' s) = Hyperbolic.UpperHalfSpace.hyperbolicVolume s := by
  rw [← map_hyperbolicVolume_eq_halfMeasure, measurableEmbedding_halfSpaceCoord.map_apply,
    preimage_image_eq _ measurableEmbedding_halfSpaceCoord.injective]

end Published3.Links
