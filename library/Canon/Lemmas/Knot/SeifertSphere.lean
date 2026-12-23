/-
Seifert surfaces in Euclidean 3-space give Seifert surfaces in the 3-sphere.
-/
import Canon.Knot.Seifert
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.HandleSurface
import Canon.Lemmas.Knot.StereographicEquivalence

/-!
# From `ℝ³` to the 3-sphere

The inverse stereographic projection `Knot.stereoInv` embeds `ℝ³` in the 3-sphere as the
complement of the pole.  Its inverse, the stereographic projection, is a chart of the smooth
structure of the 3-sphere, so every chart of `ℝ³` gives a chart of the 3-sphere, and a subset of
`ℝ³` which is a smooth surface near a point has an image which is a smooth surface near the image
point.  Hence the image of a Seifert surface of a knot `K` of `ℝ³` is a Seifert surface of the
knot `K.toSphere` of the 3-sphere, of the same genus.

## Main results

* `Knot.stereoChart`, `Knot.stereoChart_mem_maximalAtlas`: the stereographic projection as a
  chart of the 3-sphere.
* `Knot.exists_chart_stereoInv_image`, `Knot.exists_chart_stereoInv_image_and`: transport of a
  flattening chart for one set, and for a pair of sets.
* `Knot.IsSeifertSurface.toSphere`: the image of a Seifert surface is a Seifert surface.
* `Knot.genus_toSphere_le`: the genus does not increase from `ℝ³` to the 3-sphere.
* `Knot.isSeifertSurface_unknot_handleSurface`,
  `Knot.isSeifertSurface_unknot_toSphere_handleSurface`: the unknot, in `ℝ³` and in the 3-sphere,
  has a Seifert surface of genus one.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

/-- The stereographic projection of the 3-sphere from the pole `(0, 0, 0, 1)`, as a partial
homeomorphism from the 3-sphere to `ℝ³`: it is defined off the pole, onto `ℝ³`, and its inverse
is `stereoInv`. -/
def stereoChart :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (EuclideanSpace ℝ (Fin 3)) where
  toFun y := stereoProj (y : EuclideanSpace ℝ (Fin 4))
  invFun := stereoInv
  source := {y | (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' x _ := stereoInv_apply_three_ne_one x
  left_inv' y hy := Subtype.ext (stereoInv_stereoProj (by simp) hy)
  right_inv' x _ := stereoProj_stereoInv x
  open_source := isOpen_ne_fun
    ((EuclideanSpace.proj (3 : Fin 4)).continuous.comp continuous_subtype_val) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := fun y hy =>
    ((differentiableAt_stereoProj hy).continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := continuous_stereoInv.continuousOn

/-- The stereographic chart undoes the inverse stereographic projection. -/
@[simp] theorem stereoChart_stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
    stereoChart (stereoInv x) = x :=
  stereoProj_stereoInv x

/-- The inverse of the stereographic chart is the inverse stereographic projection. -/
@[simp] theorem stereoChart_symm_apply (x : EuclideanSpace ℝ (Fin 3)) :
    stereoChart.symm x = stereoInv x := rfl

/-- The stereographic chart is defined off the pole. -/
theorem stereoChart_source :
    stereoChart.source = {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1} := rfl

/-- The stereographic chart is onto `ℝ³`. -/
@[simp] theorem stereoChart_target : stereoChart.target = Set.univ := rfl

/-- The inverse stereographic projection takes its values in the domain of the stereographic
chart. -/
theorem stereoInv_mem_stereoChart_source (x : EuclideanSpace ℝ (Fin 3)) :
    stereoInv x ∈ stereoChart.source :=
  stereoInv_apply_three_ne_one x

/-- The stereographic projection is a chart of the smooth structure of the 3-sphere. -/
theorem stereoChart_mem_maximalAtlas :
    stereoChart ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 3) ∞ stereoProj
        {y : EuclideanSpace ℝ (Fin 4) | y 3 ≠ 1} :=
      contDiffOn_stereoProj.contMDiffOn
    exact h1.comp (contMDiff_coe_sphere (n := 3) (m := ∞)).contMDiffOn fun y hy => hy
  · exact contMDiff_stereoInv.contMDiffOn

/-- A chart of the smooth structure of `ℝ³`, read through the stereographic projection, is a
chart of the smooth structure of the 3-sphere. -/
theorem stereoChart_trans_mem_maximalAtlas
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))) :
    stereoChart.trans φ ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas hφ).comp
      ((contMDiffOn_of_mem_maximalAtlas stereoChart_mem_maximalAtlas).mono fun y hy => hy.1)
      fun y hy => hy.2
  · exact contMDiff_stereoInv.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun y hy => hy.1)

/-- The range of a chart of `ℝ³` read through the stereographic projection is the range of the
chart. -/
theorem stereoChart_trans_target
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    (stereoChart.trans φ).target = φ.target := by
  rw [OpenPartialHomeomorph.trans_target, stereoChart_target, Set.preimage_univ, Set.inter_univ]

/-- A chart of `ℝ³` read through the stereographic projection does to the image of a set under
the inverse stereographic projection what the chart does to the set. -/
theorem stereoChart_trans_image
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (F : Set (EuclideanSpace ℝ (Fin 3))) :
    stereoChart.trans φ '' ((stereoChart.trans φ).source ∩ stereoInv '' F) =
      φ '' (φ.source ∩ F) := by
  ext y
  constructor
  · rintro ⟨_, ⟨hs, ⟨x, hx, rfl⟩⟩, rfl⟩
    have hxs : stereoChart (stereoInv x) ∈ φ.source := hs.2
    rw [stereoChart_stereoInv] at hxs
    refine ⟨x, ⟨hxs, hx⟩, ?_⟩
    change φ x = φ (stereoChart (stereoInv x))
    rw [stereoChart_stereoInv]
  · rintro ⟨x, ⟨hxs, hxF⟩, rfl⟩
    refine ⟨stereoInv x, ⟨⟨stereoInv_mem_stereoChart_source x, ?_⟩, x, hxF, rfl⟩, ?_⟩
    · change stereoChart (stereoInv x) ∈ φ.source
      rw [stereoChart_stereoInv]
      exact hxs
    · change φ (stereoChart (stereoInv x)) = φ x
      rw [stereoChart_stereoInv]

/-- **From `ℝ³` to the 3-sphere, one set.**  If near `p` some chart of the smooth structure of
`ℝ³` carries the set `F` onto the model set `T`, then near the image of `p` under the inverse
stereographic projection some chart of the smooth structure of the 3-sphere carries the image of
`F` onto `T`. -/
theorem exists_chart_stereoInv_image {F T : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)}
    (h : ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ T) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      stereoInv p ∈ φ.source ∧ φ '' (φ.source ∩ stereoInv '' F) = φ.target ∩ T := by
  obtain ⟨φ, hφ, hp, hF⟩ := h
  refine ⟨stereoChart.trans φ, stereoChart_trans_mem_maximalAtlas hφ,
    ⟨stereoInv_mem_stereoChart_source p, ?_⟩, ?_⟩
  · change stereoChart (stereoInv p) ∈ φ.source
    rw [stereoChart_stereoInv]
    exact hp
  · rw [stereoChart_trans_image, stereoChart_trans_target, hF]

/-- **From `ℝ³` to the 3-sphere, two sets.**  If near `p` some chart of the smooth structure of
`ℝ³` carries the sets `F` and `C` onto the model sets `T` and `T'`, then near the image of `p`
under the inverse stereographic projection some chart of the smooth structure of the 3-sphere
carries the images of `F` and `C` onto `T` and `T'`. -/
theorem exists_chart_stereoInv_image_and {F C T T' : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)}
    (h : ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ T ∧ φ '' (φ.source ∩ C) = φ.target ∩ T') :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      stereoInv p ∈ φ.source ∧ φ '' (φ.source ∩ stereoInv '' F) = φ.target ∩ T ∧
        φ '' (φ.source ∩ stereoInv '' C) = φ.target ∩ T' := by
  obtain ⟨φ, hφ, hp, hF, hC⟩ := h
  refine ⟨stereoChart.trans φ, stereoChart_trans_mem_maximalAtlas hφ,
    ⟨stereoInv_mem_stereoChart_source p, ?_⟩, ?_, ?_⟩
  · change stereoChart (stereoInv p) ∈ φ.source
    rw [stereoChart_stereoInv]
    exact hp
  · rw [stereoChart_trans_image, stereoChart_trans_target, hF]
  · rw [stereoChart_trans_image, stereoChart_trans_target, hC]

/-- The image under the inverse stereographic projection of a smooth surface without boundary of
`ℝ³` is a smooth surface without boundary of the 3-sphere. -/
theorem IsSurfaceAt.stereoInv_image {F : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (h : IsSurfaceAt F p) :
    IsSurfaceAt (stereoInv '' F) (stereoInv p) :=
  exists_chart_stereoInv_image h

/-- The image under the inverse stereographic projection of a smooth surface of `ℝ³` with
boundary curve `C` is a smooth surface of the 3-sphere with boundary curve the image of `C`. -/
theorem IsSurfaceWithEdgeAt.stereoInv_image {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (h : IsSurfaceWithEdgeAt F C p) :
    IsSurfaceWithEdgeAt (stereoInv '' F) (stereoInv '' C) (stereoInv p) :=
  exists_chart_stereoInv_image_and h

/-- A subset of `ℝ³` and its image under the inverse stereographic projection are homeomorphic,
so they have the same topological type. -/
theorem isOfType_stereoInv_image {F : Set (EuclideanSpace ℝ (Fin 3))} {g n p : ℕ}
    (h : Surface.IsOfType F g n p) : Surface.IsOfType ↥(stereoInv '' F) g n p :=
  h.of_homeomorph (isOpenEmbedding_stereoInv.isEmbedding.homeomorphImage F)

/-- **From `ℝ³` to the 3-sphere.**  The image under the inverse stereographic projection of a
Seifert surface of a knot `K` of `ℝ³` is a Seifert surface of the knot `K.toSphere` of the
3-sphere. -/
theorem IsSeifertSurface.toSphere {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (h : IsSeifertSurface K F) :
    IsSeifertSurface K.toSphere (stereoInv '' F) := by
  obtain ⟨⟨g, hg⟩, h2, h3⟩ := h
  refine ⟨⟨g, isOfType_stereoInv_image hg⟩, ?_, ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hxK⟩
    refine (h2 x ⟨hx, fun hK => hxK ?_⟩).stereoInv_image
    rw [Link.carrier_toSphere]
    exact ⟨x, hK, rfl⟩
  · rw [Link.carrier_toSphere]
    rintro _ ⟨x, hx, rfl⟩
    exact (h3 x hx).stereoInv_image

/-- The genus of a knot of `ℝ³` with a Seifert surface does not increase when the knot is seen in
the 3-sphere. -/
theorem genus_toSphere_le {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (h : IsSeifertSurface K F) :
    genus K.toSphere ≤ genus K := by
  obtain ⟨F', hF', hg⟩ := exists_isSeifertSurface_genus h
  exact genus_le hF'.toSphere (isOfType_stereoInv_image hg)

/-- **The unknot bounds a torus with one hole.**  The part `z ≤ 0` of the torus `handleFun = 0`
is a Seifert surface of the unknot of `ℝ³`; it has genus one by `isOfType_handleSurface`. -/
theorem isSeifertSurface_unknot_handleSurface : IsSeifertSurface Knot.unknot handleSurface := by
  refine IsSeifertSurface.of_isOfType isOfType_handleSurface ?_ ?_
  · rintro p ⟨⟨hp, hz⟩, hpK⟩
    exact exists_chart_handleSurface_of_neg hp
      (lt_of_le_of_ne hz fun h => hpK (mem_carrier_unknot_iff_handleFun.2 ⟨hp, h⟩))
  · exact fun p hp => exists_chart_handleSurface_of_mem_unknot hp

/-- The unknot of the 3-sphere bounds a torus with one hole: the image of `handleSurface` under
the inverse stereographic projection is a Seifert surface of it. -/
theorem isSeifertSurface_unknot_toSphere_handleSurface :
    IsSeifertSurface Knot.unknot.toSphere (stereoInv '' handleSurface) :=
  isSeifertSurface_unknot_handleSurface.toSphere

/-- The Seifert surface `stereoInv '' handleSurface` of the unknot of the 3-sphere has genus
one. -/
theorem isOfType_stereoInv_image_handleSurface :
    Surface.IsOfType ↥(stereoInv '' handleSurface) 1 1 0 :=
  isOfType_stereoInv_image isOfType_handleSurface

end Knot
