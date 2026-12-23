/-
The product fibration of the 2-sphere and the circle, and its solid tori over round discs.
-/
import Canon.Lemmas.Manifold.PointTubularMaps
import Canon.Lemmas.Manifold3.SeifertSphereCircle

/-!
# The product fibration of `S² × S¹`

The product of the 2-sphere and the circle is fibred by the circles `{x} × S¹`, and no fibre is
exceptional. Stereographic projection gives a closed disc around each point `x` of the 2-sphere,
over which there is a trivially fibred solid torus with core `{x} × S¹`.

* `FurtherNotions.SphereCircle.fibration`: the product fibration.
* `FurtherNotions.SphereCircle.tubeMap x`: the solid torus over the disc around `x`, with the facts
  that make it a fibred neighbourhood of its core.
-/

open Set Metric Topology
open scoped Manifold

namespace FurtherNotions.SphereCircle

open Manifold3

/-- The 2-sphere. -/
abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- The inverse of stereographic projection from `-x`, from the plane into the 2-sphere. It sends
`0` to `x`. -/
noncomputable def planeMap (x : S2) (z : ℂ) : S2 :=
  (stereographic' 2 (-x)).symm (Complex.orthonormalBasisOneI.repr z)

/-- The plane is embedded as an open subset of the 2-sphere. -/
theorem isOpenEmbedding_planeMap (x : S2) : IsOpenEmbedding (planeMap x) :=
  ((stereographic' 2 (-x)).symm.isOpenEmbedding (stereographic'_target _)).comp
    Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding

/-- The origin is sent to `x`. -/
theorem planeMap_zero (x : S2) : planeMap x 0 = x := by
  have h := (stereographic' 2 (-x)).left_inv (x := x) (by
    rw [stereographic'_source]
    exact fun h => ne_neg_of_mem_unit_sphere ℝ x h)
  rwa [Manifold.PointTubularMaps.stereographic'_neg_self x,
    ← map_zero Complex.orthonormalBasisOneI.repr] at h

/-- The unit disc around `x` is a neighbourhood of `x`. -/
theorem image_ball_mem_nhds (x : S2) : planeMap x '' ball 0 1 ∈ 𝓝 x := by
  have h := (isOpenEmbedding_planeMap x).isOpenMap.image_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)
  rwa [planeMap_zero] at h

/-- Each point of the 2-sphere has a neighbourhood that is an embedded closed disc. -/
theorem hasDiscNhds : HasDiscNhds S2 := fun x =>
  ⟨fun z => planeMap x z, (isOpenEmbedding_planeMap x).isEmbedding.comp .subtypeVal,
    Filter.mem_of_superset (image_ball_mem_nhds x) (image_subset_iff.2 fun z hz =>
      ⟨⟨z, ball_subset_closedBall hz⟩, rfl⟩)⟩

/-- The product fibration of `S² × S¹`, by the circles `{x} × S¹`. -/
noncomputable def fibration : SeifertFibration (S2 × Circle) :=
  .prodCircle hasDiscNhds
    (nonempty_seifertFibration_circle_prod_sphere.some.isOrientableManifold.of_homeomorph
      (Homeomorph.prodComm _ _))

/-- Two points lie on one fibre when they have the same first coordinate. -/
theorem fibres_iff {a b : S2 × Circle} : fibration.fibres a b ↔ a.1 = b.1 := Iff.rfl

/-- The solid torus over the closed disc around `x`. -/
noncomputable def tubeMap (x : S2) (a : closedBall (0 : ℂ) 1 × Circle) : S2 × Circle :=
  (planeMap x a.1, a.2)

/-- The solid torus is embedded. -/
theorem isClosedEmbedding_tubeMap (x : S2) : IsClosedEmbedding (tubeMap x) := by
  have h : Continuous (tubeMap x) :=
    ((isOpenEmbedding_planeMap x).continuous.comp (by fun_prop)).prodMk continuous_snd
  refine h.isClosedEmbedding fun a b hab => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
  exact Prod.ext (Subtype.ext ((isOpenEmbedding_planeMap x).injective h1)) h2

/-- The solid torus is trivially fibred. -/
theorem comap_tubeMap (x : S2) :
    Setoid.comap (tubeMap x) fibration.fibres = fibredSolidTorus 0 1 := by
  ext a b
  constructor
  · intro h
    have h1 : (a.1 : ℂ) = b.1 := (isOpenEmbedding_planeMap x).injective h
    exact ⟨b.2 / a.2, by simp [h1], by simp⟩
  · rintro ⟨θ, h1, -⟩
    exact congrArg (planeMap x) (by simpa using h1.symm)

/-- The solid torus is a union of fibres. -/
theorem mem_range_tubeMap_of_rel (x : S2) (a b : S2 × Circle) (h : fibration.fibres a b)
    (ha : a ∈ range (tubeMap x)) : b ∈ range (tubeMap x) := by
  obtain ⟨c, rfl⟩ := ha
  exact ⟨(c.1, b.2), Prod.ext h rfl⟩

/-- The solid torus is a neighbourhood of its core. -/
theorem range_tubeMap_mem_nhdsSet (x : S2) :
    range (tubeMap x) ∈ 𝓝ˢ (tubeMap x '' {a | (a.1 : ℂ) = 0}) := by
  refine mem_nhdsSet_iff_forall.2 ?_
  rintro _ ⟨a, ha, rfl⟩
  have h : planeMap x '' ball 0 1 ∈ 𝓝 (tubeMap x a).1 := by
    rw [show (tubeMap x a).1 = x from (congrArg (planeMap x) ha).trans (planeMap_zero x)]
    exact image_ball_mem_nhds x
  refine Filter.mem_of_superset (prod_mem_nhds h Filter.univ_mem) ?_
  rintro ⟨_, w⟩ ⟨⟨z, hz, rfl⟩, -⟩
  exact ⟨(⟨z, ball_subset_closedBall hz⟩, w), rfl⟩

end FurtherNotions.SphereCircle
