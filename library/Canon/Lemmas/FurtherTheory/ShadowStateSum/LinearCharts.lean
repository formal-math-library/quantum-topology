/-
Kinds of points of polyhedra that a linear map takes to a model.
-/
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Lemmas.Topology.PiecewiseLinear.SimpleModels

/-!
# Linear charts

A point of a polyhedron has the kind of a model when a linear map takes a polyhedral neighbourhood
of it injectively onto the model: the inverse is piecewise linear.

## Main results

* `FurtherTheory.isPLPointOfKind_of_linear`: the kind of such a point.
* `FurtherTheory.isPLPointOfKind_of_halfSpaces`: the same for a neighbourhood that is cut out of a
  complex by half spaces.
-/

open Set Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {x : E}

/-- **The kind of a point with a linear chart.** -/
theorem isPLPointOfKind_of_linear {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (Φ : E →ₗ[ℝ] (Fin 3 → ℝ)) (hΦ : InjOn Φ K.space) (hx : x ∈ K.space) (h0 : Φ x = 0)
    (hKX : K.space ⊆ X) (hn : K.space ∈ 𝓝[X] x) : IsPLPointOfKind X (Φ '' K.space) x := by
  classical
  have hl := hΦ.leftInvOn_invFunOn
  have hi : Function.invFunOn Φ K.space '' (Φ '' K.space) = K.space :=
    hΦ.invFunOn_image subset_rfl
  refine ⟨Function.invFunOn Φ K.space, isPLEmbeddingOn_of_cells (K.imageOfInjOn Φ hΦ)
    (finite_faces_imageOfInjOn _ _ _ hK) (space_imageOfInjOn _ _ _) ?_ ?_, h0 ▸ hl hx,
    hi.trans_subset hKX, hi.symm ▸ hn⟩
  · exact fun y hy z hz e => Function.invFunOn_injOn_image Φ K.space hy hz e
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨g, hg⟩ := (convex_convexHull ℝ (s : Set E)).exists_affineMap_leftInverse_of_injOn Φ
      (hΦ.mono (K.convexHull_subset_space hs))
    refine ⟨g, fun y hy => ?_⟩
    rw [Finset.coe_image, ← Φ.image_convexHull] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hl (K.convexHull_subset_space hs hz), hg z hz]

/-- **The kind of an inner point** of finitely many half spaces whose part of a complex has a linear
chart. -/
theorem isPLPointOfKind_of_halfSpaces [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (L : List (E →ₗ[ℝ] ℝ)) {m : Set (Fin 3 → ℝ)} (Φ : E →ₗ[ℝ] (Fin 3 → ℝ))
    (hΦ : BijOn Φ {z ∈ K.space | ∀ ℓ ∈ L, 0 ≤ ℓ z} m) (hx : x ∈ K.space) (h0 : Φ x = 0)
    (hn : ∀ ℓ ∈ L, 0 < ℓ x) : IsPLPointOfKind K.space m x := by
  obtain ⟨T, hT, hsp, -⟩ := exists_space_eq_inter_halfSpaces K hK
    (L.finite_toSet.image LinearMap.toAffineMap) finite_empty
  have e : T.space = {z ∈ K.space | ∀ ℓ ∈ L, 0 ≤ ℓ z} := by
    rw [hsp]
    ext z
    simp
  rw [← e] at hΦ
  rw [← hΦ.image_eq]
  have hxT : T.space ∈ 𝓝[K.space] x := by
    rw [e]
    refine Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ?_)
    exact (Filter.eventually_all_finite L.finite_toSet).2 fun ℓ hℓ =>
      (continuous_const.continuousAt.eventually_lt
        ℓ.continuous_of_finiteDimensional.continuousAt (hn ℓ hℓ)).mono fun _ h => h.le
  exact isPLPointOfKind_of_linear hT Φ hΦ.injOn (mem_of_mem_nhdsWithin hx hxT) h0
    (e ▸ sep_subset _ _) hxT

end FurtherTheory
