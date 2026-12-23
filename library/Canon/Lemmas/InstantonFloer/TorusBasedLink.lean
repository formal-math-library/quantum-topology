import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Lemmas.InstantonFloer.TorusArc
import Canon.Lemmas.InstantonFloer.TorusManifold

/-!
# A coordinate circle of the flat three-torus as a based link

The circle of the points `(t, 0, 0)` of `ℝ³ / ℤ³`, with the origin as basepoint and the second
coordinate vector as normal vector.  Its tangent vectors are the multiples of the first coordinate
vector.
-/

namespace InstantonFloer.TorusAxis

open Set Topology
open scoped Manifold Real
open Manifold (FlatTorus)

/-- The circle of the points `(t, 0, 0)` of the flat three-torus, with the origin as basepoint and
the second coordinate vector as normal vector. -/
noncomputable def basedLink : BasedLink where
  toOrientedThreeManifold := manifold
  link := range (circle 0 0)
  isSmoothLink := ⟨1, fun _ => circle 0 0, fun _ => isSmoothEmbedding_circle 0 0,
    fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _⟩
  basepoint := FlatTorus.proj 0
  basepoint_mem := proj_mem_range_circle 0 0
  normal := (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))
  isNormal := notMem_span_circle 0 _ _ (Or.inl (by simp))

instance : PreconnectedSpace basedLink.link :=
  Subtype.preconnectedSpace (isPreconnected_range
    (isSmoothEmbedding_circle 0 0).isEmbedding.continuous)

instance : Nontrivial basedLink.link :=
  have : Nontrivial Circle := ⟨-1, 1, Circle.neg_ne_self 1⟩
  (rangeFactorization_injective.2 (isSmoothEmbedding_circle 0 0).isEmbedding.injective).nontrivial

/-- Every multiple of the first coordinate vector is the velocity of a curve in the circle. -/
theorem exists_curve_circle {q : FlatTorus 3} (hq : q ∈ range (circle 0 0)) (a : ℝ) :
    ∃ γ : ℝ → FlatTorus 3, γ 0 = q ∧ range γ ⊆ range (circle 0 0) ∧
      HasMFDerivAt 𝓘(ℝ) (𝓡 3) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight
        (a • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) := by
  have h : range (circle 0 0) = range (curve 0 0) := by
    rw [circle, Manifold.range_circleDescent (periodic_curve 0 0)]
  obtain ⟨t₀, rfl⟩ := h.subset hq
  refine ⟨fun t => FlatTorus.proj (line 0 0 t₀ + t • a • EuclideanSpace.single 0 1),
    by simp [curve], range_subset_iff.2 fun t => h.symm.subset ⟨t₀ + 2 * π * (t * a), ?_⟩,
    hasMFDerivAt_proj_comp ?_⟩
  · have hπ : (2 * π) ≠ 0 := by positivity
    simp only [curve, line, add_div, mul_div_cancel_left₀ _ hπ, add_smul, smul_smul, add_assoc]
  · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add (line 0 0 t₀)

/-- The velocity of a curve in the circle is a multiple of the first coordinate vector. -/
theorem eq_smul_of_hasMFDerivAt {γ : ℝ → FlatTorus 3} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : range γ ⊆ range (circle 0 0))
    (hd : HasMFDerivAt 𝓘(ℝ) (𝓡 3) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    w = w 0 • EuclideanSpace.single 0 1 := by
  have hγ' : γ '' Ici 0 ⊆ range (curve 0 0) :=
    (image_subset_range _ _).trans (by rwa [circle, Manifold.range_circleDescent
      (periodic_curve 0 0)] at hγ)
  ext i
  by_cases hi : i = 0
  · subst hi
    simp
  · simpa [hi] using tangent_apply_eq_zero hγ' hd.hasMFDerivWithinAt hi

end InstantonFloer.TorusAxis
