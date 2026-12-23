/-
Unoriented skein triples and the orientation of the manifold.
-/
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Basic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Reversing the orientation reverses the cyclic order of an unoriented skein triple

The reflection `Knot.tetraSwap` of `ℝ³` in the plane `y = z` fixes the vertices `0` and `1` of
the tetrahedron and exchanges the vertices `2` and `3`.  So it keeps the pair of edges `v₀v₁`,
`v₂v₃` and exchanges the other two pairs of opposite edges, and it reverses the orientation.
Hence an unoriented skein triple `(K₂, K₁, K₀)` of a manifold with the reversed orientation is an
unoriented skein triple `(K₂, K₀, K₁)` of the manifold: the cyclic order of the three links
depends on the orientation.

## Main results

* `Knot.reverses_tetraSwap`: the reflection reverses the standard orientation of `ℝ³`.
* `Knot.isUnorientedSkeinTriple_neg_iff`:
  `IsUnorientedSkeinTriple (-o) K₂ K₁ K₀ ↔ IsUnorientedSkeinTriple o K₂ K₀ K₁`.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The reflection of `ℝ³` in the plane `y = z`: the linear isometry `(x, y, z) ↦ (x, z, y)`. -/
def tetraSwap : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 0, p 2, p 1]
  invFun p := !₂[p 0, p 2, p 1]
  map_add' p q := by
    ext k
    fin_cases k <;> simp
  map_smul' c p := by
    ext k
    fin_cases k <;> simp
  left_inv p := by
    ext k
    fin_cases k <;> simp
  right_inv p := by
    ext k
    fin_cases k <;> simp
  norm_map' p := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_eq,
      Fin.sum_univ_three]
    congr 1
    simp
    ring

/-- The reflection `Knot.tetraSwap` in coordinates. -/
theorem tetraSwap_apply (p : EuclideanSpace ℝ (Fin 3)) : tetraSwap p = !₂[p 0, p 2, p 1] := rfl

/-- The reflection `Knot.tetraSwap` is an involution. -/
theorem tetraSwap_tetraSwap (p : EuclideanSpace ℝ (Fin 3)) : tetraSwap (tetraSwap p) = p := by
  ext k
  fin_cases k <;> simp [tetraSwap_apply]

/-- The reflection `Knot.tetraSwap` fixes the vertex `0`. -/
theorem tetraSwap_tetraVertex_zero : tetraSwap (tetraVertex 0) = tetraVertex 0 := by
  ext k
  fin_cases k <;> simp [tetraSwap_apply, tetraVertex]

/-- The reflection `Knot.tetraSwap` fixes the vertex `1`. -/
theorem tetraSwap_tetraVertex_one : tetraSwap (tetraVertex 1) = tetraVertex 1 := by
  ext k
  fin_cases k <;> simp [tetraSwap_apply, tetraVertex]

/-- The reflection `Knot.tetraSwap` takes the vertex `2` to the vertex `3`. -/
theorem tetraSwap_tetraVertex_two : tetraSwap (tetraVertex 2) = tetraVertex 3 := by
  ext k
  fin_cases k <;> simp [tetraSwap_apply, tetraVertex]

/-- The reflection `Knot.tetraSwap` takes the vertex `3` to the vertex `2`. -/
theorem tetraSwap_tetraVertex_three : tetraSwap (tetraVertex 3) = tetraVertex 2 := by
  ext k
  fin_cases k <;> simp [tetraSwap_apply, tetraVertex]

/-- Reflecting a set twice by `Knot.tetraSwap` gives the set back. -/
theorem image_tetraSwap_image_tetraSwap (S : Set (EuclideanSpace ℝ (Fin 3))) :
    tetraSwap '' (tetraSwap '' S) = S := by
  rw [image_image]
  simp [tetraSwap_tetraSwap]

/-- The reflection `Knot.tetraSwap` maps the closed unit ball onto itself. -/
theorem image_tetraSwap_closedBall :
    tetraSwap '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 = closedBall 0 1 := by
  rw [LinearIsometryEquiv.image_closedBall, map_zero]

/-- The reflection `Knot.tetraSwap` maps the standard cube into itself. -/
theorem tetraSwap_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Skein.standardBall) :
    tetraSwap p ∈ Skein.standardBall := by
  intro k
  rw [tetraSwap_apply]
  fin_cases k
  · simpa using hp 0
  · simpa using hp 2
  · simpa using hp 1

/-- The reflection keeps the pair of edges `v₀v₁`, `v₂v₃`. -/
theorem image_tetraSwap_tetraEdgePair : tetraSwap '' tetraEdgePair = tetraEdgePair := by
  rw [tetraEdgePair, image_union, image_segment_linearIsometryEquiv,
    image_segment_linearIsometryEquiv, tetraSwap_tetraVertex_zero, tetraSwap_tetraVertex_one,
    tetraSwap_tetraVertex_two, tetraSwap_tetraVertex_three,
    segment_symm ℝ (tetraVertex 3) (tetraVertex 2)]

/-- The reflection takes the edges `v₀v₃`, `v₁v₂` to the edges `v₀v₂`, `v₃v₁`. -/
theorem image_tetraSwap_image_thirdTurn :
    tetraSwap '' (thirdTurn '' tetraEdgePair) = thirdTurn '' (thirdTurn '' tetraEdgePair) := by
  rw [image_thirdTurn_image_thirdTurn_tetraEdgePair, image_thirdTurn_tetraEdgePair, image_union,
    image_segment_linearIsometryEquiv, image_segment_linearIsometryEquiv,
    tetraSwap_tetraVertex_zero, tetraSwap_tetraVertex_one, tetraSwap_tetraVertex_two,
    tetraSwap_tetraVertex_three, segment_symm ℝ (tetraVertex 1) (tetraVertex 3)]

/-- The reflection takes the edges `v₀v₂`, `v₃v₁` to the edges `v₀v₃`, `v₁v₂`. -/
theorem image_tetraSwap_image_thirdTurn_image_thirdTurn :
    tetraSwap '' (thirdTurn '' (thirdTurn '' tetraEdgePair)) = thirdTurn '' tetraEdgePair := by
  rw [← image_tetraSwap_image_thirdTurn, image_tetraSwap_image_tetraSwap]

/-- The reflection in the plane `y = z` has determinant `-1`. -/
theorem det_tetraSwap :
    LinearMap.det
      (tetraSwap.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (tetraSwap.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      !![1, 0, 0; 0, 0, 1; 0, 1, 0] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [tetraSwap_apply]
  rw [h]
  simp [Matrix.det_fin_three]

/-- The reflection in the plane `y = z` reverses the standard orientation of `ℝ³`. -/
theorem reverses_tetraSwap :
    (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3) tetraSwap := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv
    tetraSwap.toContinuousLinearEquiv
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
  have hmap : Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      tetraSwap.toContinuousLinearEquiv.toLinearEquiv
      (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      -Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp)]
    have : (tetraSwap.toContinuousLinearEquiv.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)) =
        (tetraSwap.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := rfl
    rw [this, det_tetraSwap]
    norm_num
  rw [hmap] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An oriented coordinate ball of the manifold with the reversed orientation, composed with the
reflection of `ℝ³` in the plane `y = z`, is an oriented coordinate ball of the manifold. -/
theorem _root_.Skein.IsOrientedBall.comp_tetraSwap {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Skein.IsOrientedBall (-o) φ) : Skein.IsOrientedBall o (φ ∘ tetraSwap) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have h2' : (-Manifold.Orientation.euclidean 3).Preserves o φ := by
    rw [← Manifold.Orientation.preserves_neg_neg_iff, Manifold.Orientation.neg_neg]
    exact h2
  have hm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ tetraSwap :=
    (tetraSwap.toContinuousLinearEquiv.contDiff (n := ∞)).contMDiff
  refine ⟨h1.comp hm, fun x => ?_, ?_⟩
  · have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (tetraSwap x) :=
      h1.mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        tetraSwap x := hm.mdifferentiableAt (by simp)
    exact (h2' (tetraSwap x)).comp (reverses_tetraSwap x) hd1 hd2
  · intro p hp q hq hpq
    exact tetraSwap.injective
      (h3 (tetraSwap_mem_standardBall hp) (tetraSwap_mem_standardBall hq) hpq)

variable {n₂ n₁ n₀ : ℕ} {o : Manifold.Orientation I M} {K₂ : Link I M n₂} {K₁ : Link I M n₁}
  {K₀ : Link I M n₀}

/-- An unoriented skein triple `(K₂, K₁, K₀)` of the manifold with the reversed orientation is an
unoriented skein triple `(K₂, K₀, K₁)` of the manifold. -/
theorem IsUnorientedSkeinTriple.of_neg (h : IsUnorientedSkeinTriple (-o) K₂ K₁ K₀) :
    IsUnorientedSkeinTriple o K₂ K₀ K₁ := by
  obtain ⟨φ, T₂, T₁, T₀, hφ, i₂, i₁, i₀, e₂, e₁, e₀, d₁, d₀⟩ := isUnorientedSkeinTriple_iff.1 h
  have hB : (φ ∘ tetraSwap) '' closedBall 0 1 = φ '' closedBall 0 1 := by
    rw [image_comp, image_tetraSwap_closedBall]
  have hT : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), (φ ∘ tetraSwap) '' (tetraSwap '' T) = φ '' T :=
      fun T => by
    rw [image_comp, image_tetraSwap_image_tetraSwap]
  refine isUnorientedSkeinTriple_iff.2 ⟨φ ∘ tetraSwap, tetraSwap '' T₂, tetraSwap '' T₀,
    tetraSwap '' T₁, hφ.comp_tetraSwap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := i₂.image_linearIsometryEquiv tetraSwap
    rwa [image_tetraSwap_tetraEdgePair] at this
  · have := i₀.image_linearIsometryEquiv tetraSwap
    rwa [image_tetraSwap_image_thirdTurn_image_thirdTurn] at this
  · have := i₁.image_linearIsometryEquiv tetraSwap
    rwa [image_tetraSwap_image_thirdTurn] at this
  · rw [hB, hT]
    exact e₂
  · rw [hB, hT]
    exact e₀
  · rw [hB, hT]
    exact e₁
  · rw [hB]
    exact d₀
  · rw [hB]
    exact d₁

/-- **Reversing the orientation of the manifold reverses the cyclic order** of an unoriented
skein triple. -/
theorem isUnorientedSkeinTriple_neg_iff :
    IsUnorientedSkeinTriple (-o) K₂ K₁ K₀ ↔ IsUnorientedSkeinTriple o K₂ K₀ K₁ := by
  refine ⟨IsUnorientedSkeinTriple.of_neg, fun h => IsUnorientedSkeinTriple.of_neg ?_⟩
  rw [Manifold.Orientation.neg_neg]
  exact h

end Knot
