/-
The three links of an unoriented skein triple on the boundary sphere of the ball.
-/
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Basic
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Legs

/-!
# The boundary sphere of the ball of an unoriented skein triple

Each of the three links of an unoriented skein triple meets the boundary sphere of the ball in
the same four points, the images of the vertices of the regular tetrahedron.

## Main results

* `Knot.dist_tetraVertex`: the tetrahedron is regular, with edges of length `√(8/3)`.
* `Knot.IsUnorientedSkeinTriple.exists_inter_sphere`: the three links meet the boundary sphere
  of the ball in the images of the four vertices.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The tetrahedron is regular: any two different vertices are at the distance `√(8/3)`. -/
theorem dist_tetraVertex {j k : Fin 4} (h : j ≠ k) :
    dist (tetraVertex j) (tetraVertex k) = √(8 / 3) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [norm_sub_sq_real, norm_tetraVertex, norm_tetraVertex, inner_tetraVertex_of_ne h]
  norm_num

/-- A segment between two unit vectors with inner product `-1/3` meets the unit sphere in its
two ends. -/
theorem segment_inter_sphere {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = -(1 / 3 : ℝ)) : segment ℝ a b ∩ sphere 0 1 = {a, b} := by
  ext q
  constructor
  · rintro ⟨⟨s, t, hs, ht, hst, rfl⟩, hq⟩
    rw [mem_sphere_zero_iff_norm] at hq
    have h1 := norm_sq_combo ha hb hab s t
    rw [hq] at h1
    have h2 : s * t = 0 := by nlinarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · right
      have : t = 1 := by linarith
      rw [h3, this, zero_smul, zero_add, one_smul]
      exact mem_singleton b
    · left
      have : s = 1 := by linarith
      rw [h3, this, zero_smul, add_zero, one_smul]
  · rintro (rfl | rfl)
    · exact ⟨left_mem_segment ℝ _ _, mem_sphere_zero_iff_norm.2 ha⟩
    · exact ⟨right_mem_segment ℝ _ _, mem_sphere_zero_iff_norm.2 hb⟩

/-- A union of two segments between vertices of the tetrahedron, through all the four vertices,
meets the unit sphere in the four vertices. -/
theorem segment_union_segment_inter_sphere {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (hall : ∀ m : Fin 4, m = i ∨ m = j ∨ m = k ∨ m = l) :
    (segment ℝ (tetraVertex i) (tetraVertex j) ∪ segment ℝ (tetraVertex k) (tetraVertex l)) ∩
      sphere 0 1 = range tetraVertex := by
  rw [union_inter_distrib_right,
    segment_inter_sphere (norm_tetraVertex i) (norm_tetraVertex j) (inner_tetraVertex_of_ne hij),
    segment_inter_sphere (norm_tetraVertex k) (norm_tetraVertex l) (inner_tetraVertex_of_ne hkl)]
  ext q
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_range]
  constructor
  · rintro ((rfl | rfl) | (rfl | rfl))
    exacts [⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩, ⟨l, rfl⟩]
  · rintro ⟨m, rfl⟩
    rcases hall m with rfl | rfl | rfl | rfl <;> simp

/-- The pair of opposite edges `Knot.tetraEdgePair` meets the unit sphere in the four vertices of
the tetrahedron. -/
theorem tetraEdgePair_inter_sphere : tetraEdgePair ∩ sphere 0 1 = range tetraVertex :=
  segment_union_segment_inter_sphere (by decide) (by decide) (by decide)

/-- The image of `Knot.tetraEdgePair` under the third of a turn meets the unit sphere in the four
vertices of the tetrahedron. -/
theorem image_thirdTurn_inter_sphere :
    thirdTurn '' tetraEdgePair ∩ sphere 0 1 = range tetraVertex := by
  rw [image_thirdTurn_tetraEdgePair]
  exact segment_union_segment_inter_sphere (by decide) (by decide) (by decide)

/-- The image of `Knot.tetraEdgePair` under two thirds of a turn meets the unit sphere in the four
vertices of the tetrahedron. -/
theorem image_thirdTurn_image_thirdTurn_inter_sphere :
    thirdTurn '' (thirdTurn '' tetraEdgePair) ∩ sphere 0 1 = range tetraVertex := by
  rw [image_thirdTurn_image_thirdTurn_tetraEdgePair]
  exact segment_union_segment_inter_sphere (by decide) (by decide) (by decide)

/-- An isotopy inside the unit ball does not change the points on the unit sphere. -/
theorem IsBallIsotopic.inter_sphere {S T : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsBallIsotopic S T) :
    T ∩ sphere 0 1 = S ∩ sphere 0 1 := by
  obtain ⟨f, hf, rfl⟩ := h
  ext q
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    rw [mem_sphere_zero_iff_norm] at hq
    have h1 : f (f p) = f p := hf _ hq.ge
    have h2 : f p = p := f.injective h1
    rw [h2] at hq ⊢
    exact ⟨hp, mem_sphere_zero_iff_norm.2 hq⟩
  · rintro ⟨hq, hs⟩
    exact ⟨⟨q, hq, hf q (mem_sphere_zero_iff_norm.1 hs).ge⟩, hs⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable {n₂ n₁ n₀ : ℕ} {o : Manifold.Orientation I M} {K₂ : Link I M n₂} {K₁ : Link I M n₁}
  {K₀ : Link I M n₀}

/-- **The three links of an unoriented skein triple meet the boundary sphere of the ball in the
same four points**, the images of the vertices of the regular tetrahedron, and they are the same
outside the ball. -/
theorem IsUnorientedSkeinTriple.exists_inter_sphere (h : IsUnorientedSkeinTriple o K₂ K₁ K₀) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, Skein.IsOrientedBall o φ ∧
      K₂.carrier ∩ φ '' sphere 0 1 = φ '' range tetraVertex ∧
      K₁.carrier ∩ φ '' sphere 0 1 = φ '' range tetraVertex ∧
      K₀.carrier ∩ φ '' sphere 0 1 = φ '' range tetraVertex ∧
      K₁.carrier \ φ '' closedBall 0 1 = K₂.carrier \ φ '' closedBall 0 1 ∧
      K₀.carrier \ φ '' closedBall 0 1 = K₂.carrier \ φ '' closedBall 0 1 := by
  obtain ⟨φ, T₂, T₁, T₀, hφ, i₂, i₁, i₀, e₂, e₁, e₀, d₁, d₀⟩ := isUnorientedSkeinTriple_iff.1 h
  have hsB : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ Skein.standardBall :=
    sphere_subset_closedBall.trans closedBall_subset_standardBall
  have key : ∀ {n : ℕ} (K : Link I M n) {S T : Set (EuclideanSpace ℝ (Fin 3))}, S ⊆ closedBall 0 1 →
      IsBallIsotopic S T →
      K.carrier ∩ φ '' closedBall 0 1 = φ '' T → S ∩ sphere 0 1 = range tetraVertex →
      K.carrier ∩ φ '' sphere 0 1 = φ '' range tetraVertex := by
    intro n K S T hS hi he hS'
    have hT : T ⊆ Skein.standardBall :=
        (hi.subset_closedBall hS).trans closedBall_subset_standardBall
    have h1 : K.carrier ∩ φ '' sphere 0 1 = K.carrier ∩ φ '' closedBall 0 1 ∩ φ '' sphere 0 1 := by
      rw [inter_assoc, inter_eq_self_of_subset_right (image_mono sphere_subset_closedBall)]
    rw [h1, he, ← hφ.2.2.image_inter hT hsB, hi.inter_sphere, hS']
  exact ⟨φ, hφ, key K₂ tetraEdgePair_subset_closedBall i₂ e₂ tetraEdgePair_inter_sphere,
    key K₁ image_thirdTurn_subset_closedBall i₁ e₁ image_thirdTurn_inter_sphere,
    key K₀ image_thirdTurn_image_thirdTurn_subset_closedBall i₀ e₀
      image_thirdTurn_image_thirdTurn_inter_sphere, d₁, d₀⟩

end Knot
