/-
Maps of the round sphere of Euclidean three-space to the circle.
-/
import Canon.Lemmas.Knot.PlaneStereographic
import Canon.Lemmas.Topology.BruschlinskyUnion

/-!
# Maps of the round sphere to the circle

Every map of the unit sphere of `ℝ³` to the circle is null: each closed half sphere projects
bijectively onto the closed unit disc of the plane `x = 0`, and the two halves meet in a circle,
which is connected.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot

/-- The closed half of the unit sphere of `ℝ³` on the side `s x₀ ≥ 0`, `s = ± 1`. -/
def closedHalfSphere (s : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  sphere 0 1 ∩ {x | 0 ≤ s * x 0}

/-- The closed half spheres are closed sets. -/
theorem isClosed_closedHalfSphere (s : ℝ) : IsClosed (closedHalfSphere s) :=
  isClosed_sphere.inter (isClosed_le continuous_const
    (continuous_const.mul (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0)))

/-- Every map of a closed half sphere to the circle is null: the projection to the plane `x = 0`
maps the half sphere bijectively onto the closed unit disc. -/
theorem eq_zero_of_closedHalfSphere {s : ℝ} (hs : s ^ 2 = 1)
    (α : Bruschlinsky.H1 ↥(closedHalfSphere s)) : α = 0 := by
  have : CompactSpace ↥(closedHalfSphere s) :=
    isCompact_iff_compactSpace.1 ((isCompact_sphere 0 1).of_isClosed_subset
      (isClosed_closedHalfSphere s) inter_subset_left)
  have hmem : ∀ x : ↥(closedHalfSphere s), (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      ‖planeCoord (x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 ∧
      0 ≤ s * (x : EuclideanSpace ℝ (Fin 3)) 0 := by
    intro x
    have h1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2.1
    refine ⟨?_, x.2.2⟩
    rw [← norm_sq_eq_add_norm_planeCoord_sq, h1, one_pow]
  refine Bruschlinsky.eq_zero_of_range_eq_closedBall
    ⟨fun x : ↥(closedHalfSphere s) => planeCoord (x : EuclideanSpace ℝ (Fin 3)),
      contDiff_planeCoord.continuous.comp continuous_subtype_val⟩ ?_ ?_ α
  · intro x y hxy
    have hxy' : planeCoord (x : EuclideanSpace ℝ (Fin 3)) =
        planeCoord (y : EuclideanSpace ℝ (Fin 3)) := hxy
    obtain ⟨hx1, hx2⟩ := hmem x
    obtain ⟨hy1, hy2⟩ := hmem y
    rw [hxy'] at hx1
    have h1 : (s * (x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 =
        (s * (y : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 := by
      rw [mul_pow, mul_pow, hs]
      linarith
    have h2 : s * (x : EuclideanSpace ℝ (Fin 3)) 0 = s * (y : EuclideanSpace ℝ (Fin 3)) 0 :=
      (sq_eq_sq₀ hx2 hy2).1 h1
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    have h3 : (x : EuclideanSpace ℝ (Fin 3)) 0 = (y : EuclideanSpace ℝ (Fin 3)) 0 :=
      mul_left_cancel₀ hs0 h2
    apply Subtype.ext
    rw [← levelPoint_planeCoord (x : EuclideanSpace ℝ (Fin 3)),
      ← levelPoint_planeCoord (y : EuclideanSpace ℝ (Fin 3)), h3, hxy']
  · apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨hx1, -⟩ := hmem x
      rw [mem_closedBall_zero_iff]
      show ‖planeCoord (x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1
      nlinarith [norm_nonneg (planeCoord (x : EuclideanSpace ℝ (Fin 3))),
        sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]
    · intro z hz
      rw [mem_closedBall_zero_iff] at hz
      have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have h2 : ‖levelPoint (s * √(1 - ‖z‖ ^ 2)) z‖ = 1 := by
        have h3 : ‖levelPoint (s * √(1 - ‖z‖ ^ 2)) z‖ ^ 2 = 1 ^ 2 := by
          rw [norm_levelPoint_sq, mul_pow, hs, Real.sq_sqrt h1]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h3
      refine ⟨⟨levelPoint (s * √(1 - ‖z‖ ^ 2)) z, mem_sphere_zero_iff_norm.2 h2, ?_⟩, rfl⟩
      show 0 ≤ s * (levelPoint (s * √(1 - ‖z‖ ^ 2)) z) 0
      rw [levelPoint_apply_zero, ← mul_assoc, ← sq, hs, one_mul]
      exact Real.sqrt_nonneg _

/-- The unit sphere of `ℝ³` is the union of its two closed halves. -/
theorem sphere_eq_closedHalfSphere_union :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = closedHalfSphere 1 ∪ closedHalfSphere (-1) := by
  ext x
  simp only [closedHalfSphere, mem_union, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro hx
    rcases le_total 0 (x 0) with h | h
    · exact Or.inl ⟨hx, by linarith⟩
    · exact Or.inr ⟨hx, by linarith⟩
  · rintro (h | h) <;> exact h.1

/-- The two closed halves of the unit sphere of `ℝ³` meet in a connected set, the unit circle of
the plane `x = 0`. -/
theorem isPreconnected_closedHalfSphere_inter :
    IsPreconnected (closedHalfSphere 1 ∩ closedHalfSphere (-1)) := by
  have h1 : closedHalfSphere 1 ∩ closedHalfSphere (-1) = levelPoint 0 '' sphere (0 : ℂ) 1 := by
    ext x
    simp only [closedHalfSphere, mem_inter_iff, mem_ofPred_eq, mem_image, mem_sphere_iff_norm,
      sub_zero]
    constructor
    · rintro ⟨⟨hx, h2⟩, -, h3⟩
      have h0 : x 0 = 0 := by linarith
      refine ⟨planeCoord x, ?_, ?_⟩
      · have h4 := norm_sq_eq_add_norm_planeCoord_sq x
        rw [hx, h0] at h4
        have h5 : ‖planeCoord x‖ ^ 2 = 1 ^ 2 := by linarith
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h5
      · rw [← h0]
        exact levelPoint_planeCoord x
    · rintro ⟨z, hz, rfl⟩
      have h4 : ‖levelPoint 0 z‖ = 1 := by
        have h5 : ‖levelPoint 0 z‖ ^ 2 = 1 ^ 2 := by
          rw [norm_levelPoint_sq, hz]
          norm_num
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h5
      exact ⟨⟨h4, by simp⟩, h4, by simp⟩
  have h2 : 1 < Module.rank ℝ ℂ := by
    have h3 : (1 : ℕ) < Module.finrank ℝ ℂ := by
      rw [Complex.finrank_real_complex]
      norm_num
    exact_mod_cast Module.lt_rank_of_lt_finrank h3
  rw [h1]
  exact (isPreconnected_sphere h2 0 1).image _ (continuous_levelPoint 0).continuousOn

/-- Every map of the unit sphere of `ℝ³` to the circle is null. -/
theorem subsingleton_H1_unitSphere :
    Subsingleton (Bruschlinsky.H1 ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have hinj := Bruschlinsky.injective_pullback_inclusion_union (isClosed_closedHalfSphere 1)
    (isClosed_closedHalfSphere (-1)) isPreconnected_closedHalfSphere_inter
  have hsub : Subsingleton (Bruschlinsky.H1 ↥(closedHalfSphere 1 ∪ closedHalfSphere (-1))) :=
    ⟨fun α β => hinj (Prod.ext
      ((eq_zero_of_closedHalfSphere (one_pow 2) _).trans
        (eq_zero_of_closedHalfSphere (one_pow 2) _).symm)
      ((eq_zero_of_closedHalfSphere (by norm_num) _).trans
        (eq_zero_of_closedHalfSphere (by norm_num) _).symm))⟩
  exact (Bruschlinsky.pullbackEquiv
    (Homeomorph.setCongr sphere_eq_closedHalfSphere_union)).symm.injective.subsingleton

end Knot
