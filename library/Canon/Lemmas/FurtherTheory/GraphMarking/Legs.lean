/-
Segments in a disc with a row of holes, from a low vertex to the lowest points of the circles.
-/
import Canon.Surface.PlanarModel

/-!
# The legs of a star in a disc with holes

The holes lie in a row on the real axis.  A segment from a vertex below them to the lowest point of
a boundary circle lies in the disc with holes, and inside it but for its outer end.

## Main results

* `FurtherTheory.segment_subset_holedDisc`, `FurtherTheory.segment_sdiff_subset`: the segments.
* `FurtherTheory.injOn_segment`, `FurtherTheory.ncard_vertices`: their number.
-/

open Metric Set Surface.Planar

noncomputable section

namespace FurtherTheory

variable {R : ℝ} {a : Finset ℂ} {v p : ℂ}

/-- A disc with a point below height `-1/2` has radius more than `1/2`. -/
theorem half_lt_of_vertex (hv : ‖v‖ < R) (hv' : v.im < -1 / 2) : 1 / 2 < R := by
  have := (Complex.abs_im_le_norm v).trans_lt hv
  rw [abs_of_neg (by linarith)] at this
  linarith

/-- The lowest points of the circles lie at height at most `-1/2`, not outside the outer circle,
and not inside. -/
theorem vertex_bounds (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R) (hR : 1 / 2 < R)
    (hp : p ∈ vertices R a) : p.im ≤ -1 / 2 ∧ ‖p‖ ≤ R ∧ p ∉ openHoledDisc R a := by
  rcases hp with rfl | ⟨z, hz, rfl⟩
  · refine ⟨by simp; linarith, by simp [abs_of_pos (show (0 : ℝ) < R by linarith)], fun h => ?_⟩
    have h1 := mem_ball_zero_iff.1 h.1
    simp [abs_of_pos (show (0 : ℝ) < R by linarith)] at h1
  · obtain ⟨h0, h1⟩ := ha z hz
    refine ⟨by simp [h0]; norm_num, ?_, fun h => h.2 (mem_iUnion₂.2 ⟨z, hz, ?_⟩)⟩
    · refine (norm_sub_le _ _).trans ?_
      simp only [norm_div, Complex.norm_I, Complex.norm_ofNat]
      linarith
    · simp

/-- A leg of the star lies inside the disc with holes but for its outer end. -/
theorem segment_sdiff_subset (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R) (hv : ‖v‖ < R)
    (hv' : v.im < -1 / 2) (hp : p ∈ vertices R a) :
    segment ℝ v p \ {p} ⊆ openHoledDisc R a := by
  have hR := half_lt_of_vertex hv hv'
  obtain ⟨h1, h2, -⟩ := vertex_bounds ha hR hp
  rintro z ⟨hz, hne⟩
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have hs' : 0 < s := hs.lt_of_ne fun e => hne (by
    rw [← e, zero_add] at hst
    simp [← e, hst])
  refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
  · refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    nlinarith
  · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 h
    rw [mem_closedBall, dist_eq_norm] at hzw
    have h3 := (Complex.abs_im_le_norm _).trans hzw
    have h4 : (s • v + t • p - w).im = s * v.im + t * p.im := by simp [(ha w hw).1]
    rw [h4] at h3
    have := neg_le_of_abs_le h3
    nlinarith

/-- A lowest point of a circle lies in the disc with holes. -/
theorem vertices_subset_holedDisc (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R) (hR : 1 / 2 < R) :
    vertices R a ⊆ holedDisc R a := fun p hp => by
  obtain ⟨h1, h2, -⟩ := vertex_bounds ha hR hp
  refine ⟨mem_closedBall_zero_iff.2 h2, fun h => ?_⟩
  obtain ⟨w, hw, hpw⟩ := mem_iUnion₂.1 h
  rw [mem_ball, dist_eq_norm] at hpw
  have h3 := (Complex.abs_im_le_norm _).trans_lt hpw
  rw [Complex.sub_im, (ha w hw).1, sub_zero] at h3
  linarith [neg_lt_of_abs_lt h3]

/-- A leg of the star lies in the disc with holes. -/
theorem segment_subset_holedDisc (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R) (hv : ‖v‖ < R)
    (hv' : v.im < -1 / 2) (hp : p ∈ vertices R a) : segment ℝ v p ⊆ holedDisc R a := by
  have hR := half_lt_of_vertex hv hv'
  intro z hz
  by_cases h : z = p
  · exact h ▸ vertices_subset_holedDisc ha hR hp
  · exact sdiff_subset_sdiff ball_subset_closedBall (iUnion₂_mono fun w _ => ball_subset_closedBall)
      (segment_sdiff_subset ha hv hv' hp ⟨hz, h⟩)

/-- The vertex of the star lies inside the disc with holes. -/
theorem vertex_mem (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R) (hv : ‖v‖ < R)
    (hv' : v.im < -1 / 2) : v ∈ openHoledDisc R a := by
  refine segment_sdiff_subset ha hv hv' (Or.inl rfl) ⟨left_mem_segment ℝ v _, fun e => ?_⟩
  have := congrArg norm e
  simp [abs_of_pos (show (0 : ℝ) < R by linarith [half_lt_of_vertex hv hv'])] at this
  linarith

/-- Different marked points have different legs. -/
theorem injOn_segment (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R) (hv : ‖v‖ < R)
    (hv' : v.im < -1 / 2) : InjOn (segment ℝ v) (vertices R a) := by
  have hR := half_lt_of_vertex hv hv'
  intro p hp q hq h
  by_contra hne
  exact (vertex_bounds ha hR hp).2.2 (segment_sdiff_subset ha hv hv' hq
    ⟨h ▸ right_mem_segment ℝ v p, hne⟩)

/-- A disc with holes has one lowest point for each hole and one more. -/
theorem ncard_vertices (hR : 1 / 2 < R) (ha : ∀ z ∈ a, z.im = 0) :
    (vertices R a).ncard = a.card + 1 := by
  have hinj : Function.Injective fun z : ℂ => z - Complex.I / 2 := fun z w h => by simpa using h
  rw [vertices, Set.ncard_insert_of_notMem, Set.ncard_image_of_injective _ hinj, ncard_coe_finset]
  · rintro ⟨z, hz, h⟩
    have := congrArg Complex.im h
    simp [ha z hz] at this
    linarith

end FurtherTheory
