/-
The slice with a handle as a manifold with two balls replaced by a tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Charts

/-!
# Manifolds with a handle

Two balls are removed from a three-manifold and the spheres round them are glued.  The slice with a
handle arises in this way.

## Main definition

* `FurtherProofs.InstantonKnot.Handle.IsHandle b q`: a manifold with a handle.

## Main result

* `FurtherProofs.InstantonKnot.Handle.Ball.exists_isHandle`: the slice with a handle.
-/

open Set Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

variable {Y K : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K]

/-- The outside of the two balls of radius one half. -/
def outside {Y : Type*} (b : Bool → EuclideanSpace ℝ (Fin 3) → Y) : Set Y :=
  (⋃ s, b s '' closedBall 0 (1 / 2))ᶜ

/-- The manifold `K` is `Y` with a handle: the balls of radius one half in the charts `b` are
removed, and the shells of radii between one half and two are identified by the inversion. -/
structure IsHandle (b : Bool → EuclideanSpace ℝ (Fin 3) → Y) (q : Y → K) : Prop where
  isOpenEmbedding : ∀ s, IsOpenEmbedding (b s)
  isLocalDiffeomorph : ∀ s, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (b s)
  disjoint : Disjoint (range (b false)) (range (b true))
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ q (outside b)
  image_outside : q '' outside b = univ
  eq_iff : ∀ x ∈ outside b, ∀ y ∈ outside b, q x = q y ↔ x = y ∨
    ∃ s z, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 ∧ x = b s z ∧ y = b (!s) (EuclideanGeometry.inversion 0 1 z)

namespace Ball

variable (e : Ball Y) {s s' : Bool} {x y : Y} {z z' : EuclideanSpace ℝ (Fin 3)}

theorem eq_of_chart_eq (h : e.chart s z = e.chart s' z') : s = s' ∧ z = z' := by
  have h1 := congrArg (fun y => e.toFun y 0) h
  simp only [toFun_chart] at h1
  refine ⟨?_, by rw [← e.expand_chart s z, h, e.expand_chart]⟩
  cases s <;> cases s'
  · rfl
  · linarith [foot_false z, foot_true z']
  · linarith [foot_false z', foot_true z]
  · rfl

theorem chart_mem_outside_iff : e.chart s z ∈ outside e.chart ↔ 1 / 2 < ‖z‖ := by
  refine ⟨fun h => not_le.1 fun h' => h (mem_iUnion.2 ⟨s, z, mem_closedBall_zero_iff.2 h', rfl⟩),
    fun hz h => ?_⟩
  obtain ⟨s', z', hz', h⟩ := mem_iUnion.1 h
  rw [(e.eq_of_chart_eq h).2] at hz'
  exact hz.not_ge (mem_closedBall_zero_iff.1 hz')

private theorem ne_zero (h : 1 / 2 < ‖z‖) : z ≠ 0 := norm_pos_iff.1 (one_half_pos.trans h)

private theorem glue_of_forall (h : ∀ s z, e.chart s z ≠ y) : (e.glue y : ℝ × Y) = (0, y) :=
  e.glue_of_notMem fun h' => by
    obtain ⟨s, z, -, h'⟩ := mem_iUnion.1 h'
    exact h s z h'

private theorem glue_ne (hz : z ≠ 0) (h : ∀ s z, e.chart s z ≠ y) :
    e.glue (e.chart s z) ≠ e.glue y := fun h' => by
  obtain ⟨p, hp, h1⟩ := image_slide.ge (swap_ne_zero s hz)
  have h2 := congrArg Subtype.val h'
  rw [glue_chart e s hz, ← h1, point_slide e hp, glue_of_forall e h] at h2
  have h3 : p.1 = 0 := congrArg Prod.fst h2
  obtain ⟨s, z, h4⟩ := exists_foot_eq (x := p.2) (h3 ▸ hp.2)
  exact h s z ((congrArg e.toPartialEquiv.symm h4).trans (congrArg Prod.snd h2))

/-- Each point of the slice comes from a point outside of the two balls. -/
theorem image_glue : e.glue '' outside e.chart = univ := by
  refine eq_univ_of_forall fun w => ?_
  by_cases h : w.1.2 ∈ e.source ∧ spread (w.1.1, e.toFun w.1.2) < 1 / 2
  · have h1 : (w.1.1, e.toFun w.1.2) ∈ tube :=
      ⟨(height_of_mem h.1).symm.trans (mem_slice_iff.1 w.2), h.2⟩
    obtain ⟨s, hs⟩ := exists_lt_norm_swap (image_slide.le (mem_image_of_mem _ h1))
    refine ⟨e.chart s _, e.chart_mem_outside_iff.2 hs, ?_⟩
    rw [glue_chart e s (ne_zero hs), swap_swap, point_slide e h1]
    exact Subtype.ext (Prod.ext rfl (e.left_inv h.1))
  · have h1 : w.1.1 = 0 := by
      have h1 := mem_slice_iff.1 w.2
      by_cases h2 : w.1.2 ∈ e.source
      · have h3 : 1 / 2 ≤ spread (w.1.1, e.toFun w.1.2) := not_lt.1 fun h3 => h ⟨h2, h3⟩
        rw [height_of_mem h2, level, bump_eq_zero_iff.2 (by linarith), sub_zero] at h1
        exact ramp_eq_zero_iff.1 h1
      · exact ramp_eq_zero_iff.1 ((height_of_notMem h2).symm.trans h1)
    have h2 (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) (h2 : e.chart s z = w.1.2) : False := by
      refine h ⟨h2 ▸ e.chart_mem s z, ?_⟩
      rw [h1, ← h2, toFun_chart]
      exact spread_foot_lt s z
    refine ⟨w.1.2, fun h3 => ?_, Subtype.ext ((e.glue_of_forall h2).trans (Prod.ext h1.symm rfl))⟩
    obtain ⟨s, z, -, h3⟩ := mem_iUnion.1 h3
    exact h2 s z h3

/-- Points outside of the two balls are glued by the inversion. -/
theorem glue_eq_iff (hx : x ∈ outside e.chart) (hy : y ∈ outside e.chart) :
    e.glue x = e.glue y ↔ x = y ∨ ∃ s z, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 ∧ x = e.chart s z ∧
      y = e.chart (!s) (EuclideanGeometry.inversion 0 1 z) := by
  constructor
  · intro h
    by_cases h1 : ∀ s z, e.chart s z ≠ x <;> by_cases h2 : ∀ s z, e.chart s z ≠ y
    · exact .inl (congrArg Prod.snd ((e.glue_of_forall h1).symm.trans
        ((congrArg Subtype.val h).trans (e.glue_of_forall h2))))
    · push Not at h2
      obtain ⟨s, z, rfl⟩ := h2
      exact absurd h.symm (e.glue_ne (ne_zero (e.chart_mem_outside_iff.1 hy)) h1)
    · push Not at h1
      obtain ⟨s, z, rfl⟩ := h1
      exact absurd h (e.glue_ne (ne_zero (e.chart_mem_outside_iff.1 hx)) h2)
    · push Not at h1 h2
      obtain ⟨s, z, rfl⟩ := h1
      obtain ⟨s', z', rfl⟩ := h2
      rw [chart_mem_outside_iff] at hx hy
      have h3 := congrArg e.position h
      rw [glue_chart e s (ne_zero hx), glue_chart e s' (ne_zero hy),
        position_point e (swap_ne_zero s (ne_zero hx)),
        position_point e (swap_ne_zero s' (ne_zero hy))] at h3
      rcases eq_or_ne s' s with rfl | hs
      · exact .inl (congrArg _ (by rw [← swap_swap s' z, h3, swap_swap]))
      · obtain rfl := Bool.eq_not_iff.2 hs
        have h4 : z' = EuclideanGeometry.inversion 0 1 z := by
          rw [← swap_swap (!s) z', ← h3, ← swap_inversion s z, swap_swap]
        refine .inr ⟨s, z, ⟨hx, ?_⟩, rfl, congrArg _ h4⟩
        rw [h4, ← dist_zero_right, EuclideanGeometry.dist_inversion_center, dist_zero_right,
          lt_div_iff₀ (norm_pos_iff.2 (ne_zero hx))] at hy
        linarith
  · rintro (rfl | ⟨s, z, hz, rfl, rfl⟩)
    · rfl
    · rw [glue_chart e s (ne_zero hz.1), glue_chart e (!s)
        (ne_zero (e.chart_mem_outside_iff.1 hy)), swap_inversion]

/-- **The slice with a handle** is the manifold with a handle.  The two balls lie on both sides of
the middle of the ball, and outside of them the slice has height zero. -/
theorem exists_isHandle [T2Space Y] [IsManifold (𝓡 3) ∞ Y] (e : Ball Y) :
    ∃ (b : Bool → EuclideanSpace ℝ (Fin 3) → Y) (q : Y → e.slice), IsHandle b q ∧
      (∀ x, b true x ∈ e.core ∧ 1 / 4 < e.toFun (b true x) 0) ∧
      (∀ x, b false x ∈ e.core ∧ e.toFun (b false x) 0 < -(1 / 4)) ∧
      (∀ y ∉ ⋃ s, b s '' ball 0 2, (q y : ℝ × Y) = (0, y)) ∧
      ∀ s z, 1 / 2 < ‖z‖ → (q (b s z) : ℝ × Y).2 ∈ e.core := by
  have hc (p : ℝ × EuclideanSpace ℝ (Fin 3)) (hp : spread p < 1 / 2) :
      e.toPartialEquiv.symm p.2 ∈ e.core :=
    mem_image_of_mem _ (mem_closedBall_zero_iff.2 (norm_snd_lt hp).le)
  refine ⟨e.chart, e.glue, ⟨e.isOpenEmbedding_chart, e.isLocalDiffeomorph_chart, ?_, ?_,
    e.image_glue, fun x hx y hy => e.glue_eq_iff hx hy⟩,
    fun z => ⟨hc (0, foot true z) (spread_foot_lt _ z), ?_⟩,
    fun z => ⟨hc (0, foot false z) (spread_foot_lt _ z), ?_⟩, fun y hy => e.glue_of_notMem hy,
    fun s z hz => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    exact absurd (e.eq_of_chart_eq h).1 (by simp)
  · rintro ⟨y, hy⟩
    by_cases h : y ∈ ⋃ s, e.chart s '' closedBall 0 2
    · obtain ⟨s, z, -, rfl⟩ := mem_iUnion.1 h
      exact e.isLocalDiffeomorphAt_glue_chart s (ne_zero (e.chart_mem_outside_iff.1 hy))
    · exact e.isLocalDiffeomorphAt_glue h
  · rw [toFun_chart]
    exact foot_true z
  · rw [toFun_chart]
    exact foot_false z
  · obtain ⟨p, hp, h1⟩ := image_slide.ge (swap_ne_zero s (ne_zero hz))
    rw [glue_chart e s (ne_zero hz), ← h1, point_slide e hp]
    exact hc p hp.2

end Ball

end FurtherProofs.InstantonKnot.Handle

end
