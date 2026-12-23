/-
Lifted loops which are straight at the lattice in a given chart.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.LatticeCell
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Loops straight at the lattice

A frame is a chart about the origin whose translates by the lattice are disjoint, with four
directions.  Two lifted loops have this frame when near their ends they are the four segments in
these directions.  Then at each corner of their cell the boundary is a pair of these segments.

## Main definitions

* `FloerTheory.BorderedUniqueness.Baer.CornerFrame`.
* `FloerTheory.BorderedUniqueness.Baer.LoopPair.HasFrame`.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.LoopPair.HasFrame.eventually_mem_boundary_iff`.
* `FloerTheory.BorderedUniqueness.Baer.LoopPair.HasFrame.frequently_mem_outside`.
-/

open Set Filter Topology Metric Jordan
open scoped ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Baer

/-- A chart at the origin with four directions. -/
structure CornerFrame where
  /-- The chart. -/
  chart : ℂ → ℂ
  smooth : ContDiffOn ℝ ∞ chart (ball 0 1)
  injective_fderiv : ∀ a ∈ ball (0 : ℂ) 1, Function.Injective (fderiv ℝ chart a)
  map_zero : chart 0 = 0
  inj : ∀ a ∈ ball (0 : ℂ) 1, ∀ b ∈ ball (0 : ℂ) 1, chart a - chart b ∈ lattice → a = b
  /-- The angles at which the two loops leave and come back. -/
  angle : Fin 2 → Bool → ℝ
  angle_inj : Function.Injective fun p : Fin 2 × Bool =>
    Complex.exp ((angle p.1 p.2 : ℂ) * Complex.I)

namespace CornerFrame

variable (K : CornerFrame)

/-- The direction of an end. -/
def dir (i : Fin 2) (b : Bool) : ℂ :=
  Complex.exp ((K.angle i b : ℂ) * Complex.I)

/-- Directions are units. -/
theorem norm_dir (i : Fin 2) (b : Bool) : ‖K.dir i b‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

end CornerFrame

/-- The corner with the given coordinates. -/
def corner (p : Bool × Bool) : ℂ :=
  (bif p.1 then 1 else 0) + (bif p.2 then Complex.I else 0)

/-- The corners are the four corners. -/
theorem range_corner : range corner = corners := by
  ext z
  simp only [mem_range, Prod.exists, Bool.exists_bool, corner, cond_true, cond_false, add_zero,
    zero_add, corners, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ((h | h) | (h | h)) <;> simp [← h]
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- A corner is a lattice point. -/
theorem corner_mem_lattice (p : Bool × Bool) : corner p ∈ lattice := by
  obtain ⟨_ | _, _ | _⟩ := p <;> simp only [corner, cond_true, cond_false] <;>
    apply add_mem <;> first | exact zero_mem _ | exact one_mem_lattice | exact I_mem_lattice

/-- Different corners are different points. -/
theorem corner_injective : Function.Injective corner := by
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ h <;> simp [corner, Complex.ext_iff] at h ⊢

/-- The two segments at a corner. -/
def CornerFrame.rays (K : CornerFrame) (p : Bool × Bool) : Set ℂ :=
  {z | ∃ r ∈ Ico (0 : ℝ) 1,
    z = corner p + K.chart (r * K.dir 0 p.1) ∨ z = corner p + K.chart (r * K.dir 1 p.2)}

namespace LoopPair

variable (P : LoopPair)

/-- Near their ends the lifts are the segments of the frame. -/
def HasFrame (K : CornerFrame) : Prop :=
  ∀ i, (∀ᶠ t in 𝓝 (0 : ℝ), P.path i t = K.chart ((t : ℂ) * K.dir i false)) ∧
    ∀ᶠ t in 𝓝 (1 : ℝ), P.path i t = step i + K.chart (((1 - t : ℝ) : ℂ) * K.dir i true)

variable {P} {K : CornerFrame}

/-- Pairs with one frame agree near their ends. -/
theorem HasFrame.eventuallyEq {P' : LoopPair} (h : P.HasFrame K) (h' : P'.HasFrame K) (i : Fin 2) :
    P.path i =ᶠ[𝓝 0] P'.path i ∧ P.path i =ᶠ[𝓝 1] P'.path i := by
  constructor
  · filter_upwards [(h i).1, (h' i).1] with t a b using a.trans b.symm
  · filter_upwards [(h i).2, (h' i).2] with t a b using a.trans b.symm

/-- Near an end an edge is a segment. -/
private theorem eventually_mem_edge_iff (h : P.HasFrame K) (i : Fin 2) (b : Bool) (w : ℂ) :
    ∀ᶠ z in 𝓝 (w + bif b then step i else 0), z ∈ P.edge i w ↔
      ∃ r ∈ Ico (0 : ℝ) 1, z = (w + bif b then step i else 0) + K.chart (r * K.dir i b) := by
  set c := w + bif b then step i else 0 with hc
  -- the parameter of the point at distance `r` from the end
  let s : ℝ → ℝ := fun r => bif b then 1 - r else r
  have hss : ∀ r, s (s r) = r := fun r => by cases b <;> simp [s]
  obtain ⟨η, hη, hη'⟩ : ∃ η > (0 : ℝ), ∀ r, |r| < η →
      w + P.path i (s r) = c + K.chart (r * K.dir i b) := by
    cases b
    · obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 (h i).1
      exact ⟨η, hη, fun r hr => by
        simp [s, hc, hη' (show dist r 0 < η by rwa [dist_zero_right, Real.norm_eq_abs])]⟩
    · obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 (h i).2
      refine ⟨η, hη, fun r hr => ?_⟩
      have := hη' (show dist (1 - r) 1 < η by rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg])
      simp [s, hc, this, add_assoc]
  have hs01 : ∀ r ∈ Icc (0 : ℝ) 1, s r ∈ Icc (0 : ℝ) 1 := fun r hr => by
    cases b <;> simp only [s, cond_true, cond_false]
    exacts [hr, ⟨by linarith [hr.2], by linarith [hr.1]⟩]
  -- the rest of the edge is away from the end
  have hend : ∀ r ∈ Icc (0 : ℝ) 1, w + P.path i (s r) = c → r = 0 := fun r hr e => by
    have h0 : w + P.path i (s 0) = c := by
      cases b <;> simp [s, hc, P.start, P.finish]
    rw [← hss r, P.injOn_path i (hs01 r hr) (hs01 0 ⟨le_rfl, zero_le_one⟩)
      (add_left_cancel (e.trans h0.symm)), hss]
  set η' := min η 1
  have hfar : c ∉ (fun r => w + P.path i (s r)) '' Icc η' 1 := by
    rintro ⟨r, hr, e⟩
    exact (lt_min hη one_pos).ne' (le_antisymm
      ((hr.1).trans (hend r ⟨(lt_min hη one_pos).le.trans hr.1, hr.2⟩ e).le)
        (lt_min hη one_pos).le)
  have hfarc : IsClosed ((fun r => w + P.path i (s r)) '' Icc η' 1) := by
    refine (isCompact_Icc.image_of_continuousOn (continuousOn_const.add
      ((P.continuousOn_path i).comp ?_ fun r hr => hs01 r ⟨?_, hr.2⟩))).isClosed
    · cases b <;> simp only [s, cond_true, cond_false] <;> fun_prop
    · exact (lt_min hη one_pos).le.trans hr.1
  -- the chart maps a small ball onto a neighbourhood
  have hopen : ∀ᶠ z in 𝓝 c, ∀ r ∈ Ico (0 : ℝ) 1,
      z = c + K.chart (r * K.dir i b) → r < η' := by
    have hmem : (fun a => c + K.chart a) '' ball 0 η' ∈ 𝓝 c := by
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hd := K.smooth.contDiffAt (isOpen_ball.mem_nhds h0)
      set e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo _
        (show Function.Injective (fderiv ℝ K.chart 0).toLinearMap from
          K.injective_fderiv 0 h0)).toContinuousLinearEquiv
      have hs : HasStrictFDerivAt (fun a => c + K.chart a) (e : ℂ →L[ℝ] ℂ) 0 :=
        ((hd.hasStrictFDerivAt (by simp)).const_add c).congr_fderiv
          (ContinuousLinearMap.ext fun _ => rfl)
      have := hs.map_nhds_eq_of_equiv
      rw [K.map_zero, add_zero] at this
      rw [← this]
      exact image_mem_map (ball_mem_nhds _ (lt_min hη one_pos))
    filter_upwards [hmem] with z ⟨a, ha, hz⟩ r hr hzr
    have hn : ‖(r : ℂ) * K.dir i b‖ = r := by
      rw [norm_mul, K.norm_dir, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1]
    have := K.inj a (ball_subset_ball (min_le_right _ _) ha) _
      (by rw [mem_ball_zero_iff, hn]; exact hr.2)
      (by rw [add_left_cancel (hz.trans hzr), sub_self]; exact zero_mem _)
    rw [← hn, ← this]
    exact mem_ball_zero_iff.1 ha
  filter_upwards [hfarc.isOpen_compl.mem_nhds hfar, hopen] with z hz hzr
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hlt : s t < η' := by
      by_contra! hle
      exact hz ⟨s t, ⟨hle, (hs01 t ht).2⟩, by simp [hss]⟩
    refine ⟨s t, ⟨(hs01 t ht).1, hlt.trans_le (min_le_right _ _)⟩, ?_⟩
    rw [← hη' (s t) (by rw [abs_of_nonneg (hs01 t ht).1]; exact hlt.trans_le (min_le_left _ _)), hss]
  · rintro ⟨r, hr, rfl⟩
    exact ⟨s r, hs01 r (Ico_subset_Icc_self hr), hη' r (by
      rw [abs_of_nonneg hr.1]; exact (hzr r hr rfl).trans_le (min_le_left _ _))⟩

/-- **The boundary at a corner.** -/
theorem HasFrame.eventually_mem_boundary_iff (h : P.HasFrame K) (p : Bool × Bool) :
    ∀ᶠ z in 𝓝 (corner p), z ∈ P.boundary ↔ z ∈ K.rays p := by
  let v : ℂ := bif p.2 then Complex.I else 0
  let w : ℂ := bif p.1 then 1 else 0
  have hv : corner p = v + bif p.1 then step 0 else 0 := by
    obtain ⟨_ | _, _ | _⟩ := p <;> simp [corner, v, step, add_comm]
  have hw : corner p = w + bif p.2 then step 1 else 0 := by
    obtain ⟨_ | _, _ | _⟩ := p <;> simp [corner, w, step, add_comm]
  -- the two other edges miss the corner
  have hother : ∀ (i : Fin 2) (u : ℂ), u ∈ lattice → corner p ≠ u → corner p ≠ u + step i →
      ∀ᶠ z in 𝓝 (corner p), z ∉ P.edge i u := fun i u hu h1 h2 =>
    (P.isArc_edge i u).isClosed.isOpen_compl.mem_nhds fun hc => by
      rcases P.eq_or_eq_of_mem_edge hu hc (corner_mem_lattice p) with e | e
      exacts [h1 e, h2 e]
  have h0 := hv ▸ eventually_mem_edge_iff h 0 p.1 v
  have h1 := hw ▸ eventually_mem_edge_iff h 1 p.2 w
  have hb : ∀ z, z ∈ P.boundary ↔ z ∈ P.edge 0 v ∨ z ∈ P.edge 1 w ∨
      z ∈ P.edge 0 (bif p.2 then 0 else Complex.I) ∨ z ∈ P.edge 1 (bif p.1 then 0 else 1) := by
    intro z
    simp only [boundary, mem_union, v, w]
    cases p.1 <;> cases p.2 <;> simp only [cond_true, cond_false] <;> tauto
  have h2 : ∀ᶠ z in 𝓝 (corner p), z ∉ P.edge 0 (bif p.2 then 0 else Complex.I) ∧
      z ∉ P.edge 1 (bif p.1 then 0 else 1) := by
    refine (hother 0 _ ?_ ?_ ?_).and (hother 1 _ ?_ ?_ ?_) <;>
      obtain ⟨_ | _, _ | _⟩ := p <;>
      simp [corner, step, Complex.ext_iff, zero_mem, one_mem_lattice, I_mem_lattice]
  filter_upwards [h0, h1, h2] with z a b c
  rw [hb, a, b]
  simp only [c.1, c.2, or_false, CornerFrame.rays, mem_ofPred_eq]
  constructor
  · rintro (⟨r, hr, e⟩ | ⟨r, hr, e⟩)
    exacts [⟨r, hr, Or.inl e⟩, ⟨r, hr, Or.inr e⟩]
  · rintro ⟨r, hr, e | e⟩
    exacts [Or.inl ⟨r, hr, e⟩, Or.inr ⟨r, hr, e⟩]

/-- Every neighbourhood of the origin has points outside both cells of two pairs with one
frame. -/
theorem HasFrame.frequently_mem_outside {P' : LoopPair} (h : P.HasFrame K) (h' : P'.HasFrame K) :
    ∃ᶠ z in 𝓝 (0 : ℂ), z ∈ outside P.boundary ∧ z ∈ outside P'.boundary := by
  have hout : ∀ (Q : LoopPair) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
      -1 + Q.path 0 t ∈ outside Q.boundary := fun Q t ht => by
    have hl : (-1 : ℂ) ∈ lattice := neg_mem one_mem_lattice
    have hmem : -1 + Q.path 0 t ∈ Q.edge 0 (-1) := ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    have hne : ¬ Q.edge 0 (-1) ⊆ Q.boundary := fun hsub => by
      have := Q.mem_corners_of_mem_boundary (hsub (Q.left_mem_edge 0 (-1))) hl
      simp [corners, Complex.ext_iff] at this
      norm_num at this
    refine Q.graph_diff_boundary_subset_outside ⟨Q.edge_subset_graph 0 hl hmem, fun hb => ?_⟩
    have hc := Q.mem_corners_of_mem_edge hl hne hmem hb
    rw [← range_corner] at hc
    obtain ⟨q, hq⟩ := hc
    refine Q.path_notMem_lattice 0 ht ?_
    simpa using sub_mem (hq ▸ corner_mem_lattice q : -1 + Q.path 0 t ∈ lattice) hl
  obtain ⟨ε, hε, hs⟩ := P.smooth 0
  have ht : Tendsto (fun t => -1 + P.path 0 t) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun t => -1 + P.path 0 t) 1 :=
      continuousAt_const.add (hs.continuousOn.continuousAt (Ioo_mem_nhds (by linarith) (by linarith)))
    simpa [P.finish, step] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos),
    mem_nhdsWithin_of_mem_nhds (h.eventuallyEq h' 0).2] with t ht heq
  exact ⟨hout P t ht, by rw [show P.path 0 t = P'.path 0 t from heq]; exact hout P' t ht⟩

end LoopPair

end FloerTheory.BorderedUniqueness.Baer

end
