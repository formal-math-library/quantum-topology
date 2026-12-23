/-
The parallels of the core of a handle slide lie in the boxes along it.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.CrossingFeet
import Canon.Lemmas.FurtherNotions.KirbyCable.CrossingOrder
import Canon.Lemmas.FurtherNotions.KirbyCable.SlidePoint
import Canon.Lemmas.FurtherNotions.KirbyValue.Outer
import Canon.Lemmas.FurtherNotions.KirbyValue.ShrunkCoupon

/-!
# The boxes along the core cover its parallels

A parallel of the core of a handle slide runs through the box of the slide, then through boxes along
the core, between which it crosses the spheres of the cut, and back into the box of the slide.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.exists_mem_box`: the points
  of the parallels off the box of the slide and off the balls round the feet lie in the boxes along
  the core.
-/

open Set Function RibbonGraphB FurtherNotions.KirbySlide FurtherNotions.KirbyCable

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide} {φ : AttachingMap} {e : Bool}
  {p : Space} {y x : ℝ}

/-- The tube in the box of the slide, drawn in the cube. -/
theorem toCube_drawn (hy : y ∈ Icc (0 : ℝ) 1) {n : ℤ} (hx : |x - n| ≤ 139 / 1100) :
    toCube V.height (S.drawn (0, y, x)) = S.box (1 / 2, 3 / 8 + y / 2, 1 / 2 + 4 * (x - n)) := by
  have h := S.drawn_eq_slidePoint (q := (0, y, x)) (by simp)
    ⟨by linarith [hy.1], by linarith [hy.2]⟩ hx
  rw [h, zero_add]
  rfl

section

variable {f : Bool} {z w l u : ℝ} {R : ℝ × ℝ × ℝ → ℝ} (h : S.IsCrossing φ f z w l u R)
  (hy : y ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc l u)
include h hy hx

/-- Near a crossing the tube is drawn in the balls round both feet of the handle. -/
theorem IsCrossing.exists_mem_trace (e : Bool) : ∃ v, ‖v‖ ≤ 2 ∧ ‖v‖ = radiusAt f R e (0, y, x) ∧
    φ e v ∈ V.region.trace {S.tube (0, y, x)} := by
  obtain ⟨h1, h2⟩ := (h.eventually_foot e hy hx).self_of_nhds.2
  have h3 : ∀ q, ‖mirror e (radiusAt f R e (0, y, x) • boxDirection (V.legSide φ) q)‖ =
      radiusAt f R e (0, y, x) := fun q => by
    rw [norm_mirror, norm_smul, norm_boxDirection, mul_one,
      Real.norm_of_nonneg (by linarith [h1.1])]
  exact ⟨_, (h3 _).trans_le h1.2.le, h3 _, h2⟩

/-- Near a crossing the tube is drawn only there. -/
theorem IsCrossing.exists_eq (hp : p ∈ V.region.trace {S.tube (0, y, x)}) :
    ∃ e v, φ e v = p ∧ ‖v‖ = radiusAt f R e (0, y, x) := by
  choose v hv hvn hvx using h.exists_mem_trace hy hx
  by_contra! h1
  have h2 := Region.eq_of_rel_of_rel (Region.rel_of_mem_trace hp (hvx false))
    (Region.rel_of_mem_trace hp (hvx true)) (fun h2 => h1 _ _ h2.symm (hvn false))
    fun h2 => h1 _ _ h2.symm (hvn true)
  exact Bool.false_ne_true (V.region.isFeet.injective φ h.mem_feet φ h.mem_feet _ _ _
    (mem_closedBall_zero_iff.2 (hv false)) _ (mem_closedBall_zero_iff.2 (hv true)) h2).2.1

end

namespace Crossings

variable {C : S.Crossings} {r a b : AttachingMap → Bool → ℝ}
  {L : Fin (C.count + 1) → ℝ × ℝ × ℝ → ℝ}

namespace IsArcs

variable (h : C.IsArcs r a b L) (hy : y ∈ Icc (0 : ℝ) 1)
include h hy

/-- The ends of the arcs lie at the places and heights that their charts give. -/
theorem toCube_drawn_level (k : Fin (C.count + 1)) (d : Bool) :
    toCube V.height (S.drawn (0, y, L k (0, y, level d))) =
      C.endChart r a b (k, d) (0, y, level d) :=
  (h.eq_end (k, d)).self_of_nhdsSet (0, y, level d) ⟨rfl, hy, by
    cases d <;> constructor <;> simp [level] <;> norm_num⟩

/-- The first arc begins at the parameter `1 / 18` of the core. -/
theorem apply_zero : L 0 (0, y, 0) = 1 / 18 := by
  have h1 : L 0 (0, y, 0) ∈ Ioo (0 : ℝ) (63 / 500) :=
    h.mem_range (0, false) y hy 0 ⟨le_rfl, by norm_num⟩
  have h2 := h.toCube_drawn_level hy 0 false
  have h3 : C.side (0, false) = .inr true := rfl
  rw [show level false = 0 by simp [level], toCube_drawn hy (n := 0) (by
    rw [Int.cast_zero, sub_zero, abs_of_pos h1.1]
    linarith [h1.2]), endChart, h3, sideChart] at h2
  have h4 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2)
    (slidePoint_injective S.scale_pos (V.injective_toCube h2))
  norm_num [endMap, sideUp, level, outward] at h4
  linarith

/-- The last arc ends at the parameter `17 / 18` of the core. -/
theorem apply_last : L (Fin.last _) (0, y, 1) = 17 / 18 := by
  have h1 : L (Fin.last _) (0, y, 1) ∈ Ioo (437 / 500 : ℝ) 1 := by
    simpa only [range, Fin.lastCases_last] using
      h.mem_range (Fin.last _, true) y hy 1 ⟨by norm_num, le_rfl⟩
  have h2 := h.toCube_drawn_level hy (Fin.last _) true
  have h3 : C.side (Fin.last _, true) = .inr false := by simp [side]
  rw [show level true = 1 by simp [level], toCube_drawn hy (n := 1) (by
    rw [Int.cast_one, abs_sub_comm, abs_of_pos (by linarith [h1.2])]
    linarith [h1.1]), endChart, h3, sideChart] at h2
  have h4 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2)
    (slidePoint_injective S.scale_pos (V.injective_toCube h2))
  norm_num [endMap, sideUp, level, outward] at h4
  linarith

/-- The boxes begin and end in the balls round the feet. -/
theorem exists_eq_apply (hr : IsUprightFoot φ e (r φ e)) (ha : 0 < a φ e) (hab : a φ e < b φ e)
    (hb : b φ e ≤ 2) {k : Fin (C.count + 1)} {d : Bool} (hk : C.side (k, d) = .inl (φ, e)) :
    ∃ v, ‖v‖ ≤ b φ e ∧ φ e v = S.drawn (0, y, L k (0, y, level d)) := by
  have h2 := h.toCube_drawn_level hy k d
  rw [endChart, hk, sideChart] at h2
  refine hr.exists_eq hb ?_
  rw [V.injective_toCube h2, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le]
  refine mul_le_mul_of_nonneg_left ?_ hr.1.le
  have h4 := (strictMono_boxRadius ha hab).monotone (show (1 / 6 : ℝ) ≤ 1 by norm_num)
  rw [boxRadius_one _ (ha.trans hab)] at h4
  refine norm_shellBox.trans_le (le_trans (le_of_eq ?_) h4)
  simp only [endMap, sideUp, sub_self, mul_zero, add_zero]
  cases V.legSide φ
  · rw [if_neg (by simp), boxRadius_comm]
    norm_num [level, outward]
  · norm_num [level, outward]

/-- Between two boxes the parallels run through the ball round a foot. -/
theorem exists_eq_of_mem_gap {δ : ℝ} (hab : S.IsNear δ a b)
    (hδ : ∀ φ e, cutRadius (fun _ => S.radius) φ e + δ ≤ 2)
    (hr : ∀ φ ∈ V.region.feet, ∀ e, IsUprightFoot φ e (r φ e)) {i : Fin C.count}
    (hx : x ∈ Ioo (L i.castSucc (0, y, 1)) (L i.succ (0, y, 0)))
    (hp : p ∈ V.region.trace {S.tube (0, y, x)}) :
    ∃ φ ∈ V.region.feet, ∃ e v, ‖v‖ ≤ b φ e ∧ φ e v = p := by
  have hC := C.isCrossing i
  have h1 : L i.castSucc (0, y, 1) ∈ Ioo (C.lower i) (C.crossing i y) := by
    simpa only [range, Fin.lastCases_castSucc] using
      h.mem_range (i.castSucc, true) y hy 1 ⟨by norm_num, le_rfl⟩
  have h2 : L i.succ (0, y, 0) ∈ Ioo (C.crossing i y) (C.upper i) :=
    h.mem_range (i.succ, false) y hy 0 ⟨le_rfl, by norm_num⟩
  have hl : L i.castSucc (0, y, 1) ∈ Icc (C.lower i) (C.upper i) :=
    ⟨h1.1.le, (h1.2.trans (h2.1.trans h2.2)).le⟩
  have hu : L i.succ (0, y, 0) ∈ Icc (C.lower i) (C.upper i) :=
    ⟨(h1.1.trans (h1.2.trans h2.1)).le, h2.2.le⟩
  have hx' : x ∈ Icc (C.lower i) (C.upper i) := ⟨hl.1.trans hx.1.le, hx.2.le.trans hu.2⟩
  have key : ∀ (k : Fin (C.count + 1)) (d e : Bool), C.side (k, d) = .inl (C.handle i, e) →
      L k (0, y, level d) ∈ Icc (C.lower i) (C.upper i) →
      radiusAt (C.foot i) (C.dist i) e (0, y, L k (0, y, level d)) ≤ b (C.handle i) e :=
    fun k d e hk hkl => by
      obtain ⟨h3, h4, h5⟩ := hab _ hC.mem_feet e
      have h6 := (cutRadius_mem (c := fun _ => S.radius) (φ := C.handle i) S.radius_mem e).1
      have h7 : b (C.handle i) e ≤ 2 := h5.le.trans (hδ _ _)
      obtain ⟨w, hw, hwd⟩ := h.exists_eq_apply hy (hr _ hC.mem_feet e) (by linarith) h4 h7 hk
      obtain ⟨v, hv, hvn, hvx⟩ := hC.exists_mem_trace hy hkl e
      have h8 := drawn_mem_trace (h.mem_free k y hy (level d) (by cases d <;> simp [level]))
      rw [← hwd] at h8
      rwa [← hvn, Region.eq_of_mem_trace_ball hC.mem_feet hv (hw.trans h7) hvx h8]
  obtain ⟨e, v, hv, hvn⟩ := hC.exists_eq hy hx' hp
  refine ⟨_, hC.mem_feet, e, v, hvn.trans_le ?_, hv⟩
  have hm := C.strictMonoOn_dist i hy
  by_cases he : e = C.foot i
  · have h3 := key i.succ false e (by rw [he]; rfl) hu
    rw [radiusAt, if_pos he] at h3 ⊢
    exact (hm hx' hu hx.2).le.trans h3
  · have h3 := key i.castSucc true e (by simp [side, Bool.eq_not.2 he]) hl
    have h4 := (hC.mem_trace.self_of_nhdsSet (0, y, _) ⟨rfl, hy, hl⟩).2.1.1
    rw [radiusAt, if_neg he] at h3 ⊢
    exact (inv_anti₀ (one_half_pos.trans h4) (hm hl hx' hx.1).le).trans h3

end IsArcs

/-- **Away from the coupons the parallels of the core lie in the boxes.** -/
theorem exists_mem_box (C : S.Crossings)
    (hr : ∀ φ ∈ V.region.feet, ∀ e, IsUprightFoot φ e (r φ e)) :
    ∃ δ > 0, ∀ a b, S.IsNear δ a b → ∀ L, C.IsArcs r a b L → ∀ ε Ψ, C.IsThin L ε Ψ →
      ∀ y ∈ Icc (0 : ℝ) 1, ∀ d p τ ν,
        V.region.IsFrame id (S.parallel (3 / 4 - y) (outward d)) p τ ν →
        (∀ φ ∈ V.region.feet, ∀ e v, ‖v‖ ≤ b φ e → φ e v ≠ p) →
        toCube V.height p ∉ S.box '' Icc 0 1 → ∃ k, toCube V.height p ∈ Ψ k '' Icc 0 1 := by
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ φ e, cutRadius (fun _ => S.radius) φ e + δ ≤ 2 := by
    have h1 := cutRadius_mem (c := fun _ => S.radius) (φ := 0) S.radius_mem
    refine ⟨min (2 - cutRadius (fun _ => S.radius) 0 false)
      (2 - cutRadius (fun _ => S.radius) 0 true),
      lt_min (sub_pos.2 (h1 false).2) (sub_pos.2 (h1 true).2), fun φ e => ?_⟩
    cases e
    · exact (add_le_add_right (min_le_left _ _) _).trans_eq (add_sub_cancel _ _)
    · exact (add_le_add_right (min_le_right _ _) _).trans_eq (add_sub_cancel _ _)
  refine ⟨δ, hδ0, fun a b hab L h ε Ψ hΨ y hy d p τ ν hp hfoot hbox => ?_⟩
  obtain ⟨i, z, k, hk, hkg, rfl, -, -⟩ := hp
  have h1 : k (z, 0) ∈ V.region.trace {S.tube (0, y, Int.fract (outward d * z))} := by
    have h2 : Periodic (fun s => slideTube (s, 3 / 4 - y)) 1 := fun s => slideTube_add_one s _
    have h3 := h2.sub_int_mul_eq ⌊outward d * z⌋ (x := outward d * z)
    rw [mul_one] at h3
    rw [tube, Int.fract]
    exact (congrArg (fun w => k (z, 0) ∈ V.region.trace {S.piece (w, 0)}) h3).mpr hkg.self_of_nhds
  have hcut : k (z, 0) ∈ V.cut (cutRadius fun _ => S.radius) := by
    refine OneHandlebody.mem_cut.2 ⟨(mem_outside.1 (Region.trace_subset _ h1)).1,
      fun φ hφ e v hv => ?_⟩
    obtain ⟨h3, h4, -⟩ := hab φ hφ e
    exact (h3.trans h4).trans (not_le.1 fun h5 => hfoot φ hφ e v h5 hv)
  rw [eq_drawn hcut h1] at hbox ⊢
  set x := Int.fract (outward d * z)
  have hx : ∀ n : ℤ, 1 / 8 < |x - n| := fun n => by
    by_contra! h2
    have h3 : 3 / 8 + y / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h4 : 1 / 2 + 4 * (x - n) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩
    exact hbox ⟨_, ⟨⟨by norm_num, h3.1, h4.1⟩, by norm_num, h3.2, h4.2⟩,
      (toCube_drawn hy (h2.trans (by norm_num))).symm⟩
  have hx0 : 1 / 8 < x := by
    have h2 := hx 0
    rwa [Int.cast_zero, sub_zero, abs_of_nonneg (Int.fract_nonneg _)] at h2
  have hx1 : x < 7 / 8 := by
    have h2 := hx 1
    rw [Int.cast_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Int.fract_lt_one _).le)] at h2
    linarith
  obtain ⟨l, hl⟩ : ∃ l, x ∈ Icc (L l (0, y, 0)) (L l (0, y, 1)) := by
    by_contra! h2
    have h3 : ∀ l, L l (0, y, 0) ≤ x := fun l => by
      induction l using Fin.induction with
      | zero =>
        rw [h.apply_zero hy]
        linarith
      | succ i ih =>
        by_contra! h4
        obtain ⟨φ, hφ, e, v, hv, hvk⟩ := h.exists_eq_of_mem_gap hy hab hδ hr
          ⟨not_le.1 fun h5 => h2 _ ⟨ih, h5⟩, h4⟩ h1
        exact hfoot φ hφ e v hv hvk
    refine h2 (Fin.last _) ⟨h3 _, ?_⟩
    rw [h.apply_last hy]
    linarith
  obtain ⟨w, hw, hwx⟩ := intermediate_value_Icc zero_le_one ((h.contDiff l).continuous.comp
    (f := fun w : ℝ => ((0 : ℝ), y, w)) (by fun_prop)).continuousOn hl
  have hq : ((1 / 2 : ℝ), y, w) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    ⟨⟨by norm_num, hy.1, hw.1⟩, by norm_num, hy.2, hw.2⟩
  refine ⟨l, _, hq, (hΨ.eq l _ hq).self_of_nhds.trans ?_⟩
  rw [comp_apply, comp_apply, thin, sub_self, mul_zero]
  exact congrArg (fun x => toCube V.height (S.drawn (0, y, x))) hwx

end Crossings

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

end
