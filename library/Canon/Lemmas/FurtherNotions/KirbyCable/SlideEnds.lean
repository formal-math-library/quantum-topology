/-
The ends of the arcs of a component between the coupons of a picture.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.CrossingFeet
import Canon.Lemmas.FurtherNotions.KirbyCable.CrossingOrder
import Canon.Lemmas.FurtherNotions.KirbyCable.SlidePoint
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideWidth

/-!
# The ends of the arcs

The component over which another one slides is divided into arcs between the coupons in the feet and
in the box of the slide.  Near the ends of the arcs the tube round the component runs through the
coordinates of these coupons.

## Main result

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.exists_end`.
-/

open Set Function Filter Topology RibbonGraphB FurtherNotions.KirbySlide FurtherNotions.KirbyCable
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

/-- Near a segment of parameters on which a function takes smaller and larger values than given ones
it takes the given values. -/
theorem eventually_exists_eq {R : ℝ × ℝ × ℝ → ℝ} {l u a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    {Y Z : Set ℝ} {g : ℝ → ℝ} (hg : Continuous g) {G : ℝ × ℝ × ℝ → Prop}
    (hR : ∀ y ∈ Y, ∀ x ∈ Icc l u, ∀ᶠ q in 𝓝 ((0 : ℝ), y, x), ContinuousAt R q ∧ G q)
    (h1 : ∀ y ∈ Y, ∀ z ∈ Z, R (0, y, a) < g z) (h2 : ∀ y ∈ Y, ∀ z ∈ Z, g z < R (0, y, b)) :
    ∀ᶠ q in 𝓝ˢ ({(0 : ℝ)} ×ˢ Y ×ˢ Z), ∃ x ∈ Icc l u, x ≠ a ∧ x ≠ b ∧ G (q.1, q.2.1, x) ∧
      R (q.1, q.2.1, x) = g q.2.2 := by
  rw [eventually_nhdsSet_iff_forall]
  rintro ⟨_, y, z⟩ ⟨rfl, hy, hz⟩
  have h3 : ∀ᶠ q in 𝓝 ((0 : ℝ), y, z), ∀ x ∈ Icc l u, ContinuousAt R (q.1, q.2.1, x) ∧
      G (q.1, q.2.1, x) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx =>
      (show ContinuousAt (fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1, q.1.2.1, q.2)) (((0 : ℝ), y, z), x) by
        fun_prop).eventually (hR y hy x hx)
  have h5 (x : ℝ) (hx : x ∈ Icc l u) : ContinuousAt (fun q : ℝ × ℝ × ℝ => R (q.1, q.2.1, x))
      ((0 : ℝ), y, z) :=
    ContinuousAt.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, x)) (hR y hy x hx).self_of_nhds.1
      (by fun_prop)
  have h6 : ContinuousAt (fun q : ℝ × ℝ × ℝ => g q.2.2) ((0 : ℝ), y, z) := by fun_prop
  filter_upwards [h3, (h5 a ha).eventually_lt h6 (h1 y hy z hz),
    h6.eventually_lt (h5 b hb) (h2 y hy z hz)] with q h7 h8 h9
  have h10 : uIcc a b ⊆ Icc l u := uIcc_subset_Icc ha hb
  obtain ⟨x, hx, e⟩ := intermediate_value_uIcc (f := fun x => R (q.1, q.2.1, x))
    (fun x hx => (ContinuousAt.comp (f := fun x : ℝ => (q.1, q.2.1, x)) (h7 x (h10 hx)).1
      (by fun_prop)).continuousWithinAt) (mem_uIcc_of_le h8.le h9.le)
  refine ⟨x, h10 hx, ?_, ?_, (h7 x (h10 hx)).2, e⟩
  · rintro rfl
    exact h8.ne e
  · rintro rfl
    exact h9.ne e.symm

/-- The radius at the height `z` near the end `d` of a box. -/
def endRadius (d : Bool) (a b z : ℝ) : ℝ :=
  boxRadius a b (1 / 6 + 5 / 2 * (outward (!d) * (z - level d)))

/-- The end of a box in the coordinates of a shell: a radius times a direction. -/
theorem shellBox_endMap (up d : Bool) (a b y η ε : ℝ) (q : ℝ × ℝ × ℝ) :
    shellBox up a b (endMap d up y η ε (q.1 + 1 / 2, q.2.1, q.2.2)) =
      endRadius d a b q.2.2 • boxDirection up
        (1 / 2 + ε * q.1, y + outward (xor d up) * (η * (q.2.1 - 3 / 4))) := by
  have e : q.1 + 1 / 2 - 1 / 2 = q.1 := by ring
  cases up
  · rw [shellBox, endRadius, if_neg Bool.false_ne_true, boxRadius_comm]
    simp only [endMap, e]
    congr 2
    simp only [level, outward, Bool.not_false, if_true, if_false, Bool.false_eq_true]
    ring
  · rw [shellBox, endRadius, if_pos rfl]
    simp only [endMap, e]
    congr 2
    simp only [level, outward, Bool.not_true, if_true, if_false, Bool.false_eq_true]
    ring

/-- The radius at the height `2`. -/
theorem boxRadius_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : boxRadius a b 2 = b ^ 2 / a := by
  rw [boxRadius, ← Real.exp_log (show 0 < b ^ 2 / a by positivity), Real.log_div (by positivity)
    ha.ne', Real.log_pow]
  congr 1
  push_cast
  ring

/-- Near the end of a box the radii lie between `c` and `M`. -/
theorem endRadius_mem {a b c M : ℝ} (hc : 0 < c) (ha : c < a) (hab : a < b)
    (hM : boxRadius a b 2 < M) {d : Bool} {z : ℝ} (hz : z ∈ endHeights d) :
    endRadius d a b z ∈ Ioo c M := by
  have h1 : 1 / 6 + 5 / 2 * (outward (!d) * (z - level d)) ∈ Ioo (0 : ℝ) 2 := by
    cases d <;> simp only [endHeights, outward, level, Bool.not_true, Bool.not_false, if_true,
      if_false, Bool.false_eq_true, mem_Icc] at hz ⊢ <;> constructor <;> linarith
  have h2 := strictMono_boxRadius (hc.trans ha) hab
  exact ⟨ha.trans ((boxRadius_zero (hc.trans ha) b).symm.trans_lt (h2 h1.1)), (h2 h1.2).trans hM⟩

/-- Small shells end before given radii. -/
theorem eventually_boxRadius_lt {c M : ℝ} (hc : 0 < c) (hM : c < M) : ∀ᶠ δ in 𝓝 (0 : ℝ),
    ∀ a b, c < a → a < b → b < c + δ → boxRadius a b 2 < M := by
  have h1 : Continuous fun δ : ℝ => (c + δ) ^ 2 / c := by fun_prop
  have h2 : (c + 0) ^ 2 / c < M := by
    rw [add_zero, sq, mul_div_assoc, div_self hc.ne', mul_one]
    exact hM
  filter_upwards [h1.continuousAt.eventually (gt_mem_nhds h2)] with δ hδ a b ha hab hb
  have h3 : 0 < a := hc.trans ha
  rw [boxRadius_two h3 (h3.trans hab)]
  refine lt_trans ?_ hδ
  have h4 : b ^ 2 < (c + δ) ^ 2 := by nlinarith
  exact (div_lt_div_of_pos_right h4 h3).trans
    (div_lt_div_of_pos_left ((sq_nonneg b).trans_lt h4) hc ha)

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide}

section Crossing

variable {φ : AttachingMap} {f : Bool} {p w l u : ℝ} {R : ℝ × ℝ × ℝ → ℝ}
  (h : S.IsCrossing φ f p w l u R)
include h

/-- The radius at the ends of a crossing. -/
theorem IsCrossing.radiusAt_lt {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (d : Bool) :
    radiusAt f R (if d then !f else f) (0, y, if d then u else l) <
        cutRadius (fun _ => S.radius) φ (if d then !f else f) ∧
      cutRadius (fun _ => S.radius) φ (if d then !f else f) <
        radiusAt f R (if d then !f else f) (0, y, if d then l else u) := by
  cases d
  · simp only [radiusAt, Bool.false_eq_true, if_false, if_true]
    exact ⟨h.lower_lt y hy, h.lt_upper y hy⟩
  · have h0 : 0 < R (0, y, l) := by
      have h1 := (h.mem_trace.self_of_nhdsSet (0, y, l) ⟨rfl, hy, left_mem_Icc.2 h.lt.le⟩).2.1.1
      linarith
    have h1 : 0 < cutRadius (fun _ => S.radius) φ f := by
      linarith [(cutRadius_mem (c := fun _ => S.radius) (φ := φ) S.radius_mem f).1]
    simp only [radiusAt, if_true, Bool.not_eq_self, if_false, cutRadius_not, Pi.inv_apply]
    exact ⟨inv_strictAnti₀ h1 (h.lt_upper y hy), inv_strictAnti₀ h0 (h.lower_lt y hy)⟩

/-- The ends of the arcs at the coupons in the feet. -/
theorem IsCrossing.eventually_end (hw : outward (V.legSide φ) * |w| = w) (d : Bool) {r a b : ℝ}
    (hr : IsUprightFoot φ (if d then !f else f) r)
    (ha : cutRadius (fun _ => S.radius) φ (if d then !f else f) < a) (hab : a < b)
    (hb : ∀ y ∈ Icc (0 : ℝ) 1,
      boxRadius a b 2 < radiusAt f R (if d then !f else f) (0, y, if d then l else u)) :
    ∀ᶠ q in 𝓝ˢ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ endHeights d), ∃ x ∈ Ioo l u,
      (q.1, q.2.1, x) ∈ S.free ∧ cutRadius (fun _ => S.radius) φ (if d then !f else f) <
        radiusAt f R (if d then !f else f) (q.1, q.2.1, x) ∧
      toCube V.height (S.drawn (q.1, q.2.1, x)) = toCube V.height (φ (if d then !f else f) 0 + r •
        shellBox (V.legSide φ) a b (endMap d (V.legSide φ) (if d then 1 - p else p) |w| (1 / 4)
          (q.1 + 1 / 2, q.2.1, q.2.2))) := by
  have hl : l ∈ Icc l u := left_mem_Icc.2 h.lt.le
  have hu : u ∈ Icc l u := right_mem_Icc.2 h.lt.le
  set e := if d then !f else f with he
  have hc : 0 < cutRadius (fun _ => S.radius) φ e := by
    linarith [(cutRadius_mem (c := fun _ => S.radius) (φ := φ) S.radius_mem e).1]
  have hg : Continuous (endRadius d a b) := (contDiff_boxRadius a b).continuous.comp (by fun_prop)
  have h1 := eventually_exists_eq (Z := endHeights d) (a := if d then u else l)
    (b := if d then l else u) (by split_ifs <;> assumption) (by split_ifs <;> assumption) hg
    (fun y hy x hx => (h.eventually_foot e hy hx).mono fun q hq => ⟨hq.1.continuousAt, hq.2⟩)
    (fun y hy z hz => (h.radiusAt_lt hy d).1.trans (endRadius_mem hc ha hab (hb y hy) hz).1)
    (fun y hy z hz => (endRadius_mem hc ha hab (hb y hy) hz).2)
  have h2 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝ˢ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ endHeights d),
      cutRadius (fun _ => S.radius) φ e < endRadius d a b q.2.2 :=
    (IsOpen.mem_nhdsSet (isOpen_lt continuous_const (hg.comp (by fun_prop)))).2 fun q hq =>
      (endRadius_mem hc ha hab (hb q.2.1 hq.2.1) hq.2.2).1
  have h3 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝ˢ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ endHeights d),
      |q.1| < 1 ∧ |3 / 4 - q.2.1| < 1 := by
    have h4 : IsOpen {q : ℝ × ℝ × ℝ | |q.1| < 1} := isOpen_lt (by fun_prop) continuous_const
    have h5 : IsOpen {q : ℝ × ℝ × ℝ | |3 / 4 - q.2.1| < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    refine (h4.inter h5).mem_nhdsSet.2 fun q hq => ⟨?_, ?_⟩
    · show |q.1| < 1
      rw [show q.1 = 0 from hq.1]
      simp
    · have h6 : q.2.1 ∈ Icc (0 : ℝ) 1 := hq.2.1
      show |3 / 4 - q.2.1| < 1
      exact abs_lt.2 ⟨by linarith [h6.2], by linarith [h6.1]⟩
  filter_upwards [h1, h2, h3] with q ⟨x, hx, hxa, hxb, ⟨hR, ht⟩, e1⟩ h4 ⟨h5, h6⟩
  have hx' : x ∈ Ioo l u := by
    cases d
    · exact ⟨lt_of_le_of_ne hx.1 hxa.symm, lt_of_le_of_ne hx.2 hxb⟩
    · exact ⟨lt_of_le_of_ne hx.1 hxb.symm, lt_of_le_of_ne hx.2 hxa⟩
  rw [← e1] at h4
  have h7 : ‖mirror e (radiusAt f R e (q.1, q.2.1, x) • boxDirection (V.legSide φ)
      (1 / 2 + q.1 / 4, placeAt f p w e q.2.1))‖ = radiusAt f R e (q.1, q.2.1, x) := by
    rw [norm_mirror, norm_smul, norm_boxDirection, mul_one,
      Real.norm_of_nonneg (by linarith [hR.1])]
  have hρ : V.IsCut (cutRadius fun _ => S.radius) := isCut_cutRadius fun _ _ => S.radius_mem
  have h8 := apply_mem_cut hρ h.mem_feet (h7.trans_le hR.2.le) (h4.trans_eq h7.symm) ht.1.1
  refine ⟨x, hx', ⟨h5, h6, ⟨?_, ?_⟩, ?_⟩, h4, ?_⟩
  · linarith [h.lower_mem.1, hx.1]
  · linarith [h.upper_mem.2, hx.2]
  · have h9 : S.tube (q.1, q.2.1, x) ∈
        V.region.point (S.tube 0) '' V.cut (cutRadius fun _ => S.radius) :=
      ⟨_, h8, (Region.mem_trace_iff_point ht.1).1 ht⟩
    rwa [image_cut S.radius_mem] at h9
  have h9 : (if d then 1 - p else p) + outward (xor d (V.legSide φ)) * (|w| * (q.2.1 - 3 / 4)) =
      placeAt f p w e q.2.1 := by
    cases d
    · simp only [he, placeAt, Bool.false_eq_true, if_false, if_true, Bool.false_xor]
      linear_combination (q.2.1 - 3 / 4) * hw
    · have h10 : outward (xor true (V.legSide φ)) = -outward (V.legSide φ) := by
        cases V.legSide φ <;> simp [outward]
      simp only [he, placeAt, if_true, Bool.not_eq_self, if_false, h10]
      linear_combination (3 / 4 - q.2.1) * hw
  rw [← eq_drawn h8 ht, shellBox_endMap, h9, ← e1, show (1 / 4 * q.1 : ℝ) = q.1 / 4 by ring,
    hr.2 _ (mem_closedBall_zero_iff.2 (h7.trans_le hR.2.le)), mirror_mirror]

end Crossing

/-- A continuous function on the unit interval that is larger than a number is larger than a larger
number. -/
theorem exists_lt_of_continuousOn {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1)) {c : ℝ}
    (h : ∀ y ∈ Icc (0 : ℝ) 1, c < F y) : ∃ M, c < M ∧ ∀ y ∈ Icc (0 : ℝ) 1, M ≤ F y := by
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hF
  exact ⟨F y, h y hy, fun z hz => hmin hz⟩

namespace Crossings

variable (C : S.Crossings)

include C in
/-- The ends of the arcs at the coupon in the box. -/
theorem eventually_box (r a b : AttachingMap → Bool → ℝ) (d : Bool) :
    ∀ᶠ q in 𝓝ˢ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ endHeights d),
      ∃ x ∈ (if d then Ioo (437 / 500 : ℝ) 1 else Ioo 0 (63 / 500)), (q.1, q.2.1, x) ∈ S.free ∧
        toCube V.height (S.drawn (q.1, q.2.1, x)) = sideChart S r a b (.inr !d)
          (endMap d (!d) (3 / 4) (1 / 2) 1 (q.1 + 1 / 2, q.2.1, q.2.2)) := by
  set P : ℝ × ℝ × ℝ → ℝ := fun q =>
    level d + outward (!d) * (1 / 18 + 5 / 24 * (outward (!d) * (q.2.2 - level d))) with hP
  have hPc : Continuous P := by fun_prop
  have hI : ∀ q ∈ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ endHeights d : Set (ℝ × ℝ × ℝ)),
      P q ∈ (if d then Ioo (437 / 500 : ℝ) 1 else Ioo 0 (63 / 500)) ∧
        |P q - level d| < 139 / 1100 := by
    rintro q ⟨-, -, hz⟩
    rw [abs_lt]
    cases d <;> simp only [endHeights, outward, level, Bool.not_true, Bool.not_false, if_true,
      if_false, Bool.false_eq_true, mem_Icc, mem_Ioo, hP] at hz ⊢ <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hz.1, hz.2]
  have h01 : (if d then Ioo (437 / 500 : ℝ) 1 else Ioo 0 (63 / 500)) ⊆ Ioo 0 1 := by
    cases d
    · exact Ioo_subset_Ioo_right (by norm_num)
    · exact Ioo_subset_Ioo_left (by norm_num)
  have hfree : ∀ q ∈ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ endHeights d : Set (ℝ × ℝ × ℝ)),
      (q.1, q.2.1, P q) ∈ S.free := by
    rintro q hq
    have h1 := (hI q hq).1
    obtain ⟨hq1, hy, -⟩ := id hq
    have hq1 : q.1 = 0 := hq1
    rw [hq1]
    refine ⟨by simp, abs_lt.2 ⟨?_, ?_⟩, h01 h1, fun hp => ?_⟩
    · show -1 < 3 / 4 - q.2.1
      linarith [hy.2]
    · show 3 / 4 - q.2.1 < 1
      linarith [hy.1]
    obtain ⟨i, hi⟩ := C.exists_mem _ hy _ (h01 h1) hp
    have h2 := (C.isCrossing i).lower_mem.1
    have h3 := (C.isCrossing i).upper_mem.2
    cases d
    · exact (h2.trans hi.1).not_gt h1.2
    · exact (hi.2.trans h3).not_gt h1.1
  have hU : IsOpen {q : ℝ × ℝ × ℝ | (q.1, q.2.1, P q) ∈ S.free ∧
      P q ∈ (if d then Ioo (437 / 500 : ℝ) 1 else Ioo 0 (63 / 500)) ∧
      |P q - level d| < 139 / 1100 ∧ |q.1| < 1 ∧ q.2.1 ∈ Ioo (-1 / 4 : ℝ) (7 / 4)} := by
    have h1 : IsOpen {q | (q.1, q.2.1, P q) ∈ S.free} := isOpen_free.preimage (by fun_prop)
    have h2 : IsOpen {q | |P q - level d| < 139 / 1100} := isOpen_lt (by fun_prop) continuous_const
    have h3 : IsOpen {q : ℝ × ℝ × ℝ | |q.1| < 1} := isOpen_lt (by fun_prop) continuous_const
    have h4 : IsOpen {q : ℝ × ℝ × ℝ | q.2.1 ∈ Ioo (-1 / 4 : ℝ) (7 / 4)} :=
      isOpen_Ioo.preimage (by fun_prop)
    refine h1.inter (IsOpen.inter ?_ (h2.inter (h3.inter h4)))
    cases d <;> exact isOpen_Ioo.preimage hPc
  filter_upwards [hU.mem_nhdsSet.2 fun q hq => ⟨hfree q hq, (hI q hq).1, (hI q hq).2,
    (by rw [show q.1 = 0 from hq.1]; simp), by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩]
    with q ⟨h1, h2, h3, h4, h5⟩
  refine ⟨P q, h2, h1, ?_⟩
  have h6 := drawn_eq_slidePoint (S := S) (q := (q.1, q.2.1, P q)) h4.le (Ioo_subset_Icc_self h5)
    (n := if d then 1 else 0) (by
      refine (le_of_eq ?_).trans h3.le
      cases d <;> simp [level])
  rw [h6]
  show _ = toCube V.height (slidePoint S.centre S.scale _)
  congr 2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [endMap]
    ring
  · cases d <;> simp only [endMap, outward, Bool.not_true, Bool.not_false, Bool.xor_false,
      Bool.xor_true, if_true] <;> ring
  · cases d <;> simp only [endMap, outward, level, hP, Bool.not_true, Bool.not_false, if_true,
      if_false, Bool.false_eq_true, Int.cast_zero, Int.cast_one] <;> ring

/-- Small shells end before the ends of the crossings. -/
theorem eventually_near (i : Fin C.count) (d : Bool) : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ a b, S.IsNear δ a b →
    ∀ y ∈ Icc (0 : ℝ) 1, boxRadius (a (C.handle i) (if d then !C.foot i else C.foot i))
        (b (C.handle i) (if d then !C.foot i else C.foot i)) 2 <
      radiusAt (C.foot i) (C.dist i) (if d then !C.foot i else C.foot i)
        (0, y, if d then C.lower i else C.upper i) := by
  have h := C.isCrossing i
  have hx : (if d then C.lower i else C.upper i) ∈ Icc (C.lower i) (C.upper i) := by
    split_ifs
    exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  set e := if d then !C.foot i else C.foot i
  have hc : 0 < cutRadius (fun _ => S.radius) (C.handle i) e := by
    linarith [(cutRadius_mem (c := fun _ => S.radius) (φ := C.handle i) S.radius_mem e).1]
  obtain ⟨M, hM, h1⟩ := exists_lt_of_continuousOn (fun y hy =>
    (ContinuousAt.comp (f := fun y : ℝ => ((0 : ℝ), y, if d then C.lower i else C.upper i))
      (h.eventually_foot e hy hx).self_of_nhds.1.continuousAt
        (by fun_prop)).continuousWithinAt) fun y hy => (h.radiusAt_lt hy d).2
  filter_upwards [eventually_boxRadius_lt hc hM] with δ h3 a b hab y hy
  have h5 := hab _ h.mem_feet e
  exact (h3 _ _ h5.1 h5.2.1 h5.2.2).trans_le (h1 y hy)

/-- **Near the ends of the arcs the tube runs through the coordinates of the coupons.** -/
theorem exists_end {r : AttachingMap → Bool → ℝ} (hup : ∀ φ ∈ V.region.feet, IsUpright φ)
    (hr : ∀ φ ∈ V.region.feet, ∀ e, IsUprightFoot φ e (r φ e)) :
    ∃ δ > 0, ∀ a b, S.IsNear δ a b → ∀ x : Fin (C.count + 1) × Bool,
      (∀ᶠ q in 𝓝ˢ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ endHeights x.2), ∃ p, (q.1, q.2.1, p) ∈ S.free ∧
        toCube V.height (S.drawn (q.1, q.2.1, p)) = C.endChart r a b x q) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ endHeights x.2, ∃ p ∈ C.range x y,
        toCube V.height (S.drawn (0, y, p)) = C.endChart r a b x (0, y, z) := by
  obtain ⟨δ, hδ, h0⟩ := (eventually_mem_nhdsWithin.and ((eventually_all.2 fun i =>
    eventually_all.2 (C.eventually_near i)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  refine ⟨δ, hδ, fun a b hab ⟨k, d⟩ => ?_⟩
  have hw (i : Fin C.count) : outward (V.legSide (C.handle i)) * |C.width i| = C.width i := by
    have h1 := (C.isCrossing i).width_pos hup
    generalize V.legSide (C.handle i) = d at h1 ⊢
    cases d <;> simp only [outward, if_true, if_false, Bool.false_eq_true, one_mul, neg_mul,
      neg_pos] at h1 ⊢
    · rw [abs_of_neg h1, neg_neg]
    · exact abs_of_pos h1
  have hi (i : Fin C.count) (d : Bool) := (C.isCrossing i).eventually_end (hw i) d
    (hr _ (C.isCrossing i).mem_feet _) (hab _ (C.isCrossing i).mem_feet _).1
    (hab _ (C.isCrossing i).mem_feet _).2.1 (h0 i d a b hab)
  cases d
  · refine Fin.cases ?_ (fun i => ?_) k
    · have h := C.eventually_box r a b false
      refine ⟨h.mono fun q ⟨p, _, h1, h2⟩ => ⟨p, h1, h2⟩, fun y hy z hz => ?_⟩
      obtain ⟨p, hp, -, h2⟩ := h.self_of_nhdsSet (0, y, z) ⟨rfl, hy, hz⟩
      exact ⟨p, hp, h2⟩
    · refine ⟨(hi i false).mono fun q ⟨p, _, h1, _, h2⟩ => ⟨p, h1, h2⟩, fun y hy z hz => ?_⟩
      obtain ⟨p, hp, -, h2, h3⟩ := (hi i false).self_of_nhdsSet (0, y, z) ⟨rfl, hy, hz⟩
      have hc := C.crossing_mem i hy
      simp only [radiusAt, Bool.false_eq_true, if_false, if_true] at h2
      exact ⟨p, ⟨((C.strictMonoOn_dist i hy).lt_iff_lt (Ioo_subset_Icc_self hc.1)
        (Ioo_subset_Icc_self hp)).1 (hc.2.trans_lt h2), hp.2⟩, h3⟩
  · refine Fin.lastCases ?_ (fun i => ?_) k
    · have h := C.eventually_box r a b true
      simp only [endChart, side, endPlace, endWidth, range, Fin.lastCases_last]
      refine ⟨h.mono fun q ⟨p, _, h1, h2⟩ => ⟨p, h1, h2⟩, fun y hy z hz => ?_⟩
      obtain ⟨p, hp, -, h2⟩ := h.self_of_nhdsSet (0, y, z) ⟨rfl, hy, hz⟩
      exact ⟨p, hp, h2⟩
    · simp only [endChart, side, endPlace, endWidth, range, Fin.lastCases_castSucc]
      refine ⟨(hi i true).mono fun q ⟨p, _, h1, _, h2⟩ => ⟨p, h1, h2⟩, fun y hy z hz => ?_⟩
      obtain ⟨p, hp, -, h2, h3⟩ := (hi i true).self_of_nhdsSet (0, y, z) ⟨rfl, hy, hz⟩
      have hc := C.crossing_mem i hy
      have h4 := ((C.isCrossing i).mem_trace.self_of_nhdsSet (0, y, p)
        ⟨rfl, hy, Ioo_subset_Icc_self hp⟩).2.1.1
      simp only [radiusAt, if_true, Bool.not_eq_self, if_false, cutRadius_not, Pi.inv_apply] at h2
      rw [inv_lt_inv₀ (by linarith [(cutRadius_mem (c := fun _ => S.radius) (φ := C.handle i)
        S.radius_mem (C.foot i)).1]) (by linarith)] at h2
      exact ⟨p, ⟨hp.1, ((C.strictMonoOn_dist i hy).lt_iff_lt (Ioo_subset_Icc_self hp)
        (Ioo_subset_Icc_self hc.1)).1 (h2.trans_eq hc.2.symm)⟩, h3⟩

end Crossings

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

end
