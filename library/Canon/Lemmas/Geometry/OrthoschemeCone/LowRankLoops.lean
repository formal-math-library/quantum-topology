/-
Short loops in the slices of intervals of rank at most three.
-/
import Canon.Lemmas.Geometry.CATZero.ShortLoop
import Canon.Lemmas.Geometry.OrthoschemeCone.SliceAngle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Short loops in slices of rank at most three

For an interval of rank at most two the unit points of the slice have one coordinate vector, so
none of them move. In rank three the directions are those of the graph of comparable pairs of
middle elements with edges of length `π / 3`. Along a short loop the cosine of three times the
angle is that of three times the time, and consecutive edges differ, so a short loop is a cycle
of four edges.

## Main results

* `Geometry.OrthoschemeCone.not_isShortLoop_of_rank_le`: no short loops in rank at most three
  without two middle pairs with all four comparisons.
-/

open Set Function Filter Topology Real

namespace Geometry.OrthoschemeCone

variable {P : Type*} [PartialOrder P] [Fintype P] {N : ℕ} {r : P → ℕ} {a b : P}

section Loop

variable {hr : StrictMono r} {hN : ∀ z, r z ≤ N} {θ : ℝ} {ζ : ℝ → Slice N r a b}
  (hζ : (sliceRadial hr hN).IsShortLoop θ ζ)
include hζ

/-- The points of a short loop have coordinates of length one. -/
theorem norm_vec_shortLoop (t : ℝ) : ‖vec (ζ t).1‖ = 1 := by
  rw [← dist_sliceRadial_origin hr hN, hζ.norm_eq_one]

/-- Near each time a short loop shares a chamber with its point and turns at unit speed. -/
theorem exists_joined_inner_eq (t : ℝ) :
    ∃ δ > 0, δ ≤ 1 ∧ (∀ h, |h| < δ → Joined (ζ (t + h)).1 (ζ t).1 ∧
      inner ℝ (vec (ζ (t + h)).1) (vec (ζ t).1) = cos h ∧
      dist (ζ (t + h)) (ζ t) ≤ |h|) ∧
      ∀ h, 0 < h → h < δ → dist (ζ (t + h)) (ζ (t - h)) ≠ 0 := by
  obtain ⟨δ, hδ, hd⟩ := hζ.dist_eq t
  obtain ⟨η, hη, hj⟩ := exists_forall_joined hr hN (ζ t).1
  refine ⟨min δ (min η 1), lt_min hδ (lt_min hη one_pos),
    (min_le_right _ _).trans (min_le_right _ _), fun h hh => ?_, fun h h0 hh he => ?_⟩
  · obtain ⟨hhδ, hhη, -⟩ := lt_min_iff.1 hh |>.imp_right lt_min_iff.1
    have e := hd (t + h) (by simpa [Real.dist_eq] using hhδ) t (Metric.mem_ball_self hδ)
    rw [add_sub_cancel_left] at e
    have hle : dist (ζ (t + h)) (ζ t) ≤ |h| := abs_le_of_sq_le_sq (by
      rw [e, sq_abs]
      linarith [one_sub_sq_div_two_le_cos (x := h)]) (abs_nonneg h) |> (le_abs_self _).trans
    have hjoin := (hj (ζ (t + h)).1 (by
      rw [dist_comm]; exact hle.trans_lt hhη)).symm
    refine ⟨hjoin, ?_, hle⟩
    rw [Subtype.dist_eq, dist_eq_of_joined hjoin, norm_sub_sq_real, norm_vec_shortLoop hζ,
      norm_vec_shortLoop hζ] at e
    linarith
  · obtain ⟨hhδ, -, hh1⟩ := lt_min_iff.1 hh |>.imp_right lt_min_iff.1
    have e := hd (t + h) (by simpa [Real.dist_eq, abs_of_pos h0] using hhδ) (t - h)
      (by simpa [Real.dist_eq, abs_of_pos h0] using hhδ)
    rw [he, show t + h - (t - h) = 2 * h by ring] at e
    have := (cos_eq_one_iff_of_lt_of_lt (x := 2 * h) (by linarith [pi_pos])
      (by linarith [pi_gt_three])).1 (by linarith)
    linarith

/-- A short loop is continuous. -/
theorem continuous_shortLoop : Continuous ζ :=
  continuous_iff_continuousAt.2 fun t => Metric.continuousAt_iff.2 fun ε hε => by
    obtain ⟨δ, hδ, -, hd, -⟩ := exists_joined_inner_eq hζ t
    refine ⟨min δ ε, lt_min hδ hε, fun {u} hu => ?_⟩
    rw [Real.dist_eq] at hu
    have h := (hd (u - t) (hu.trans_le (min_le_left _ _))).2.2
    rw [add_sub_cancel] at h
    exact h.trans_lt (hu.trans_le (min_le_right _ _))

/-- In rank at most two there are no short loops. -/
theorem not_shortLoop_of_rank_le_two (hk : r b ≤ r a + 2) : False := by
  obtain ⟨δ, hδ, hδ1, hd, -⟩ := exists_joined_inner_eq hζ 0
  obtain ⟨-, hcos, -⟩ := hd (δ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  have key : ∀ t, tail r (r a + 2) (ζ t).1.weight = 0 ∧ tail r (r a + 1) (ζ t).1.weight =
      -tail r (r a) (ζ t).1.weight ∧ tail r (r a) (ζ t).1.weight ^ 2 = 1 / 2 ∧
      0 ≤ tail r (r a) (ζ t).1.weight := fun t => by
    have h2 := tail_eq_zero_of_le hr (ζ t).1 (i := r a + 2) hk
    have hs := tail_add_tail_add_tail hr hN (by omega) (ζ t)
    have hn := inner_vec_eq hr hN (by omega) (ζ t).1 (ζ t).1
    rw [real_inner_self_eq_norm_sq, norm_vec_shortLoop hζ, h2] at hn
    rw [h2, add_zero] at hs
    have hB : tail r (r a + 1) (ζ t).1.weight = -tail r (r a) (ζ t).1.weight := by linarith
    rw [hB] at hn
    refine ⟨h2, hB, by linear_combination (-(1 / 2 : ℝ)) * hn, ?_⟩
    rcases le_or_gt (r b) (r a + 1) with hb | hb
    · rw [tail_eq_zero_of_le hr (ζ t).1 hb, add_zero] at hs
      exact hs.ge
    · linarith [tail_succ_le (ζ t).1 (i := r a) hb]
  obtain ⟨u2, u1, us, u0⟩ := key (0 + δ / 2)
  obtain ⟨v2, v1, vs, v0⟩ := key 0
  have e := (sq_eq_sq₀ u0 v0).1 (us.trans vs.symm)
  rw [inner_vec_eq hr hN (by omega), u2, u1, v2, v1, e] at hcos
  have := (cos_eq_one_iff_of_lt_of_lt (x := δ / 2) (by linarith [pi_pos])
    (by linarith [pi_gt_three])).1 (by nlinarith)
  linarith

end Loop

section LoopThree

variable {hr : StrictMono r} {hN : ∀ z, r z ≤ N} (hk : r b = r a + 3) {θ : ℝ}
  {ζ : ℝ → Slice N r a b} (hζ : (sliceRadial hr hN).IsShortLoop θ ζ)
include hk hζ

/-- Near a time the angle moves at unit speed, reflected at the ends, and the chamber changes
only at the ends. -/
theorem exists_step (t : ℝ) : ∃ δ > 0,
    (∀ h, |h| < δ → Joined (ζ (t + h)).1 (ζ t).1) ∧
    ∀ h, 0 < h → h < δ →
      cos (3 * sliceAngle (ζ (t + h))) + cos (3 * sliceAngle (ζ (t - h))) =
          2 * cos (3 * h) * cos (3 * sliceAngle (ζ t)) ∧
      (sliceAngle (ζ t) = 0 → sliceAngle (ζ (t + h)) = h ∧ sliceAngle (ζ (t - h)) = h) ∧
      (sliceAngle (ζ t) = π / 3 →
        sliceAngle (ζ (t + h)) = π / 3 - h ∧ sliceAngle (ζ (t - h)) = π / 3 - h) ∧
      (0 < sliceAngle (ζ t) → sliceAngle (ζ t) < π / 3 →
        sliceAngle (ζ (t + h)) + sliceAngle (ζ (t - h)) = 2 * sliceAngle (ζ t)) ∧
      dist (ζ (t + h)) (ζ (t - h)) ≠ 0 := by
  obtain ⟨δ, hδ, hδ1, hd, hne⟩ := exists_joined_inner_eq hζ t
  set φ := fun u => sliceAngle (ζ u)
  have hmem : ∀ u, 0 ≤ φ u ∧ φ u ≤ π / 3 := fun u =>
    (sliceAngle_spec hr hN hk (norm_vec_shortLoop hζ u)).1
  have habs : ∀ h, |h| < δ → |φ (t + h) - φ t| = |h| := fun h hh => by
    have e := (hd h hh).2.1
    rw [inner_vec_eq_cos_sliceAngle hr hN hk (norm_vec_shortLoop hζ _)
      (norm_vec_shortLoop hζ t), ← cos_abs, ← cos_abs h] at e
    refine injOn_cos ⟨abs_nonneg _, ?_⟩ ⟨abs_nonneg _, by linarith [pi_gt_three]⟩ e
    rw [abs_le]
    constructor <;> linarith [hmem t, hmem (t + h), pi_pos]
  set η := if 0 < φ t ∧ φ t < π / 3 then min δ (min (φ t) (π / 3 - φ t)) else δ with hηdef
  have hη : 0 < η := by
    simp only [hηdef]
    split_ifs with hc
    · exact lt_min hδ (lt_min hc.1 (sub_pos.2 hc.2))
    · exact hδ
  have hηle : η ≤ δ := by
    simp only [hηdef]
    split_ifs <;> simp
  refine ⟨η, hη, fun h hh => (hd h (hh.trans_le hηle)).1, fun h h0 hh => ?_⟩
  have hhδ := hh.trans_le hηle
  have hp := habs h (by rwa [abs_of_pos h0])
  have hm := habs (-h) (by rwa [abs_neg, abs_of_pos h0])
  rw [abs_neg, ← sub_eq_add_neg, abs_of_pos h0] at hm
  rw [abs_of_pos h0] at hp
  have hdne := hne h h0 hhδ
  have hsum : 0 < φ t → φ t < π / 3 → φ (t + h) + φ (t - h) = 2 * φ t := fun h₁ h₂ => by
    have hsmall : h < φ t ∧ h < π / 3 - φ t := by
      rw [hηdef, if_pos ⟨h₁, h₂⟩] at hh
      exact lt_min_iff.1 (lt_min_iff.1 hh).2
    rcases abs_eq h0.le |>.1 hp with hp | hp <;> rcases abs_eq h0.le |>.1 hm with hm | hm
    case inl.inr => linarith
    case inr.inl => linarith
    all_goals
      exfalso
      have hj₁ := (hd h (by rwa [abs_of_pos h0])).1
      have hj₂ := (hd (-h) (by rwa [abs_neg, abs_of_pos h0])).1
      rw [← sub_eq_add_neg] at hj₂
      refine hdne (dist_eq_zero_of_sliceAngle_eq hr hN hk (norm_vec_shortLoop hζ _)
        (norm_vec_shortLoop hζ _) (show φ (t + h) = φ (t - h) by linarith) fun z hz hzb => ?_)
      rcases rank_eq_or_eq hr hk hz hzb with e | e
      · obtain ⟨x, hx, hxr⟩ :=
          exists_weight_of_sliceAngle_lt hr hN hk (norm_vec_shortLoop hζ t) h₂
        obtain ⟨x', hx', hxr'⟩ := exists_weight_of_sliceAngle_lt hr hN hk
          (norm_vec_shortLoop hζ (t + h)) (show φ (t + h) < π / 3 by linarith [hsmall.2])
        rw [hj₂.eq_of_rank_eq hr hz hx (e.trans hxr.symm),
          ← hj₁.eq_of_rank_eq hr hx' hx (hxr'.trans hxr.symm)]
        exact hx'
      · obtain ⟨y, hy, hyr⟩ :=
          exists_weight_of_sliceAngle_pos hr hN hk (norm_vec_shortLoop hζ t) h₁
        obtain ⟨y', hy', hyr'⟩ := exists_weight_of_sliceAngle_pos hr hN hk
          (norm_vec_shortLoop hζ (t + h)) (show 0 < φ (t + h) by linarith [hsmall.1])
        rw [hj₂.eq_of_rank_eq hr hz hy (e.trans hyr.symm),
          ← hj₁.eq_of_rank_eq hr hy' hy (hyr'.trans hyr.symm)]
        exact hy'
  have hbot : φ t = 0 → φ (t + h) = h ∧ φ (t - h) = h := fun h₁ => by
    rw [h₁, sub_zero, abs_of_nonneg (hmem _).1] at hp hm
    exact ⟨hp, hm⟩
  have htop : φ t = π / 3 → φ (t + h) = π / 3 - h ∧ φ (t - h) = π / 3 - h := fun h₁ => by
    rw [h₁, abs_of_nonpos (sub_nonpos.2 (hmem _).2)] at hp hm
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, hbot, htop, hsum, hdne⟩
  show cos (3 * φ (t + h)) + cos (3 * φ (t - h)) = 2 * cos (3 * h) * cos (3 * φ t)
  rcases (hmem t).1.eq_or_lt with h₁ | h₁
  · obtain ⟨e, e'⟩ := hbot h₁.symm
    rw [e, e', ← h₁, mul_zero, cos_zero]
    ring
  rcases (hmem t).2.eq_or_lt with h₂ | h₂
  · obtain ⟨e, e'⟩ := htop h₂
    rw [e, e', h₂, mul_sub, show 3 * (π / 3) = π by ring, cos_pi, cos_pi_sub]
    ring
  have e := hsum h₁ h₂
  have hcos : cos (3 * h) = cos (3 * (φ (t + h) - φ t)) := by
    rw [← cos_abs (3 * (φ (t + h) - φ t)), abs_mul, hp, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [hcos, show 3 * φ (t + h) = 3 * φ t + 3 * (φ (t + h) - φ t) by ring,
    show 3 * φ (t - h) = 3 * φ t - 3 * (φ (t + h) - φ t) by linarith, cos_add, cos_sub]
  ring

omit hk in
/-- The angle is continuous along a short loop. -/
theorem continuous_sliceAngle_shortLoop : Continuous fun t => sliceAngle (ζ t) :=
  continuous_arccos.comp (continuous_const.mul (continuous_finsetSum _ fun z _ => by
    split_ifs
    · exact (continuous_weight hr hN z).comp
        (continuous_subtype_val.comp (continuous_shortLoop hζ))
    · exact continuous_const))

/-- Some time is on the ray of a first rank. -/
theorem exists_sliceAngle_eq_zero : ∃ t, sliceAngle (ζ t) = 0 := by
  set φ := fun u => sliceAngle (ζ u)
  have hper : Periodic φ (2 * θ) := fun t => congrArg sliceAngle (hζ.periodic t)
  have hc := continuous_sliceAngle_shortLoop hζ
  obtain ⟨_, ⟨t, rfl⟩, hmin⟩ := (Function.Periodic.compact_of_continuous hper
    (mul_ne_zero two_ne_zero hζ.pos.ne') hc).exists_isLeast (range_nonempty φ)
  refine ⟨t, ?_⟩
  by_contra hne
  obtain ⟨δ, hδ, -, hstep⟩ := exists_step hk hζ t
  obtain ⟨ε, hε, hε1, hd, -⟩ := exists_joined_inner_eq hζ t
  set h := min δ ε / 2 with hhdef
  have hh : 0 < h := half_pos (lt_min hδ hε)
  have hhδ : h < δ := by rw [hhdef]; linarith [min_le_left δ ε]
  have hhε : h < ε := by rw [hhdef]; linarith [min_le_right δ ε]
  obtain ⟨-, -, htop, hsum, -⟩ := hstep h hh hhδ
  have hmem := (sliceAngle_spec hr hN hk (norm_vec_shortLoop hζ t)).1
  have h₁ : φ t ≤ φ (t + h) := hmin ⟨_, rfl⟩
  have h₂ : φ t ≤ φ (t - h) := hmin ⟨_, rfl⟩
  simp only [φ] at h₁ h₂ hne
  rcases hmem.2.eq_or_lt with h₃ | h₃
  · linarith [(htop h₃).1]
  · have he : sliceAngle (ζ (t + h)) = sliceAngle (ζ t) := by
      linarith [hsum (lt_of_le_of_ne hmem.1 (Ne.symm hne)) h₃]
    obtain ⟨-, hcos, -⟩ := hd h (by rwa [abs_of_pos hh])
    rw [inner_vec_eq_cos_sliceAngle hr hN hk (norm_vec_shortLoop hζ _) (norm_vec_shortLoop hζ t),
      he, sub_self, cos_zero] at hcos
    have := (cos_eq_one_iff_of_lt_of_lt (x := h) (by linarith [pi_pos])
      (by linarith [pi_gt_three])).1 hcos.symm
    linarith

/-- From a time on the ray of a first rank the angle follows the time. -/
theorem cos_three_mul_sliceAngle {t₀ : ℝ} (h₀ : sliceAngle (ζ t₀) = 0) {s : ℝ} (hs : 0 ≤ s) :
    cos (3 * sliceAngle (ζ (t₀ + s))) = cos (3 * s) := by
  set F := fun s => cos (3 * sliceAngle (ζ (t₀ + s))) - cos (3 * s)
  have hF : Continuous F := ((continuous_cos.comp (continuous_const.mul
    ((continuous_sliceAngle_shortLoop hζ).comp (continuous_const.add continuous_id)))).sub
      (continuous_cos.comp (continuous_const.mul continuous_id)))
  have hsub : Icc 0 s ⊆ {u | F u = 0} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      ((isClosed_eq hF continuous_const).inter isClosed_Icc) (by simp [F, h₀]) fun u hu hle => ?_
    obtain ⟨δ, hδ, -, hstep⟩ := exists_step hk hζ (t₀ + u)
    rcases hu.1.eq_or_lt with rfl | hu0
    · filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
      have e := ((hstep h hh.1 hh.2).2.1 (by rwa [add_zero])).1
      simp only [add_zero] at e
      simp [F, e]
    · filter_upwards [Ioo_mem_nhdsGT (show u < u + min δ u from
        lt_add_of_pos_right u (lt_min hδ hu0))] with v hv
      set h := v - u
      have hh : 0 < h := sub_pos.2 hv.1
      have hlt := lt_min_iff.1 (show h < min δ u by simp only [h]; linarith [hv.2])
      have e := (hstep h hh hlt.1).1
      have hleft : F (u - h) = 0 := hle ⟨by linarith [hlt.2], by linarith⟩
      have hmid : F u = 0 := hle ⟨hu0.le, le_rfl⟩
      simp only [F] at hleft hmid
      rw [show t₀ + u + h = t₀ + v by simp only [h]; ring,
        show t₀ + u - h = t₀ + (u - h) by ring] at e
      have ea := cos_add (3 * u) (3 * h)
      have es := cos_sub (3 * u) (3 * h)
      rw [show 3 * u + 3 * h = 3 * v by simp only [h]; ring] at ea
      rw [show 3 * u - 3 * h = 3 * (u - h) by ring] at es
      show F v = 0
      simp only [F]
      linear_combination e - hleft + 2 * cos (3 * h) * hmid - ea - es
  exact sub_eq_zero.1 (hsub ⟨hs, le_rfl⟩)

/-- Between two ends the angle is inside and the chamber is constant. -/
theorem weight_ne_zero_iff_of_mem_Ioo {u₀ u₁ : ℝ}
    (hint : ∀ u ∈ Ioo u₀ u₁, 0 < sliceAngle (ζ u) ∧ sliceAngle (ζ u) < π / 3)
    {u w : ℝ} (hu : u ∈ Ioo u₀ u₁) (hw : w ∈ Ioo u₀ u₁) {z : P} (hz : z ≠ b) :
    (ζ u).1.weight z ≠ 0 ↔ (ζ w).1.weight z ≠ 0 := by
  classical
  have hsame : ∀ x y, x ∈ Ioo u₀ u₁ → y ∈ Ioo u₀ u₁ → Joined (ζ x).1 (ζ y).1 →
      (ζ x).1.weight z ≠ 0 → (ζ y).1.weight z ≠ 0 := fun x y hx hy hj hzx => by
    rcases rank_eq_or_eq hr hk hzx hz with e | e
    · obtain ⟨z', hz', hr'⟩ := exists_weight_of_sliceAngle_lt hr hN hk
        (norm_vec_shortLoop hζ y) (hint y hy).2
      rwa [hj.eq_of_rank_eq hr hzx hz' (e.trans hr'.symm)]
    · obtain ⟨z', hz', hr'⟩ := exists_weight_of_sliceAngle_pos hr hN hk
        (norm_vec_shortLoop hζ y) (hint y hy).1
      rwa [hj.eq_of_rank_eq hr hzx hz' (e.trans hr'.symm)]
  have hcont : ContinuousOn (fun x => decide ((ζ x).1.weight z = 0)) (Ioo u₀ u₁) := by
    intro x hx
    obtain ⟨δ, hδ, hj, -⟩ := exists_step hk hζ x
    refine (continuousWithinAt_const (b := decide ((ζ x).1.weight z = 0))).congr_of_eventuallyEq
      ?_ rfl
    filter_upwards [inter_mem_nhdsWithin (Ioo u₀ u₁) (Metric.ball_mem_nhds x hδ)] with y hy
    have h := hj (y - x) (by simpa [Real.dist_eq] using hy.2)
    rw [add_sub_cancel] at h
    simpa using not_iff_not.1 ⟨hsame y x hy.1 hx h, hsame x y hx hy.1 h.symm⟩
  exact not_congr (by simpa using isPreconnected_Ioo.constant hcont hu hw)

/-- In rank three a short loop gives four comparisons between two middle pairs. -/
theorem exists_four_comparisons : ∃ x₁ x₂ y₁ y₂ : P, a < x₁ ∧ a < x₂ ∧ y₁ < b ∧ y₂ < b ∧
    r x₁ = r a + 1 ∧ r x₂ = r a + 1 ∧ r y₁ = r a + 2 ∧ r y₂ = r a + 2 ∧ x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧
    x₁ < y₁ ∧ x₁ < y₂ ∧ x₂ < y₁ ∧ x₂ < y₂ := by
  obtain ⟨t₀, h₀⟩ := exists_sliceAngle_eq_zero hk hζ
  set φ := fun u => sliceAngle (ζ u)
  have hmem : ∀ u, 0 ≤ φ u ∧ φ u ≤ π / 3 := fun u =>
    (sliceAngle_spec hr hN hk (norm_vec_shortLoop hζ u)).1
  have hcos : ∀ s, 0 ≤ s → cos (3 * φ (t₀ + s)) = cos (3 * s) := fun s hs =>
    cos_three_mul_sliceAngle hk hζ h₀ hs
  obtain ⟨m, hm, hθ⟩ : ∃ m : ℕ, (m = 1 ∨ m = 2) ∧ 2 * θ = m * (2 * π / 3) := by
    have e := hcos (2 * θ) (by linarith [hζ.pos])
    simp only [φ, hζ.periodic, h₀, mul_zero, cos_zero] at e
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 e.symm
    have h1 : (0 : ℝ) < n := by nlinarith [hζ.pos, pi_pos]
    have h3 : (n : ℝ) < 3 := by nlinarith [hζ.lt_pi, pi_pos]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (a := n) (by exact_mod_cast h1.le)
    refine ⟨m, ?_, by push_cast at hn ⊢; linarith⟩
    have : 0 < m := by exact_mod_cast h1
    have : m < 3 := by exact_mod_cast h3
    omega
  set c : ℕ → ℝ := fun j => t₀ + j * (π / 3) with hcdef
  have hint : ∀ j : ℕ, ∀ u ∈ Ioo (c j) (c (j + 1)), 0 < φ u ∧ φ u < π / 3 := fun j u hu => by
    simp only [hcdef, mem_Ioo, Nat.cast_add, Nat.cast_one] at hu
    have hpos : 0 ≤ u - t₀ := by
      have : 0 ≤ (j : ℝ) * (π / 3) := by positivity
      linarith
    have e := hcos (u - t₀) hpos
    rw [add_sub_cancel] at e
    have hsin : sin (3 * (u - t₀)) ≠ 0 := fun h => by
      obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
      have h₁ : ((j : ℤ) : ℝ) < (n : ℝ) := by push_cast; nlinarith [pi_pos]
      have h₂ : (n : ℝ) < ((j + 1 : ℤ) : ℝ) := by push_cast; nlinarith [pi_pos]
      have := Int.cast_lt.1 h₁
      have := Int.cast_lt.1 h₂
      omega
    have hne : cos (3 * φ u) ≠ 1 ∧ cos (3 * φ u) ≠ -1 := by
      rw [e]
      exact ⟨fun h => hsin (sin_eq_zero_iff_cos_eq.2 (.inl h)),
        fun h => hsin (sin_eq_zero_iff_cos_eq.2 (.inr h))⟩
    refine ⟨(hmem u).1.lt_of_ne fun h => hne.1 ?_, (hmem u).2.lt_of_ne fun h => hne.2 ?_⟩
    · rw [← h, mul_zero, cos_zero]
    · rw [h, show 3 * (π / 3) = π by ring, cos_pi]
  set M : ℕ → ℝ := fun j => (c j + c (j + 1)) / 2 with hMdef
  have hM : ∀ j, M j ∈ Ioo (c j) (c (j + 1)) := fun j => by
    simp only [hMdef, hcdef, mem_Ioo, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith [pi_pos]
  have hx : ∀ j, ∃ x, (ζ (M j)).1.weight x ≠ 0 ∧ r x = r a + 1 := fun j =>
    exists_weight_of_sliceAngle_lt hr hN hk (norm_vec_shortLoop hζ _) (hint j _ (hM j)).2
  have hy : ∀ j, ∃ y, (ζ (M j)).1.weight y ≠ 0 ∧ r y = r a + 2 := fun j =>
    exists_weight_of_sliceAngle_pos hr hN hk (norm_vec_shortLoop hζ _) (hint j _ (hM j)).1
  choose x hxw hxr using hx
  choose y hyw hyr using hy
  have hne : ∀ {z : P} {n : ℕ}, r z = r a + n → n < 3 → z ≠ b := fun {z n} hz hn e => by
    subst e
    omega
  have hvert : ∀ j : ℕ, (Even (j + 1) → x (j + 1) = x j ∧ y (j + 1) ≠ y j) ∧
      (Odd (j + 1) → y (j + 1) = y j ∧ x (j + 1) ≠ x j) := fun j => by
    set t := c (j + 1) with htdef
    obtain ⟨δ, hδ, hj, hstep⟩ := exists_step hk hζ t
    set h := min δ (π / 3) / 2 with hhdef
    have hh : 0 < h := half_pos (lt_min hδ (by positivity))
    have hhδ : h < δ := by rw [hhdef]; linarith [min_le_left δ (π / 3)]
    have hhπ : h < π / 3 := by rw [hhdef]; linarith [min_le_right δ (π / 3), pi_pos]
    have hc1 : ∀ i : ℕ, c (i + 1) = c i + π / 3 := fun i => by
      simp only [hcdef, Nat.cast_add, Nat.cast_one]
      ring
    have hI₁ : t - h ∈ Ioo (c j) (c (j + 1)) :=
      ⟨by linarith [hc1 j], by linarith⟩
    have hI₂ : t + h ∈ Ioo (c (j + 1)) (c (j + 1 + 1)) :=
      ⟨by linarith, by linarith [hc1 (j + 1)]⟩
    have hw₁ : ∀ z, z ≠ b → ((ζ (t - h)).1.weight z ≠ 0 ↔ (ζ (M j)).1.weight z ≠ 0) :=
      fun z hz => weight_ne_zero_iff_of_mem_Ioo hk hζ (hint j) hI₁ (hM j) hz
    have hw₂ : ∀ z, z ≠ b →
        ((ζ (t + h)).1.weight z ≠ 0 ↔ (ζ (M (j + 1))).1.weight z ≠ 0) :=
      fun z hz => weight_ne_zero_iff_of_mem_Ioo hk hζ (hint (j + 1)) hI₂ (hM (j + 1)) hz
    have hx₁ := (hw₁ _ (hne (hxr j) (by norm_num))).2 (hxw j)
    have hy₁ := (hw₁ _ (hne (hyr j) (by norm_num))).2 (hyw j)
    have hx₂ := (hw₂ _ (hne (hxr (j + 1)) (by norm_num))).2 (hxw (j + 1))
    have hy₂ := (hw₂ _ (hne (hyr (j + 1)) (by norm_num))).2 (hyw (j + 1))
    have hj₁ := hj (-h) (by rwa [abs_neg, abs_of_pos hh])
    have hj₂ := hj h (by rwa [abs_of_pos hh])
    rw [← sub_eq_add_neg] at hj₁
    obtain ⟨-, hbot, htop, -, hdne⟩ := hstep h hh hhδ
    have hφt : cos (3 * φ t) = (-1) ^ (j + 1) := by
      rw [htdef, hcdef, hcos _ (by positivity),
        show 3 * (((j + 1 : ℕ) : ℝ) * (π / 3)) = ((j + 1 : ℕ) : ℝ) * π by ring, cos_nat_mul_pi]
    have hdiff : φ (t + h) = φ (t - h) → x (j + 1) = x j → y (j + 1) ≠ y j := fun e ex ey => by
      refine hdne (dist_eq_zero_of_sliceAngle_eq hr hN hk (norm_vec_shortLoop hζ _)
        (norm_vec_shortLoop hζ _) e fun z hz hzb => ?_)
      rcases rank_eq_or_eq hr hk hz hzb with e' | e'
      · rw [(joined_self _).eq_of_rank_eq hr hz hx₁ (e'.trans (hxr j).symm), ← ex]
        exact hx₂
      · rw [(joined_self _).eq_of_rank_eq hr hz hy₁ (e'.trans (hyr j).symm), ← ey]
        exact hy₂
    constructor
    · intro hev
      rw [hev.neg_one_pow] at hφt
      have h0 : φ t = 0 := by
        have := (cos_eq_one_iff_of_lt_of_lt (x := 3 * φ t) (by linarith [pi_pos, hmem t])
          (by linarith [pi_pos, hmem t])).1 hφt
        linarith
      obtain ⟨x', hx', hxr'⟩ := exists_weight_of_sliceAngle_lt hr hN hk
        (norm_vec_shortLoop hζ t) (show φ t < π / 3 by rw [h0]; positivity)
      have ex : x (j + 1) = x j := (hj₂.eq_of_rank_eq hr hx₂ hx' ((hxr _).trans hxr'.symm)).trans
        (hj₁.eq_of_rank_eq hr hx₁ hx' ((hxr _).trans hxr'.symm)).symm
      exact ⟨ex, hdiff ((hbot h0).1.trans (hbot h0).2.symm) ex⟩
    · intro hodd
      rw [hodd.neg_one_pow, ← cos_pi] at hφt
      have h3 : φ t = π / 3 := by
        have := injOn_cos ⟨by linarith [hmem t], by linarith [hmem t]⟩ ⟨pi_pos.le, le_rfl⟩ hφt
        linarith
      obtain ⟨y', hy', hyr'⟩ := exists_weight_of_sliceAngle_pos hr hN hk
        (norm_vec_shortLoop hζ t) (show 0 < φ t by rw [h3]; positivity)
      have ey : y (j + 1) = y j := (hj₂.eq_of_rank_eq hr hy₂ hy' ((hyr _).trans hyr'.symm)).trans
        (hj₁.eq_of_rank_eq hr hy₁ hy' ((hyr _).trans hyr'.symm)).symm
      exact ⟨ey, fun ex => hdiff ((htop h3).1.trans (htop h3).2.symm) ex ey⟩
  have hwrap : M (2 * m) = M 0 + 2 * θ := by
    simp only [hMdef, hcdef, hθ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_zero]
    ring
  have hw : ∀ z, (ζ (M (2 * m))).1.weight z = (ζ (M 0)).1.weight z := fun z => by
    rw [hwrap, hζ.periodic]
  have hx0 : x (2 * m) = x 0 := (joined_self (ζ (M 0)).1).eq_of_rank_eq hr
    (hw (x (2 * m)) ▸ hxw (2 * m)) (hxw 0) ((hxr _).trans (hxr 0).symm)
  obtain ⟨e1, d1⟩ := (hvert 0).2 (by decide)
  obtain ⟨e2, d2⟩ := (hvert 1).1 (by decide)
  simp only [zero_add, one_add_one_eq_two] at e1 d1 e2 d2
  rcases hm with rfl | rfl
  · exact absurd (e2.symm.trans hx0) d1
  obtain ⟨e3, -⟩ := (hvert 2).2 (by decide)
  obtain ⟨e4, -⟩ := (hvert 3).1 (by decide)
  simp only [Nat.reduceAdd, Nat.reduceMul] at e3 e4 hx0
  have hlt : ∀ j, x j < y j := fun j => by
    have hne' : x j ≠ y j := fun e => by
      have := hxr j
      rw [e, hyr j] at this
      omega
    rcases (ζ (M j)).1.chain (hxw j) (hyw j) hne' with h | h
    · exact lt_of_le_of_ne h hne'
    · have := hr.monotone h
      rw [hxr, hyr] at this
      omega
  refine ⟨x 0, x 1, y 0, y 2, ((ζ (M 0)).1.mem _ (hxw 0)).1, ((ζ (M 1)).1.mem _ (hxw 1)).1,
    lt_of_le_of_ne ((ζ (M 0)).1.mem _ (hyw 0)).2 (hne (hyr 0) (by norm_num)),
    lt_of_le_of_ne ((ζ (M 2)).1.mem _ (hyw 2)).2 (hne (hyr 2) (by norm_num)),
    hxr 0, hxr 1, hyr 0, hyr 2, d1.symm, fun e => d2 (e.symm.trans e1.symm), hlt 0, ?_, ?_, ?_⟩
  · rw [← hx0, e4, ← e3]
    exact hlt 3
  · rw [← e1]
    exact hlt 1
  · rw [← e2]
    exact hlt 2

end LoopThree

/-- **No short loops in rank at most three.** If an interval of rank at most three has no two
elements of the first middle rank below two of the second, the slice of its cone has no short
loop. -/
theorem not_isShortLoop_of_rank_le (hr : StrictMono r) (hN : ∀ z, r z ≤ N)
    (hk : r b ≤ r a + 3)
    (hsquare : r b = r a + 3 → ∀ x₁ x₂ y₁ y₂ : P, a < x₁ → a < x₂ → y₁ < b → y₂ < b →
      r x₁ = r a + 1 → r x₂ = r a + 1 → r y₁ = r a + 2 → r y₂ = r a + 2 → x₁ ≠ x₂ → y₁ ≠ y₂ →
      x₁ < y₁ → x₁ < y₂ → x₂ < y₁ → x₂ < y₂ → False) (θ : ℝ) (ζ : ℝ → Slice N r a b) :
    ¬ (sliceRadial hr hN).IsShortLoop θ ζ := fun hζ => by
  rcases lt_or_eq_of_le hk with hk | hk
  · exact not_shortLoop_of_rank_le_two hζ (by omega)
  obtain ⟨x₁, x₂, y₁, y₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ :=
    exists_four_comparisons hk hζ
  exact hsquare hk x₁ x₂ y₁ y₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄

end Geometry.OrthoschemeCone
