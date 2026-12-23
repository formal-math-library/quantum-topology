/-
Changes of the time near a neck in a cylinder.
-/
import Canon.Lemmas.Analysis.LineGluing
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Changes of the time

These increasing functions move a neck in a cylinder, its copies and the ends of the cylinder.

## Main definition

* `FurtherProofs.SkeinTriangle.IsLonger g β δ`: the times near zero become longer.

## Main results

* `FurtherProofs.SkeinTriangle.exists_neckTime`: the middle of a neck.
* `FurtherProofs.SkeinTriangle.exists_earlierTime`: the times before zero.
* `FurtherProofs.SkeinTriangle.exists_laterTime`: the times after zero.
* `FurtherProofs.SkeinTriangle.exists_slabTime`: the line as an interval.
* `FurtherProofs.SkeinTriangle.exists_isLonger`
* `FurtherProofs.SkeinTriangle.exists_laterEnds`: the ends of the line.
-/

open Set Filter Function
open scoped ContDiff Topology

namespace FurtherProofs.SkeinTriangle

/-- A function of the time on a neck which makes the middle of the neck shorter and moves it. -/
theorem exists_neckTime {x₀ : ℝ} (hx₀ : |x₀| ≤ 1 / 2) : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
    (∀ t, 0 < deriv f t) ∧ (∀ t, |t| ≤ 1 / 2 → f t = x₀ + t / 8) ∧ ∀ t, 9 / 10 ≤ |t| → f t = t := by
  have hx := abs_le.1 hx₀
  have hB : ContDiff ℝ ∞ fun t : ℝ => x₀ + t / 8 := by fun_prop
  have hB' (t : ℝ) : 0 < deriv (fun t : ℝ => x₀ + t / 8) t := by
    simp
  obtain ⟨f, hf, hf', hf0, hf1⟩ := Real.exists_contDiff_mix contDiff_id (fun t => by simp) hB hB'
    (show (-9 / 10 : ℝ) < -6 / 10 by norm_num) fun t ht => by
      simp only [id]
      linarith [ht.2]
  obtain ⟨g, hg, hg', hg0, hg1⟩ := Real.exists_contDiff_mix hf hf' contDiff_id (fun t => by simp)
    (show (6 / 10 : ℝ) < 9 / 10 by norm_num) fun t ht => by
      rw [hf1 t (by linarith [ht.1]), id]
      linarith [ht.1]
  refine ⟨g, hg, hg', fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := abs_le.1 ht
    rw [hg0 t (by linarith [h1.2]), hf1 t (by linarith [h1.1])]
  · rcases le_abs'.1 ht with h1 | h1
    · rw [hg0 t (by linarith), hf0 t (by linarith), id]
    · rw [hg1 t h1, id]

/-- A change of the time which moves the beginning of the line by `b`, the middle by `β + 2`, and
whose values are negative. -/
theorem exists_earlierTime {β b : ℝ} (hβ : 0 ≤ β) (hb : β + 2 ≤ b) : ∃ g : ℝ → ℝ,
    ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ range g = Iio 0 ∧ (∀ t ≤ -β - 1, g t = t - b) ∧
      (∀ t, |t| ≤ β → g t = t - (β + 2)) ∧ ∀ t, β + 1 ≤ t → g t = -(1 + (t - β))⁻¹ := by
  have h0 (s : ℝ) : 0 < 1 + Real.exp s := by positivity
  have hF : ContDiff ℝ ∞ fun s : ℝ => -(1 + Real.exp s)⁻¹ :=
    ((contDiff_const.add Real.contDiff_exp).inv fun s => (h0 s).ne').neg
  have hF' (s : ℝ) : 0 < deriv (fun s : ℝ => -(1 + Real.exp s)⁻¹) s := by
    have h1 := (((Real.hasDerivAt_exp s).const_add 1).inv (h0 s).ne').neg
    refine lt_of_lt_of_eq ?_ h1.deriv.symm
    have := h0 s
    rw [neg_div, neg_neg]
    positivity
  obtain ⟨i, hi, hi', hi₁, hi₂⟩ := Real.exists_contDiff_continue (A := fun t => t - 2)
    (by fun_prop) (fun t => by simp) Real.contDiff_exp (fun t => by simp [Real.exp_pos])
    Real.range_exp hF hF' fun s hs => by
      have h1 := Real.exp_le_one_iff.2 hs.2
      have h2 : (1 + Real.exp s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.exp_pos s])
      linarith
  have hi₃ {t : ℝ} (ht : 1 ≤ t) : i t = -(1 + t)⁻¹ := by
    have h1 := hi₂ (Real.log t) (Real.log_nonneg ht)
    rwa [Real.exp_log (one_pos.trans_le ht)] at h1
  obtain ⟨g, hg, hg', hg₁, hg₂⟩ := Real.exists_contDiff_mix (A := fun t => t - b)
    (B := fun t => i (t - β)) (by fun_prop) (fun t => by simp) (hi.comp (by fun_prop)) (fun t => by
      rw [deriv_comp_sub_const]
      exact hi' _) (show -β - 1 < -β by linarith) fun t ht => by
        rw [hi₁ _ (by linarith [ht.2])]
        linarith
  have hlate {t : ℝ} (ht : β + 1 ≤ t) : g t = -(1 + (t - β))⁻¹ := by
    rw [hg₂ t (by linarith), hi₃ (by linarith)]
  refine ⟨g, hg, hg', subset_antisymm (range_subset_iff.2 fun t => ?_) fun y hy => ?_, hg₁,
    fun t ht => ?_, fun t => hlate⟩
  · have h1 := strictMono_of_deriv_pos hg' (show t < |t| + (β + 1) by linarith [le_abs_self t])
    rw [hlate (show β + 1 ≤ |t| + (β + 1) by linarith [abs_nonneg t])] at h1
    have h2 : 0 < 1 + (|t| + (β + 1) - β) := by linarith [abs_nonneg t]
    exact h1.trans (neg_neg_of_pos (inv_pos.2 h2))
  · have hy : y < 0 := hy
    refine mem_range_of_exists_le_of_exists_ge hg.continuous ⟨y - β - 1, ?_⟩
      ⟨β + 1 + (-y)⁻¹, ?_⟩
    · rw [hg₁ _ (by linarith)]
      linarith
    · have h1 : 0 < (-y)⁻¹ := inv_pos.2 (neg_pos.2 hy)
      rw [hlate (by linarith), le_neg]
      exact inv_le_of_inv_le₀ (neg_pos.2 hy) (by linarith)
  · have h1 := abs_le.1 ht
    rw [hg₂ t h1.1, hi₁ _ (by linarith)]
    ring

/-- A change of the time which moves the middle of the line by `β + 2` and its end by `b`, and whose
values are positive. -/
theorem exists_laterTime {β b : ℝ} (hβ : 0 ≤ β) (hb : β + 2 ≤ b) : ∃ g : ℝ → ℝ,
    ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ range g = Ioi 0 ∧
      (∀ t ≤ -β - 1, g t = (1 - (t + β))⁻¹) ∧ (∀ t, |t| ≤ β → g t = t + (β + 2)) ∧
        ∀ t, β + 1 ≤ t → g t = t + b := by
  obtain ⟨g, hg, hg', hgr, h₁, h₂, h₃⟩ := exists_earlierTime hβ hb
  refine ⟨fun t => -g (-t), (hg.comp contDiff_neg).neg, fun t => ?_, ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact hg' _
  · refine subset_antisymm (range_subset_iff.2 fun t => neg_pos.2 (mem_Iio.1 (hgr.le ⟨_, rfl⟩)))
      fun s hs => ?_
    obtain ⟨t, ht⟩ := hgr.ge (mem_Iio.2 (neg_neg_of_pos hs))
    exact ⟨-t, by simp only [neg_neg, ht]⟩
  · refine (congrArg Neg.neg (h₃ (-t) (by linarith))).trans ?_
    rw [neg_neg, neg_sub_left, add_comm β, sub_eq_add_neg]
  · exact (congrArg Neg.neg (h₂ (-t) ((abs_neg t).le.trans ht))).trans (by ring)
  · exact (congrArg Neg.neg (h₁ (-t) (by linarith))).trans (by ring)

/-- A change of the time which makes the line an interval and keeps the times near zero. -/
theorem exists_slabTime {β a b : ℝ} (hβ : 0 ≤ β) (ha : a ≤ -β) (hb : β ≤ b) : ∃ g : ℝ → ℝ,
    ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ range g = Ioo (a - 1) (b + 1) ∧
      (∀ t ≤ -β - 1, g t = a - 1 + 1 / 2 * (1 - (t + β))⁻¹) ∧ (∀ t, |t| ≤ β → g t = t) ∧
        ∀ t, β + 1 ≤ t → g t = b + 1 + 1 / 2 * -(1 + (t - β))⁻¹ := by
  obtain ⟨i, hi, hi', hir, hi₁, -, -⟩ := exists_laterTime hβ le_rfl
  obtain ⟨j, hj, hj', hjr, -, -, hj₁⟩ := exists_earlierTime hβ le_rfl
  have h0 {f : ℝ → ℝ} (hf' : ∀ t, 0 < deriv f t) (c t : ℝ) :
      0 < deriv (fun t => c + 1 / 2 * f t) t := by
    rw [deriv_const_add, deriv_const_mul_field]
    exact mul_pos one_half_pos (hf' t)
  obtain ⟨f, hf, hf', hf₁, hf₂⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (f := fun t => a - 1 + 1 / 2 * i t) (g := id) (contDiff_const.add (contDiff_const.mul hi))
    contDiff_id (h0 hi' _) (fun t => by simp) (show -β - 1 < -β by linarith) (by
      rw [hi₁ _ le_rfl, show 1 - (-β - 1 + β) = 2 by ring, id]
      linarith)
  obtain ⟨g, hg, hg', hg₁, hg₂⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (g := fun t => b + 1 + 1 / 2 * j t) hf (contDiff_const.add (contDiff_const.mul hj)) hf'
    (h0 hj' _) (show β < β + 1 by linarith) (by
      rw [hj₁ _ le_rfl, hf₂ β (by linarith), show 1 + (β + 1 - β) = 2 by ring, id]
      linarith)
  have h1 {t : ℝ} (ht : t ≤ -β - 1) : g t = a - 1 + 1 / 2 * i t :=
    (hg₁ t (by linarith)).trans (hf₁ t ht)
  refine ⟨g, hg, hg', ?_, fun t ht => by rw [h1 ht, hi₁ t ht], fun t ht => ?_,
    fun t ht => by rw [hg₂ t ht, hj₁ t ht]⟩
  · have hm := strictMono_of_deriv_pos hg'
    have hi0 (t : ℝ) : 0 < i t := hir.le ⟨t, rfl⟩
    have hj0 (t : ℝ) : j t < 0 := hjr.le ⟨t, rfl⟩
    refine subset_antisymm (range_subset_iff.2 fun t => ⟨?_, ?_⟩) fun s hs => ?_
    · have h2 := hm.monotone (show -|t| - β - 1 ≤ t by linarith [neg_abs_le t])
      rw [h1 (by linarith [abs_nonneg t])] at h2
      linarith [hi0 (-|t| - β - 1)]
    · have h2 := hm.monotone (show t ≤ |t| + β + 1 by linarith [le_abs_self t])
      rw [hg₂ (|t| + β + 1) (by linarith [abs_nonneg t])] at h2
      linarith [hj0 (|t| + β + 1)]
    · obtain ⟨u, hu⟩ := hir.ge (show 0 < min (s - (a - 1)) (1 / 2) from
        lt_min (sub_pos.2 hs.1) one_half_pos)
      obtain ⟨v, hv⟩ := hjr.ge (show max (s - (b + 1)) (-(1 / 2)) < 0 from
        max_lt (sub_neg.2 hs.2) (by norm_num))
      have hu' : u ≤ -β - 1 := (strictMono_of_deriv_pos hi').le_iff_le.1 (by
        rw [hu, hi₁ _ le_rfl, show 1 - (-β - 1 + β) = 2 by ring]
        exact (min_le_right _ _).trans (by norm_num))
      have hv' : β + 1 ≤ v := (strictMono_of_deriv_pos hj').le_iff_le.1 (by
        rw [hv, hj₁ _ le_rfl, show 1 + (β + 1 - β) = 2 by ring]
        exact le_trans (by norm_num) (le_max_right _ _))
      refine mem_range_of_exists_le_of_exists_ge hg.continuous ⟨u, ?_⟩ ⟨v, ?_⟩
      · rw [h1 hu']
        linarith [hu.trans_le (min_le_left _ _), hi0 u]
      · rw [hg₂ v hv']
        linarith [(le_max_left _ _).trans_eq hv.symm, hj0 v]
  · have h2 := abs_le.1 ht
    exact (hg₁ t h2.2).trans (hf₂ t h2.1)

/-- The change `g` of the time makes the times between `-δ` and `δ` longer. -/
structure IsLonger (g : ℝ ≃ₜ ℝ) (β δ : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  deriv_pos (t : ℝ) : 0 < deriv g t
  apply_early (t : ℝ) : t ≤ -δ → g t = t - (2 * β + 3)
  apply_late (t : ℝ) : δ ≤ t → g t = t + (2 * β + 3)

theorem exists_isLonger {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) : ∃ g, IsLonger g β δ := by
  obtain ⟨f, hf, hf', h1, h2⟩ := Real.exists_contDiff_mix (A := fun t => t - (2 * β + 3))
    (B := fun t => t + (2 * β + 3)) (by fun_prop) (fun t => by simp) (by fun_prop)
    (fun t => by simp) (show -δ < δ by linarith) fun t _ => by linarith
  have h3 : Surjective f := fun s => mem_range_of_exists_le_of_exists_ge hf.continuous
    ⟨-|s| - δ, by rw [h1 _ (by linarith [abs_nonneg s])]; linarith [neg_abs_le s]⟩
    ⟨|s| + δ, by rw [h2 _ (by linarith [abs_nonneg s])]; linarith [le_abs_self s]⟩
  exact ⟨(StrictMono.orderIsoOfSurjective f (strictMono_of_deriv_pos hf') h3).toHomeomorph, hf, hf',
    h1, h2⟩

/-- A change of the time which moves both ends outwards. -/
theorem exists_laterEnds {β b b' : ℝ} (hβ : 0 ≤ β) (hb : β ≤ b) (hb' : β ≤ b') : ∃ f : ℝ → ℝ,
    ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t ≤ -β - 1, f t = t - (b - β)) ∧
      (∀ t, |t| ≤ β → f t = t) ∧ ∀ t, β + 1 ≤ t → f t = t + (b' - β) := by
  obtain ⟨f, hf, hf', hf₁, hf₂⟩ := Real.exists_contDiff_mix (A := fun t => t - (b - β)) (B := id)
    (by fun_prop) (fun t => by simp) contDiff_id (fun t => by simp)
    (show -β - 1 < -β by linarith) fun t _ => by simpa using hb
  obtain ⟨g, hg, hg', hg₁, hg₂⟩ := Real.exists_contDiff_mix (B := fun t => t + (b' - β)) hf hf'
    (by fun_prop) (fun t => by simp) (show β < β + 1 by linarith) fun t ht => by
      rw [hf₂ t (by linarith [ht.1]), id]
      linarith
  refine ⟨g, hg, hg', fun t ht => ?_, fun t ht => ?_, hg₂⟩
  · rw [hg₁ t (by linarith), hf₁ t ht]
  · have h1 := abs_le.1 ht
    rw [hg₁ t h1.2, hf₂ t h1.1, id]

end FurtherProofs.SkeinTriangle
