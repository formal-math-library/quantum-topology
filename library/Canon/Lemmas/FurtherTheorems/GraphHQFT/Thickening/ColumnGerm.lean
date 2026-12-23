/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.ArcGerm
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Shear
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Straighten

/-!
# Germs that fix the plane of the unit square

A map of space that fixes the points of the plane of the unit square, near the square, and keeps the
framing is the end of an isotopy of space that fixes the plane and moves only points of a given
neighbourhood of the square.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.rim`: the distance from the unit square.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_columnIsotopy`: the isotopy.
-/

open Set Filter Function Topology RibbonGraphB
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

/-- The product of a Lipschitz function and a strictly differentiable map that vanishes at the point
is strictly differentiable. -/
theorem HasStrictDerivWithinAt.smul_of_lipschitz {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → F} {M : E →L[ℝ] F}
    {D : Set E} {p : E} {w : E → ℝ} {C : ℝ} (hw : ∀ q q', |w q - w q'| ≤ C * ‖q - q'‖)
    (hh : HasStrictDerivWithinAt h M D p) (hp : p ∈ D) (h₀ : h p = 0) :
    HasStrictDerivWithinAt (fun q => w q • h q) (w p • M) D p := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  set c : ℝ := ε / (|w p| + |C| + |C| * ‖M‖ + |C| + 1) with hc
  have hc₀ : 0 < c := by positivity
  have h₁ : ∀ᶠ q in 𝓝[D] p, ‖h q‖ < c := by
    have := (hh.continuousWithinAt hp).norm
    rw [ContinuousWithinAt, h₀, norm_zero] at this
    exact this.eventually_lt_const hc₀
  have h₂ : ∀ᶠ q in 𝓝[D] p, ‖q - p‖ < min c 1 := by
    have : Continuous fun q : E => ‖q - p‖ := by fun_prop
    exact ((this.tendsto' p 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const
      (lt_min hc₀ one_pos)
  have h₃ := hh.eventually hc₀
  rw [nhdsWithin_prod_eq] at h₃ ⊢
  filter_upwards [h₃, prod_mem_prod h₂ h₁] with q hq ⟨hq₁, hq₂⟩
  have hq₁' : ‖q.1 - p‖ < min c 1 := hq₁
  have hq₂' : ‖h q.2‖ < c := hq₂
  have e : w q.1 • h q.1 - w q.2 • h q.2 - (w p • M) (q.1 - q.2) =
      w q.1 • (h q.1 - h q.2 - M (q.1 - q.2)) + (w q.1 - w q.2) • h q.2 +
        (w q.1 - w p) • M (q.1 - q.2) := by
    simp only [smul_apply]
    module
  have hCC : C ≤ |C| := le_abs_self C
  set d := ‖q.1 - q.2‖ with hd
  have hd₀ : 0 ≤ d := norm_nonneg _
  have b₁ : |w q.1 - w p| ≤ |C| * min c 1 := (hw _ _).trans
    (mul_le_mul hCC hq₁'.le (norm_nonneg _) (abs_nonneg _))
  have b₂ : |w q.1| ≤ |w p| + |C| := by
    have h : |w q.1| ≤ |w p| + |w q.1 - w p| := by
      have := abs_add_le (w p) (w q.1 - w p)
      rwa [add_sub_cancel] at this
    have h' : |C| * min c 1 ≤ |C| := mul_le_of_le_one_right (abs_nonneg _) (min_le_right _ _)
    linarith
  have b₃ : |w q.1 - w q.2| ≤ |C| * d := (hw _ _).trans (mul_le_mul_of_nonneg_right hCC hd₀)
  have t₁ : ‖w q.1 • (h q.1 - h q.2 - M (q.1 - q.2))‖ ≤ (|w p| + |C|) * (c * d) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul b₂ hq (norm_nonneg _) (by positivity)
  have t₂ : ‖(w q.1 - w q.2) • h q.2‖ ≤ |C| * d * c := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul b₃ hq₂'.le (norm_nonneg _) (by positivity)
  have t₃ : ‖(w q.1 - w p) • M (q.1 - q.2)‖ ≤ |C| * c * (‖M‖ * d) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (b₁.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)))
      (M.le_opNorm _) (norm_nonneg _) (by positivity)
  have hcε : c * (|w p| + |C| + |C| * ‖M‖ + |C| + 1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [e]
  refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
  nlinarith [mul_nonneg hc₀.le hd₀]

/-- The distance from the unit square. -/
def rim (x : ℝ × ℝ) : ℝ :=
  dist x (clip x.1, clip x.2)

theorem abs_rim_sub_le (x y : ℝ × ℝ) : |rim x - rim y| ≤ 2 * dist x y := by
  have h := dist_dist_dist_le x (clip x.1, clip x.2) y (clip y.1, clip y.2)
  have h' : dist (clip x.1, clip x.2) (clip y.1, clip y.2) ≤ dist x y :=
    max_le_max (abs_clip_sub_le _ _) (abs_clip_sub_le _ _)
  rw [Real.dist_eq] at h
  exact h.trans (by linarith)

theorem rim_of_mem {x : ℝ × ℝ} (hx : x ∈ unitSquare) : rim x = 0 := by
  rw [rim, clip_of_mem hx.1, clip_of_mem hx.2, dist_self]

/-- The distance from the unit square is at most that from one of its points. -/
theorem rim_le_dist {x y : ℝ × ℝ} (hy : y ∈ unitSquare) : rim x ≤ dist x y := by
  have key : ∀ s, ∀ a ∈ Icc (0 : ℝ) 1, |s - clip s| ≤ |s - a| := fun s a ha => by
    rcases le_total s 0 with h | h
    · rw [clip, max_eq_left ((min_le_right _ _).trans h), sub_zero, abs_of_nonpos h,
        abs_of_nonpos (by linarith [ha.1])]
      linarith [ha.1]
    · rcases le_total s 1 with h' | h'
      · rw [clip_of_mem ⟨h, h'⟩, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [clip, min_eq_left h', max_eq_right zero_le_one, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith [ha.2])]
        linarith [ha.2]
  exact max_le_max (key _ _ hy.1) (key _ _ hy.2)

theorem rim_nonneg (x : ℝ × ℝ) : 0 ≤ rim x :=
  dist_nonneg

theorem continuous_rim : Continuous rim := by
  have := continuous_clip
  unfold rim
  fun_prop

/-- **Isotopies of space for germs that fix the plane of the unit square** and keep the framing. -/
theorem exists_columnIsotopy {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {l : ℝ × ℝ → ℝ} {ν : ℝ} (hν : 0 < ν)
    (hT : ∀ x, T (sheet x) = sheet x)
    (hl : ∀ x, ν ≤ l x ∧ HasStrictDerivWithinAt T (diag 1 1 (l x)) univ (sheet x)) {r : ℝ}
    (hr : 0 < r) :
    ∃ P : I → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Continuous (fun p : I × ℝ × ℝ × ℝ => P p.1 p.2) ∧
      (∀ u, Injective (P u)) ∧ (∀ p, P 0 p = p) ∧
      (∀ u p, r ≤ rim (shadow p) ∨ r ≤ |p.2.2| → P u p = p) ∧ (∀ u x, P u (sheet x) = sheet x) ∧
      (∀ u p, 0 < p.2.2 → 0 < (P u p).2.2) ∧
      (∀ᶠ p in 𝓝ˢ (sheet '' unitSquare), shadow p ∈ unitSquare → P 1 p = T p) ∧
      ∀ x, ∃ l' > 0, HasStrictDerivWithinAt (P 1) (diag 1 1 l') univ (sheet x) := by
  set K : Set (ℝ × ℝ × ℝ) := sheet '' unitSquare with hK
  have hKc : IsCompact K := isCompact_unitSquare.image sheet.continuous
  set m : ℝ := min (1 / 4) (ν / 2) with hm
  have hm₀ : 0 < m := by positivity
  have hm₁ : m ≤ 1 / 4 := min_le_left _ _
  have hm₂ : m ≤ ν / 2 := min_le_right _ _
  obtain ⟨N, hN, hKN, hk⟩ := exists_keepsOrder hKc (subset_univ K) (f := T)
    (by rintro _ ⟨x, -, rfl⟩; exact hT x) hm₀ (by linarith) (by
      rintro _ ⟨x, -, rfl⟩
      refine ⟨_, (hl x).2, fun i w hw => ?_⟩
      have h₀ := norm_nonneg w
      fin_cases i
      · change 2 * m * ‖w‖ ≤ 1 * w.1
        have hw : ‖w‖ ≤ w.1 := hw
        nlinarith
      · change 2 * m * ‖w‖ ≤ 1 * w.2.1
        have hw : ‖w‖ ≤ w.2.1 := hw
        nlinarith
      · change 2 * m * ‖w‖ ≤ l x * w.2.2
        have hw : ‖w‖ ≤ w.2.2 := hw
        nlinarith [(hl x).1])
  have hcont : ∀ᶠ p in 𝓝ˢ K, ContinuousAt T p := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨x, -, rfl⟩
    filter_upwards [(hl x).2.eventually_continuousWithinAt] with q hq
    exact (hq (mem_univ _)).continuousAt univ_mem
  obtain ⟨N', hN', hKN', hP⟩ := mem_nhdsSet_iff_exists.1 (hcont.and (hN.mem_nhdsSet.2 hKN))
  obtain ⟨r₁, hr₁, hrN⟩ := hKc.exists_thickening_subset_open hN' hKN'
  set r' : ℝ := min r r₁ with hr'
  have hr'₀ : 0 < r' := lt_min hr hr₁
  set ε : ℝ := min r' (m * r' / 4) with hε
  have hε₀ : 0 < ε := by positivity
  have hεr : ε ≤ r' := min_le_left _ _
  set θ : ℝ × ℝ × ℝ → ℝ := fun p => 1 / 2 * max 0 (ε - |p.2.2|) with hθ
  set w : ℝ × ℝ × ℝ → ℝ := fun p => hat r' (rim (shadow p)) with hw
  have hθ₀ : ∀ p, 0 ≤ θ p := fun p => by positivity
  have hθc : Continuous θ := by fun_prop
  have hθε : ∀ p, θ p ≤ ε := fun p => by
    have h₂ : max 0 (ε - |p.2.2|) ≤ ε := max_le hε₀.le (by linarith [abs_nonneg p.2.2])
    have h₃ : (0 : ℝ) ≤ max 0 (ε - |p.2.2|) := le_max_left _ _
    simp only [hθ]
    linarith
  have hθl : ∀ p q, |θ p - θ q| ≤ 1 / 2 * dist p q := fun p q => by
    have h : |max 0 (ε - |p.2.2|) - max 0 (ε - |q.2.2|)| ≤ |p.2.2 - q.2.2| := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
      exact abs_abs_sub_abs_le_abs_sub _ _
    have h' := h.trans (abs_coord_sub_le 2 p q)
    simp only [hθ]
    rw [← mul_sub, abs_mul, abs_of_pos one_half_pos]
    linarith
  have hw₀ : ∀ p, w p ∈ Icc (0 : ℝ) 1 := fun p => ⟨hat_nonneg _ _, hat_le_one hr'₀ _⟩
  have hwc : Continuous w := (continuous_hat r').comp (continuous_rim.comp shadow.continuous)
  have hwl : ∀ p q, |w p - w q| ≤ 2 / r' * dist p q := fun p q => by
    have h₁ : dist (shadow p) (shadow q) ≤ dist p q :=
      max_le (abs_coord_sub_le 0 p q) (abs_coord_sub_le 1 p q)
    calc |w p - w q| ≤ r'⁻¹ * |rim (shadow p) - rim (shadow q)| := abs_hat_sub_le hr'₀ _ _
      _ ≤ r'⁻¹ * (2 * dist p q) := mul_le_mul_of_nonneg_left
          ((abs_rim_sub_le _ _).trans (by linarith)) (by positivity)
      _ = 2 / r' * dist p q := by ring
  have hmove : ∀ p, w p * θ p ≠ 0 → p ∈ N' := fun p hp => by
    have h₁ : rim (shadow p) < r' := by
      by_contra h
      refine hp (mul_eq_zero_of_left (hat_of_le hr'₀ ?_) _)
      rw [abs_of_nonneg (rim_nonneg _)]
      exact not_lt.1 h
    have h₂ : |p.2.2| < r' := by
      by_contra h
      refine hp (mul_eq_zero_of_right _ ?_)
      simp only [hθ]
      rw [max_eq_left (by linarith), mul_zero]
    refine hrN (Metric.mem_thickening_iff.2 ⟨sheet (clip p.1, clip p.2.1),
      mem_image_of_mem _ ⟨clip_mem _, clip_mem _⟩, ?_⟩)
    have h₃ := max_lt_iff.1 h₁
    refine (max_lt h₃.1 (max_lt h₃.2 ?_)).trans_le (min_le_right _ _)
    simpa [Real.dist_eq] using h₂
  have hmove' : ∀ (u : I) p, (u : ℝ) * w p * θ p ≠ 0 → p ∈ N' := fun u p hp =>
    hmove p (by rw [mul_assoc] at hp; exact right_ne_zero_of_mul hp)
  have huw : ∀ (u : I) p, (u : ℝ) * w p ∈ Icc (0 : ℝ) 1 := fun u p =>
    ⟨mul_nonneg u.2.1 (hw₀ p).1, mul_le_one₀ u.2.2 (hw₀ p).1 (hw₀ p).2⟩
  have huwl : ∀ (u : I) p q, |(u : ℝ) * w p - u * w q| ≤ 2 / r' * dist p q := fun u p q => by
    rw [← mul_sub, abs_mul, abs_of_nonneg u.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) u.2.2).trans (hwl p q)
  have hLε : 2 / r' * ε < m := by
    have h : ε ≤ m * r' / 4 := min_le_right _ _
    rw [div_mul_eq_mul_div, div_lt_iff₀ hr'₀]
    nlinarith [mul_pos hm₀ hr'₀]
  have hko : ∀ u : I, ∀ p ∈ univ, (u : ℝ) * w p * θ p ≠ 0 → ∀ q ∈ univ, (u : ℝ) * w q * θ q ≠ 0 →
      KeepsOrder m T p q := fun u p _ hp q _ hq =>
    hk p ⟨(hP (hmove' u p hp)).2, mem_univ _⟩ q ⟨(hP (hmove' u q hq)).2, mem_univ _⟩
  have hlt : ∀ (u : I) p q, p ≠ q → ∀ i, dist p q ≤ coord i q - coord i p →
      coord i (push (fun p => (u : ℝ) * w p) θ T p) <
        coord i (push (fun p => (u : ℝ) * w p) θ T q) := fun u p q hpq i hi =>
    coord_push_lt (D := univ) (by linarith) (fun p _ => huw u p) (fun p _ => ⟨hθ₀ p, hθε p⟩)
      (fun p _ q _ => huwl u p q) (fun p _ q _ => hθl p q) hLε (hko u) (mem_univ _) (mem_univ _)
      hpq hi
  have hθT : ∀ x, ∀ᶠ p in 𝓝 (sheet x), dist (T p) p ≤ θ p := fun x => by
    have h₁ : ContinuousAt T (sheet x) :=
      ((hl x).2.continuousWithinAt (mem_univ _)).continuousAt univ_mem
    have h₂ : ContinuousAt (fun p => dist (T p) p - θ p) (sheet x) :=
      (h₁.dist continuousAt_id).sub hθc.continuousAt
    have h₃ : dist (T (sheet x)) (sheet x) - θ (sheet x) < 0 := by
      rw [hT, dist_self]
      simp only [hθ, sheet_apply, abs_zero, sub_zero, max_eq_right hε₀.le]
      linarith
    filter_upwards [h₂.eventually_lt_const h₃] with p hp
    linarith
  refine ⟨fun u => push (fun p => (u : ℝ) * w p) θ T, ?_, fun u => injOn_univ.1 ?_, fun p => ?_,
    fun u p hp => ?_, fun u x => push_of_fixed (hθ₀ _) (hT x), fun u p hp => ?_, ?_, fun x => ?_⟩
  · refine continuousOn_univ.1 (continuousOn_push (K := I) (v := fun u p => (u : ℝ) * w p)
      (θ := fun _ => θ) (f := fun _ => T) ?_ ?_ (fun p _ => hθ₀ _) fun p _ hp => ?_)
    · fun_prop
    · fun_prop
    · exact ((hP (hmove' _ _ hp)).1.comp continuousAt_snd).continuousWithinAt
  · exact injOn_push (D := univ) (by linarith) (fun p _ => huw u p) (fun p _ => ⟨hθ₀ p, hθε p⟩)
      (fun p _ q _ => huwl u p q) (fun p _ q _ => hθl p q) hLε (hko u)
  · exact push_of_eq_zero (by simp)
  · have hr : r' ≤ r := min_le_left _ _
    refine push_of_eq_zero ?_
    rcases hp with hp | hp
    · have h : w p = 0 := hat_of_le hr'₀ (by rw [abs_of_nonneg (rim_nonneg _)]; exact hr.trans hp)
      rw [h, mul_zero, zero_mul]
    · have h : θ p = 0 := by
        simp only [hθ]
        rw [max_eq_left (by linarith), mul_zero]
      rw [h, mul_zero]
  · have h := hlt u (sheet (shadow p)) p (fun h => hp.ne (congrArg (coord 2) h)) 2 (by
      rw [dist_comm]
      simp [Prod.dist_eq, abs_of_pos hp, hp.le])
    rwa [push_of_fixed (hθ₀ _) (hT _)] at h
  · refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨x, -, rfl⟩
    filter_upwards [hθT x] with p hp hps
    refine push_eq ?_ hp
    simp only [hw, rim_of_mem hps, hat_zero, Icc.coe_one, mul_one]
  · refine ⟨1 + w (sheet x) * (l x - 1), ?_, ?_⟩
    · nlinarith [(hw₀ (sheet x)).1, (hw₀ (sheet x)).2, (hl x).1]
    · have h₁ : HasStrictDerivWithinAt (fun p => T p - p) (diag 1 1 (l x) - .id ℝ _) univ
          (sheet x) := HasFDerivAtFilter.sub (hl x).2
        ((hasStrictDerivWithinAt_affine (.id ℝ (ℝ × ℝ × ℝ)) 0 (D := univ) (p := sheet x)).congr
          (Eventually.of_forall fun q => (add_zero q).symm))
      have h₂ := h₁.smul_of_lipschitz (w := w) (C := 2 / r')
        (fun p q => by rw [← dist_eq_norm]; exact hwl p q) (mem_univ _) (by rw [hT, sub_self])
      have h₃ := HasFDerivAtFilter.add
        ((hasStrictDerivWithinAt_affine (.id ℝ (ℝ × ℝ × ℝ)) 0 (D := univ) (p := sheet x)).congr
          (Eventually.of_forall fun q => (add_zero q).symm)) h₂
      refine (congrArg (HasStrictDerivWithinAt _ · univ (sheet x))
        (ContinuousLinearMap.ext fun v => ?_)).mpr (HasStrictDerivWithinAt.congr h₃ ?_)
      · simp [Prod.ext_iff]
        ring
      · rw [nhdsWithin_univ]
        filter_upwards [hθT x] with p hp
        refine coord_ext fun i => ?_
        rw [push_of_dist_le hp]
        simp

end FurtherTheorems.GraphHQFT.Thickening

end
