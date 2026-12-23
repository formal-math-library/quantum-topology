/-
The growth of maps that are near translates of a cylinder on short pieces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.WindowDrift

/-!
# Growth between windows

The covectors of a cylinder have the length of a power of the radius.  A map that is near translates
of it on all half annuli with radii `t` and `2 * t` has covectors that grow nearly like this power,
and on each bounded half annulus it is near one translate.

## Main results

* `KnotContact.Compactness.abs_log_norm_sub_mul_log_le`: the growth.
* `KnotContact.Compactness.eventually_isNearTranslate_annulus`: sequences of maps on a half annulus.
* `KnotContact.Compactness.relDist_le_of_translate`: maps near translates of one map.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

variable {W u : ℂ → Phase} {κ ε : ℝ}

/-- The drift of a map with small errors on all short pieces. -/
theorem abs_drift_sub_le_mul_log (hmul : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      W (a * z) = scaleFibre (a ^ κ) (W z)) (hW : (W Complex.I).2 ≠ 0) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 2) (h : ∀ t > 0, IsNearTranslate W ε u 0 t (2 * t)) {t t' : ℝ} (ht : 0 < t)
    (htt : t ≤ t') :
    |drift κ u 0 t - drift κ u 0 t'| ≤ 4 * ε * (Real.log (t' / t) / Real.log 2 + 1) := by
  have ht' : 0 < t' := ht.trans_le htt
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq : 0 ≤ Real.log (t' / t) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div ht).2 htt)) h2.le
  set n := ⌈Real.log (t' / t) / Real.log 2⌉₊
  refine (abs_drift_sub_le hmul hW hε ht (r' := 2 * t') (by linarith)
    (fun s hs _ => h s (ht.trans_le hs)) n le_rfl htt (by linarith) ?_).trans
      (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hq).le (by positivity))
  have h3 := (div_le_iff₀ h2).1 (Nat.le_ceil (Real.log (t' / t) / Real.log 2))
  rw [← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity), div_le_iff₀ ht] at h3
  exact h3

/-- **The growth of a map** that is near translates of a cylinder on all short pieces. -/
theorem abs_log_norm_sub_mul_log_le (hmul : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      W (a * z) = scaleFibre (a ^ κ) (W z)) (hW : ∀ z ∈ upperHalf, z ≠ 0 → ‖(W z).2‖ = ‖z‖ ^ κ)
    (hε : ε ≤ 1 / 2) (hεκ : 8 * ε ≤ κ * Real.log 2)
    (h : ∀ t > 0, IsNearTranslate W ε u 0 t (2 * t)) (h1 : ‖(u Complex.I).2‖ = 1) {z : ℂ}
    (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    |Real.log ‖(u z).2‖ - κ * Real.log ‖z‖| ≤ κ / 2 * |Real.log ‖z‖| + 8 * ε := by
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  have hWI : (W Complex.I).2 ≠ 0 := norm_ne_zero_iff.1 (by simp [hW _ hI Complex.I_ne_zero])
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set t := ‖z‖
  have ht : 0 < t := norm_pos_iff.2 h0
  -- the half circle of `z`
  obtain ⟨s, hs, h3⟩ := h t ht
  have hε0 : 0 ≤ ε := by
    refine (relDist_nonneg _ _).trans (h3 z hz (by simp [t]) ?_)
    rw [Complex.ofReal_zero, sub_zero]
    exact le_mul_of_one_le_left ht.le one_le_two
  have h4 {w : ℂ} (hw : w ∈ upperHalf) (hwt : ‖w‖ = t) :
      |Real.log ‖(u w).2‖ - Real.log (s * t ^ κ)| ≤ 2 * ε := by
    have hw0 : w ≠ 0 := norm_pos_iff.1 (hwt ▸ ht)
    have h5 : ‖(scaleFibre s (W w)).2‖ = s * t ^ κ := by
      rw [scaleFibre, norm_smul, Real.norm_of_nonneg hs.le, hW w hw hw0, hwt]
    rw [← h5]
    refine abs_log_norm_sub_le (norm_pos_iff.1 (h5 ▸ by positivity)) hε ?_
    have h6 := h3 w hw
    rw [Complex.ofReal_zero, sub_zero, hwt] at h6
    exact h6 le_rfl (by linarith)
  have h5 := h4 hz rfl
  have h6 := h4 (w := (0 : ℝ) + t * Complex.I) (by simp [upperHalf, ht.le]) (by simp [ht.le])
  -- the drift from the radius one
  have h7 : drift κ u 0 1 = 0 := by simp [drift, h1]
  have h8 : |drift κ u 0 t| ≤ κ / 2 * |Real.log t| + 4 * ε := by
    have key {q : ℝ} : 4 * ε * (q / Real.log 2 + 1) ≤ κ / 2 * |q| + 4 * ε := by
      have h9 : 4 * ε * (q / Real.log 2) ≤ κ / 2 * |q| := by
        rw [← mul_div_assoc, div_le_iff₀ h2]
        nlinarith [mul_le_mul_of_nonneg_right hεκ (abs_nonneg q),
          mul_le_mul_of_nonneg_left (le_abs_self q) hε0]
      linarith
    rcases le_total t 1 with h9 | h9
    · have h10 := abs_drift_sub_le_mul_log hmul hWI hε0 hε h ht h9
      rw [h7, sub_zero, one_div, Real.log_inv] at h10
      simpa using h10.trans key
    · have h10 := abs_drift_sub_le_mul_log hmul hWI hε0 hε h one_pos h9
      rw [h7, zero_sub, abs_neg, div_one] at h10
      exact h10.trans key
  have h9 : drift κ u 0 t = Real.log ‖(u ((0 : ℝ) + t * Complex.I)).2‖ - κ * Real.log t := rfl
  rw [h9] at h8
  have h10 := abs_le.1 h5
  have h11 := abs_le.1 h6
  have h12 := abs_le.1 h8
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Sequences of maps that are near translates of a homogeneous map on all short pieces are near one
translate on each half annulus. -/
theorem eventually_isNearTranslate_annulus (hmul : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      W (a * z) = scaleFibre (a ^ κ) (W z)) (hW : ∀ z ∈ upperHalf, z ≠ 0 → (W z).2 ≠ 0)
    {u : ℕ → ℂ → Phase}
    (h : ∀ η > 0, ∀ᶠ n in atTop, ∀ t > 0, IsNearTranslate W η (u n) 0 t (2 * t)) {r r' η : ℝ}
    (hr : 0 < r) (hrr : 2 * r ≤ r') (hη : 0 < η) :
    ∀ᶠ n in atTop, IsNearTranslate W η (u n) 0 r r' := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr' : 0 < r' := by linarith
  set N := Real.log (r' / r) / Real.log 2 + 1
  have hN : 1 ≤ N := le_add_of_nonneg_left (div_nonneg (Real.log_nonneg ((one_le_div hr).2
    (by linarith))) h2.le)
  have hε : 0 < min (1 / 16) (η / 14) / N := by positivity
  filter_upwards [h _ hε] with n hn
  set ε := min (1 / 16) (η / 14) / N
  have h3 : ε * N = min (1 / 16) (η / 14) := div_mul_cancel₀ _ (by positivity)
  have h4 : ε ≤ ε * N := le_mul_of_one_le_right hε.le hN
  have h5 : ε * N ≤ 1 / 16 := h3.trans_le (min_le_left _ _)
  have h6 : ε * N ≤ η / 14 := h3.trans_le (min_le_right _ _)
  obtain ⟨s, hs, h7⟩ := isNearTranslate_of_drift (δ := 4 * (ε * N)) hmul hW (h4.trans (by linarith))
    (by linarith) hr hrr (fun t ht _ => hn t (hr.trans_le ht)) fun t ht => by
      have h8 := abs_drift_sub_le_mul_log hmul (hW _ (by simp [upperHalf]) Complex.I_ne_zero) hε.le
        (by linarith) hn hr ht.1
      rw [abs_sub_comm]
      refine h8.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h9 : Real.log (t / r) ≤ Real.log (r' / r) :=
        Real.log_le_log (div_pos (hr.trans_le ht.1) hr) (div_le_div_of_nonneg_right ht.2 hr.le)
      exact add_le_add (div_le_div_of_nonneg_right h9 h2.le) le_rfl
  exact ⟨s, hs, fun z hz h8 h9 => (h7 z hz h8 h9).trans (by linarith)⟩

/-- **Two maps near translates of one map** that are near each other at one point are near each
other. -/
theorem relDist_le_of_translate {x y a x' y' a' : Phase} {s s' ε η : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (ha : a.2 ≠ 0) (ha' : a'.2 ≠ 0) (hε : ε ≤ 1 / 16) (hη : η ≤ 1 / 16)
    (hx : relDist x (scaleFibre s a) ≤ ε) (hy : relDist y (scaleFibre s' a) ≤ ε)
    (hxy : relDist x y ≤ η) (hx' : relDist x' (scaleFibre s a') ≤ ε)
    (hy' : relDist y' (scaleFibre s' a') ≤ ε) : relDist x' y' ≤ 10 * ε + 3 * η := by
  have hne {x y : Phase} (hy : y.2 ≠ 0) (h : relDist x y ≤ ε) : x.2 ≠ 0 := fun h0 => by
    have h1 := norm_snd_sub_le hy x
    have h2 := norm_pos_iff.2 hy
    rw [h0, zero_sub, norm_neg] at h1
    nlinarith
  have hsa {a : Phase} (ha : a.2 ≠ 0) {s : ℝ} (hs : 0 < s) : (scaleFibre s a).2 ≠ 0 :=
    smul_ne_zero hs.ne' ha
  have hx0 := hne (hsa ha hs) hx
  have hy0 := hne (hsa ha hs') hy
  have hy0' := hne (hsa ha' hs') hy'
  have h0 := relDist_nonneg x (scaleFibre s a)
  have h0' := relDist_nonneg x y
  -- the quotient of the factors
  have h1 := relDist_le_two_mul hx0 (hsa ha hs) (hx.trans (by linarith))
  have h2 := relDist_le hx0 hy0 (scaleFibre s a)
  have h3 := relDist_le hy0 (hsa ha hs') (scaleFibre s a)
  have h4 : relDist (scaleFibre s a) y ≤ 3 * ε + η := by nlinarith
  have h5 : relDist (scaleFibre s a) (scaleFibre s' a) ≤ 5 * ε + 2 * η := by
    nlinarith [relDist_nonneg (scaleFibre s a) y, relDist_nonneg y (scaleFibre s' a)]
  rw [relDist_scaleFibre_self ha s hs', ← relDist_scaleFibre_self ha' s hs'] at h5
  -- the other point
  have h6 := relDist_nonneg x' (scaleFibre s a')
  have h7 := relDist_nonneg (scaleFibre s a') (scaleFibre s' a')
  have h8 := relDist_le (hsa ha' hs) (hsa ha' hs') x'
  have h9 : relDist x' (scaleFibre s' a') ≤ 7 * ε + 2 * η := by nlinarith
  have h10 := relDist_le_two_mul hy0' (hsa ha' hs') (hy'.trans (by linarith))
  have h11 := relDist_le (hsa ha' hs') hy0' x'
  have h12 := relDist_nonneg x' (scaleFibre s' a')
  have h13 := relDist_nonneg (scaleFibre s' a') y'
  nlinarith

end KnotContact.Compactness

end
