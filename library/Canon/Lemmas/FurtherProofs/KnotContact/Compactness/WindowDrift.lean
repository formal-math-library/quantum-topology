/-
How far a curve that is near translates of a cylinder on short pieces is from one translate.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow

/-!
# The drift between windows

A map that is near translates of a cylinder on all half annuli with radii `t` and `2 * t` has
covectors that grow almost like a power of the radius.  The logarithm of their size without this
power measures the translate; if it changes little, the map is near one translate.

## Main definitions

* `KnotContact.Compactness.drift`: the logarithm of the translate at a radius.

## Main results

* `KnotContact.Compactness.abs_drift_sub_le`: the drift between two radii.
* `KnotContact.Compactness.isNearTranslate_of_drift`: maps with a small drift.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

/-- Numbers that are close, relative to one of them, have close logarithms. -/
theorem abs_log_sub_log_le {A B ε : ℝ} (hA : 0 < A) (hε : ε ≤ 1 / 2) (h : |B - A| ≤ ε * A) :
    |Real.log B - Real.log A| ≤ 2 * ε := by
  have h1 := abs_le.1 h
  have hε0 : 0 ≤ ε := by
    by_contra hε0
    nlinarith [abs_nonneg (B - A)]
  have hB : 0 < B := by nlinarith
  rw [← Real.log_div hB.ne' hA.ne']
  have h2 := Real.log_le_sub_one_of_pos (div_pos hB hA)
  have h3 := Real.one_sub_inv_le_log_of_pos (div_pos hB hA)
  rw [inv_div] at h3
  have h4 : B / A ≤ 1 + ε := (div_le_iff₀ hA).2 (by linarith)
  have h5 : A / B ≤ 1 + 2 * ε := (div_le_iff₀ hB).2 (by nlinarith)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Covectors that are relatively close have close logarithms. -/
theorem abs_log_norm_sub_le {x y : Phase} {ε : ℝ} (hy : y.2 ≠ 0) (hε : ε ≤ 1 / 2)
    (h : relDist x y ≤ ε) : |Real.log ‖x.2‖ - Real.log ‖y.2‖| ≤ 2 * ε :=
  abs_log_sub_log_le (norm_pos_iff.2 hy) hε ((abs_norm_sub_norm_le _ _).trans
    ((norm_snd_sub_le hy x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))))

/-- The logarithm of the size of the covector at the height `t` over `x`, without the power `κ` of
`t`. -/
def drift (κ : ℝ) (u : ℂ → Phase) (x t : ℝ) : ℝ :=
  Real.log ‖(u (x + t * Complex.I)).2‖ - κ * Real.log t

variable {W u : ℂ → Phase} {κ x r r' ε δ : ℝ}

/-- The drift measures the translate. -/
theorem abs_drift_sub_log_le (hκ : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      W (a * z) = scaleFibre (a ^ κ) (W z)) (hW : (W Complex.I).2 ≠ 0) (hε : ε ≤ 1 / 2) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (h : relDist (u (x + t * Complex.I)) (scaleFibre s (W (t * Complex.I))) ≤ ε) :
    |drift κ u x t - Real.log (s * ‖(W Complex.I).2‖)| ≤ 2 * ε := by
  have hm := norm_pos_iff.2 hW
  have hp := Real.rpow_pos_of_pos ht κ
  rw [hκ t ht _ (by simp [upperHalf]) Complex.I_ne_zero, scaleFibre_scaleFibre] at h
  have h1 : ‖(scaleFibre (s * t ^ κ) (W Complex.I)).2‖ = s * t ^ κ * ‖(W Complex.I).2‖ := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h3 := abs_log_norm_sub_le (smul_ne_zero (by positivity) hW) hε h
  rw [h1, Real.log_mul (by positivity) hm.ne', Real.log_mul hs.ne' hp.ne', Real.log_rpow ht] at h3
  rw [drift, Real.log_mul hs.ne' hm.ne']
  convert h3 using 2
  ring

/-- Near one translate the drift is small. -/
theorem IsNearTranslate.abs_drift_sub_le (hκ : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      W (a * z) = scaleFibre (a ^ κ) (W z)) (hW : (W Complex.I).2 ≠ 0) (hε : ε ≤ 1 / 2)
    (hr : 0 < r) (h : IsNearTranslate W ε u x r r') {t t' : ℝ} (ht : t ∈ Icc r r')
    (ht' : t' ∈ Icc r r') : |drift κ u x t - drift κ u x t'| ≤ 4 * ε := by
  obtain ⟨s, hs, h⟩ := h
  have key {t : ℝ} (ht : t ∈ Icc r r') := abs_drift_sub_log_le hκ hW hε hs (hr.trans_le ht.1)
    (u := u) (x := x) (by
      have h1 := h (x + t * Complex.I) (by simp [upperHalf, hr.le.trans ht.1])
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (hr.le.trans ht.1)] at h1
      exact h1 ht.1 ht.2)
  have h1 := abs_le.1 (key ht)
  have h2 := abs_le.1 (key ht')
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The drift between two radii.** -/
theorem abs_drift_sub_le (hκ : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      W (a * z) = scaleFibre (a ^ κ) (W z)) (hW : (W Complex.I).2 ≠ 0) (hε : ε ≤ 1 / 2)
    (hr : 0 < r) (hrr : 2 * r ≤ r')
    (h : ∀ t, r ≤ t → 2 * t ≤ r' → IsNearTranslate W ε u x t (2 * t)) (n : ℕ) {t t' : ℝ}
    (ht : r ≤ t) (htt : t ≤ t') (ht' : t' ≤ r') (hn : t' ≤ 2 ^ n * t) :
    |drift κ u x t - drift κ u x t'| ≤ 4 * ε * n := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero, one_mul] at hn
    simp [le_antisymm htt hn]
  | succ n ih =>
    have hwin {t₁ t₂ : ℝ} (h1 : r ≤ t₁) (h2 : t₁ ≤ t₂) (h3 : t₂ ≤ 2 * t₁) (h4 : t₂ ≤ r') :
        |drift κ u x t₁ - drift κ u x t₂| ≤ 4 * ε := by
      rcases le_total (2 * t₁) r' with h5 | h5
      · exact (h t₁ h1 h5).abs_drift_sub_le hκ hW hε (hr.trans_le h1) ⟨le_rfl, by linarith⟩ ⟨h2, h3⟩
      · have h6 := h (r' / 2) (by linarith) (by linarith)
        exact h6.abs_drift_sub_le hκ hW hε (by linarith) ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩
    push_cast
    rcases le_total t' (2 * t) with h1 | h1
    · have h2 := hwin ht htt h1 ht'
      have h3 : 0 ≤ 4 * ε := (abs_nonneg _).trans h2
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · have h2 := hwin ht (by linarith) le_rfl (h1.trans ht')
      have h3 := ih (t := 2 * t) (by linarith) h1 (by rw [pow_succ] at hn; linarith)
      have h4 := abs_sub_le (drift κ u x t) (drift κ u x (2 * t)) (drift κ u x t')
      linarith

/-- On short pieces a map is near one translate on a whole half circle. -/
theorem exists_translate (hr : 0 < r) (hrr : 2 * r ≤ r')
    (h : ∀ t, r ≤ t → 2 * t ≤ r' → IsNearTranslate W ε u x t (2 * t)) {z : ℂ} (hz : z ∈ upperHalf)
    (h1 : r ≤ ‖z - x‖) (h2 : ‖z - x‖ ≤ r') :
    ∃ s > 0, relDist (u z) (scaleFibre s (W (z - x))) ≤ ε ∧
      relDist (u (x + ‖z - x‖ * Complex.I)) (scaleFibre s (W (‖z - x‖ * Complex.I))) ≤ ε := by
  have key {t : ℝ} (h3 : IsNearTranslate W ε u x t (2 * t)) (h4 : t ≤ ‖z - x‖)
      (h5 : ‖z - x‖ ≤ 2 * t) : ∃ s > 0, relDist (u z) (scaleFibre s (W (z - x))) ≤ ε ∧
        relDist (u (x + ‖z - x‖ * Complex.I)) (scaleFibre s (W (‖z - x‖ * Complex.I))) ≤ ε := by
    obtain ⟨s, hs, h6⟩ := h3
    refine ⟨s, hs, h6 z hz h4 h5, ?_⟩
    have h7 := h6 (x + ‖z - x‖ * Complex.I) (by simp [upperHalf])
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      norm_norm] at h7
    exact h7 h4 h5
  rcases le_total (2 * ‖z - x‖) r' with h5 | h5
  · exact key (h _ h1 h5) le_rfl (by linarith)
  · exact key (h (r' / 2) (by linarith) (by linarith)) (by linarith) (by linarith)

/-- **Maps with a small drift** are near one translate. -/
theorem isNearTranslate_of_drift (hκ : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      W (a * z) = scaleFibre (a ^ κ) (W z)) (hW : ∀ z ∈ upperHalf, z ≠ 0 → (W z).2 ≠ 0)
    (hε : ε ≤ 1 / 8) (hδ : δ ≤ 1 / 4) (hr : 0 < r) (hrr : 2 * r ≤ r')
    (h : ∀ t, r ≤ t → 2 * t ≤ r' → IsNearTranslate W ε u x t (2 * t))
    (hd : ∀ t ∈ Icc r r', |drift κ u x t - drift κ u x r| ≤ δ) :
    IsNearTranslate W (6 * ε + 2 * δ) u x r r' := by
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  have hWI := hW _ hI Complex.I_ne_zero
  have hm := norm_pos_iff.2 hWI
  set s := Real.exp (drift κ u x r) / ‖(W Complex.I).2‖
  have hs : 0 < s := by positivity
  refine ⟨s, hs, fun z hz h1 h2 => ?_⟩
  set t := ‖z - x‖
  have ht : 0 < t := hr.trans_le h1
  have hzx : z - x ∈ upperHalf := by simpa [upperHalf] using hz
  have hz0 : z - x ≠ 0 := norm_pos_iff.1 ht
  obtain ⟨s', hs', h3, h4⟩ := exists_translate hr hrr h hz h1 h2
  have h5 := abs_le.1 (abs_drift_sub_log_le hκ hWI (by linarith) hs' ht h4)
  have h6 := abs_le.1 (hd t ⟨h1, h2⟩)
  have h7 : Real.log (s' / s) = Real.log (s' * ‖(W Complex.I).2‖) - drift κ u x r := by
    rw [Real.log_div hs'.ne' hs.ne', Real.log_div (Real.exp_pos _).ne' hm.ne', Real.log_exp,
      Real.log_mul hs'.ne' hm.ne']
    ring
  have h8 : |Real.log (s' / s)| ≤ 2 * ε + δ := abs_le.2 ⟨by linarith, by linarith⟩
  have h9 : |s' / s - 1| ≤ 2 * (2 * ε + δ) := by
    have h10 := Real.abs_exp_sub_one_le (x := Real.log (s' / s)) (by linarith)
    rw [Real.exp_log (by positivity)] at h10
    linarith
  have hWz := hW _ hzx hz0
  have h10 := relDist_le (y := scaleFibre s' (W (z - x))) (z := scaleFibre s (W (z - x)))
    (smul_ne_zero hs'.ne' hWz) (smul_ne_zero hs.ne' hWz) (u z)
  rw [relDist_scaleFibre_self hWz s' hs] at h10
  have h11 := relDist_nonneg (u z) (scaleFibre s' (W (z - x)))
  have h12 := abs_nonneg (s' / s - 1)
  nlinarith

end KnotContact.Compactness
