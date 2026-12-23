/-
The edge of a disc with bands between its ends.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.GapStrip
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The edge of a disc with bands

The edge of the disc with bands runs, in the disc, along the edges of the ends and then through the
gaps between them.  The angles of a gap are those of an end only at the two ends of the gap.

## Main results

* `FarFloer.Contact.BandedDisc.exists_of_profile_eq_zero`: the points of the edge.
* `FarFloer.Contact.BandedDisc.eq_or_of_exp_gap`: where the angles of gaps and ends meet.
-/

open Set Function Filter Complex
open scoped Topology ContDiff Real

noncomputable section

namespace FarFloer.Contact.BandedDisc

variable {d : ℕ}

/-- The half width grows with the height. -/
theorem halfWidth_lt_halfWidth (hd : 0 < d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < 1) :
    halfWidth d s < halfWidth d t := by
  refine div_lt_div_of_pos_right (Real.arccos_lt_arccos ?_ ?_ ?_) (by positivity)
  · nlinarith
  · nlinarith
  · nlinarith

/-- Angles of two gaps are equal only if the gaps are. -/
theorem eq_of_exp_gap (hd : 0 < d) {h : ℝ} (h0 : 0 < h) {i j : ℕ} (hi : i < 2 * d)
    (hj : j < 2 * d) {x y : ℝ} (hx : x ∈ Icc (π * i / d + h) (π * (i + 1) / d - h))
    (hy : y ∈ Icc (π * j / d + h) (π * (j + 1) / d - h))
    (he : exp ((x : ℂ) * I) = exp ((y : ℂ) * I)) : i = j ∧ x = y := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
  have hn' : x = y + n * (2 * π) := by
    simpa using congrArg im hn
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (i : ℤ) - j - 2 * d * n := ⟨_, rfl⟩
  have h1 : π / d * N = y - π * j / d - (x - π * i / d) := by
    rw [hN, hn']
    push_cast
    field_simp
    ring
  have h2 : π * (i + 1) / d = π * i / d + π / d := by ring
  have h3 : π * (j + 1) / d = π * j / d + π / d := by ring
  rw [h2] at hx
  rw [h3] at hy
  have hp : 0 < π / d := by positivity
  have h4 : N = 0 := by
    have h5 : (N : ℝ) < 1 := by
      by_contra! h6
      nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h6 : -1 < (N : ℝ) := by
      by_contra! h6
      nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h7 : N < 1 := by exact_mod_cast h5
    have h8 : -1 < N := by exact_mod_cast h6
    omega
  have h5 : n = 0 := by
    rw [h4] at hN
    rcases lt_trichotomy n 0 with h' | h' | h'
    · nlinarith
    · exact h'
    · nlinarith
  subst h5
  refine ⟨by omega, by rw [hn']; simp⟩

/-- The angle of a gap is the angle of an end only at the two ends of the gap. -/
theorem eq_or_of_exp_gap (hd : 0 < d) {h : ℝ} (h0 : 0 < h) {i j : ℕ} (hi : i < 2 * d)
    (hj : j < 2 * d) {x y : ℝ} (hx : x ∈ Icc (π * i / d + h) (π * (i + 1) / d - h))
    (hy : |y| ≤ h) (he : exp ((x : ℂ) * I) = exp (((π * j / d + y : ℝ) : ℂ) * I)) :
    j = i ∧ y = h ∧ x = π * i / d + h ∨
      j = (i + 1) % (2 * d) ∧ y = -h ∧ x = π * (i + 1) / d - h := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
  have hn' : x = π * j / d + y + n * (2 * π) := by
    simpa using congrArg im hn
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (j : ℤ) + 2 * d * n - i := ⟨_, rfl⟩
  have h1 : π / d * N = x - π * i / d - y := by
    rw [hN, hn']
    push_cast
    field_simp
    ring
  have h2 : π * (i + 1) / d = π * i / d + π / d := by ring
  rw [h2] at hx ⊢
  have hp : 0 < π / d := by positivity
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have h3 : N = 0 ∨ N = 1 := by
    have h5 : (N : ℝ) < 2 := by
      by_contra! h6
      nlinarith [hx.1, hx.2]
    have h6 : -1 < (N : ℝ) := by
      by_contra! h6
      nlinarith [hx.1, hx.2]
    have h7 : N < 2 := by exact_mod_cast h5
    have h8 : -1 < N := by exact_mod_cast h6
    omega
  rcases h3 with h3 | h3
  · rw [h3, Int.cast_zero, mul_zero] at h1
    have h4 : n = 0 := by
      rw [h3] at hN
      rcases lt_trichotomy n 0 with h' | h' | h'
      · nlinarith
      · exact h'
      · nlinarith
    subst h4
    refine Or.inl ⟨by omega, by linarith [hx.1], by linarith [hx.1]⟩
  · rw [h3, Int.cast_one, mul_one] at h1
    refine Or.inr ⟨?_, by linarith [hx.2], by linarith [hx.2]⟩
    rw [h3] at hN
    have h4 : n = 0 ∨ n = 1 := by
      have h5 : n < 2 := by nlinarith
      have h6 : -1 < n := by nlinarith
      omega
    rcases h4 with rfl | rfl
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have h5 : i + 1 = 2 * d + j := by omega
      rw [h5, Nat.add_mod_left, Nat.mod_eq_of_lt hj]

/-- Zeros of the profile on one ray are equal. -/
theorem eq_of_mem_ray {ζ ξ u : ℂ} (hζ : normSq ζ < 5) (hξ : normSq ξ < 5)
    (h0 : profile d ζ = 0) (h1 : profile d ξ = 0) (h : ζ = ‖ζ‖ * u) (h' : ξ = ‖ξ‖ * u) :
    ζ = ξ := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [h, h', mul_zero, mul_zero]
  · have h2 := eq_of_profile_eq_zero (d := d) hu (norm_nonneg ζ) (norm_nonneg ξ)
      (by rwa [real_smul, ← h]) (by rwa [real_smul, ← h']) (by rwa [real_smul, ← h])
      (by rwa [real_smul, ← h'])
    rw [h, h', h2]

/-- The centre is not on the edge. -/
theorem ne_zero_of_profile_eq_zero {ζ : ℂ} (h5 : normSq ζ < 5) (h0 : profile d ζ = 0) :
    ζ ≠ 0 := fun h => by
  have h1 := (exists_deriv_profile_neg h5 h0).1
  rw [h, ← rayProfile_of_neg (h ▸ h1).le] at h0
  exact (rayProfile_zero_pos d).ne' h0

/-- A zero of the profile is near the edge of an end or on the ray of a gap. -/
theorem exists_of_profile_eq_zero (hd : 0 < d) {ζ : ℂ} (h5 : normSq ζ < 5)
    (h0 : profile d ζ = 0) : ∃ j < 2 * d,
      (∃ z ∈ band d, 0 < z.im ∧ z.im ≤ 3 / 16 ∧ endMap d j z = ζ) ∨
      ∃ x ∈ Icc (π * j / d + halfWidth d (3 / 16)) (π * (j + 1) / d - halfWidth d (3 / 16)),
        ζ = ‖ζ‖ * exp (x * I) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : 0 < π / d := by positivity
  obtain ⟨h, hh⟩ : ∃ h, h = halfWidth d (3 / 16) := ⟨_, rfl⟩
  obtain ⟨N, y, hy, hN⟩ : ∃ (N : ℤ) (y : ℝ), y ∈ Ico (-h) (π / d - h) ∧
      ζ.arg = π * N / d + y := by
    refine ⟨toIcoDiv hp (-h) ζ.arg, toIcoMod hp (-h) ζ.arg, ?_, ?_⟩
    · have := toIcoMod_mem_Ico hp (-h) ζ.arg
      rwa [show -h + π / d = π / d - h by ring] at this
    · rw [← self_sub_toIcoDiv_zsmul hp (-h) ζ.arg, zsmul_eq_mul]
      ring
  obtain ⟨j, hj, n, hn⟩ : ∃ j < 2 * d, ∃ n : ℤ, N = j + 2 * d * n := by
    have h1 : (0 : ℤ) < 2 * d := by omega
    refine ⟨(N % (2 * d)).toNat, ?_, N / (2 * d), ?_⟩
    · have := Int.emod_lt_of_pos N h1
      omega
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h1.ne'), Int.emod_add_mul_ediv]
  have hζ : ζ = ‖ζ‖ * exp ((π * j / d + y : ℝ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I ζ]
    congr 1
    refine exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    rw [hN, hn]
    push_cast
    field_simp
    ring
  refine ⟨j, hj, ?_⟩
  rcases le_or_gt y h with hyh | hyh
  · obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨y, 5 - normSq ζ⟩ := ⟨_, rfl⟩
    have hre : z.re = y := by rw [hz]
    have him : z.im = 5 - normSq ζ := by rw [hz]
    have hpos : 0 < z.im := (sub_pos.2 h5).trans_eq him.symm
    have hne := ne_zero_of_profile_eq_zero h5 h0
    have hζ0 : 0 < normSq ζ := normSq_pos.2 hne
    have h5' : z.im < 5 := him.trans_lt (sub_lt_self _ hζ0)
    have hE : endMap d j z = ζ := by
      rw [endMap, exp_add, him, sub_sub_cancel, normSq_eq_norm_sq, Real.log_pow, Nat.cast_two,
        mul_div_cancel_left₀ _ two_ne_zero, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 hne), hre]
      exact hζ.symm
    have hyh' : |y| ≤ h := abs_le.2 ⟨hy.1, hyh⟩
    have hcos : -((3 / 16 : ℝ) ^ 2 / 2) ≤ Real.cos (2 * d * y) := by
      have h1 : |2 * d * y| ≤ Real.arccos (-((3 / 16 : ℝ) ^ 2 / 2)) := by
        rw [hh, halfWidth, le_div_iff₀ (by positivity)] at hyh'
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * d)]
        linarith
      rw [← Real.cos_abs, ← Real.cos_arccos (x := -((3 / 16 : ℝ) ^ 2 / 2)) (by norm_num)
        (by norm_num)]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, h1.trans (Real.arccos_le_pi _)⟩
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ h1
    have hlt : z.im < 1 := by
      by_contra! h1
      have h2 : lobes d ζ = normSq ζ ^ d * Real.cos (2 * d * y) := by
        rw [← hE, lobes_endMap hd h5', hE, him, sub_sub_cancel, hre]
      have h3 : -((3 / 16 : ℝ) ^ 2 / 2) ≤ lobes d ζ / denom ζ ^ d := by
        rw [h2, le_div_iff₀ (pow_pos (denom_pos ζ) d)]
        have h4 : normSq ζ ^ d ≤ denom ζ ^ d := pow_le_pow_left₀ hζ0.le
          (le_add_of_nonneg_right (expNegInvGlue.nonneg _)) d
        nlinarith [pow_pos hζ0 d]
      have h4 : profile d ζ = lobes d ζ / denom ζ ^ d + z.im ^ 2 / 2 := by rw [profile, him]
      nlinarith
    have hb : z ∈ band d := by
      refine ⟨?_, abs_lt.2 ⟨by linarith, hlt⟩⟩
      rw [hre]
      exact hyh'.trans_lt (hh ▸ halfWidth_lt hd (by rw [abs_of_pos] <;> norm_num))
    refine Or.inl ⟨z, hb, hpos, ?_, hE⟩
    have h1 : bandProfile d z = 0 := by rw [← profile_endMap hd hlt.le (j := j), hE, h0]
    rw [bandProfile_eq_zero_iff hd hb.1.le hb.2, hre] at h1
    by_contra! h2
    have h3 := halfWidth_lt_halfWidth hd (by norm_num) h2 hlt
    rw [← h1, ← hh] at h3
    exact h3.not_ge hyh'
  · refine Or.inr ⟨π * j / d + y, ⟨add_le_add le_rfl (hh.symm.trans_le hyh.le), ?_⟩, hζ⟩
    have : π * (j + 1) / d = π * j / d + π / d := by ring
    linarith [hy.2]

end FarFloer.Contact.BandedDisc
