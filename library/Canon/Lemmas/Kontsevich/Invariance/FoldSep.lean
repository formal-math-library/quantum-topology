/-
A window of parameters of a smooth family of knots stays away from the rest of the knot.
-/
import Canon.Lemmas.Kontsevich.Invariance.Defs

/-!
# The inner part of a window is far from the rest of the knot

Let `F` be a smooth family of knots in `ℝ³`, let `s₀` be a parameter of the circle and let
`0 < r < 1`.  The parameters within `3 r / 4` of `s₀` form the inner part of the window of radius
`r` around `s₀`; the parameters at distance at least `r` from every translate of `s₀` by a
period lie outside the window.  Since a knot has no double points and the circle is compact,
the points of the inner part stay at a distance bounded below from the points outside the
window, and the bound can be chosen uniformly for the times in a compact interval.

## Main results

* `Kontsevich.Invariance.exists_fold_sep`: the uniform lower bound for the times within `1` of a
  given time.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- A parameter of the inner part of the window and a parameter of the fundamental arc outside
the window never differ by a multiple of the period. -/
theorem sub_ne_int_mul_two_pi_of_window {s₀ r s t : ℝ} (hr : 0 < r)
    (hs : s ∈ Icc (s₀ - 3 * r / 4) (s₀ + 3 * r / 4))
    (ht : t ∈ Icc (s₀ + r) (s₀ + 2 * Real.pi - r)) (k : ℤ) : s - t ≠ k * (2 * Real.pi) := by
  intro h
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : (k : ℝ) * (2 * Real.pi) < 0 := by
    rw [← h]
    linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by
    rw [← h]
    linarith [hs.1, ht.2]
  have h3 : (k : ℝ) < 0 := by
    by_contra hk
    exact absurd h1 (not_lt.2 (mul_nonneg (not_lt.1 hk) hpi.le))
  have h4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h2 hpi.le
  have h5 : k < 0 := by exact_mod_cast h3
  have h6 : -1 < k := by exact_mod_cast h4
  omega

/-- A parameter that is at distance at least `r` from every translate of `s₀` by a period has a
translate by a period in the fundamental arc `[s₀ + r, s₀ + 2 π - r]` outside the window. -/
theorem exists_int_add_mem_Icc_of_forall_le_abs {s₀ r t : ℝ}
    (ht : ∀ k : ℤ, r ≤ |t + k * (2 * Real.pi) - s₀|) :
    ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Icc (s₀ + r) (s₀ + 2 * Real.pi - r) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hmem := toIcoMod_mem_Ico hpi s₀ t
  have heq : toIcoMod hpi s₀ t = t + (-toIcoDiv hpi s₀ t : ℤ) * (2 * Real.pi) := by
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  rw [heq] at hmem
  refine ⟨-toIcoDiv hpi s₀ t, ?_, ?_⟩
  · have h := ht (-toIcoDiv hpi s₀ t)
    rw [abs_of_nonneg (by linarith [hmem.1])] at h
    linarith
  · have h := ht (-toIcoDiv hpi s₀ t - 1)
    have hcast : ((-toIcoDiv hpi s₀ t - 1 : ℤ) : ℝ) = ((-toIcoDiv hpi s₀ t : ℤ) : ℝ) - 1 := by
      push_cast
      ring
    rw [hcast, abs_of_nonpos (by linarith [hmem.2])] at h
    linarith

/-- In a smooth family of knots the points of the inner part of a window of parameters stay at
a distance at least `d > 0` from the points outside the window, uniformly for the times within
`1` of `e`. -/
theorem exists_fold_sep {F : ℝ → Knot3} (hF : IsSmoothFamily F) (e s₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ w, |w - e| ≤ 1 → ∀ s, |s - s₀| ≤ 3 * r / 4 → ∀ t,
      (∀ k : ℤ, r ≤ |t + k * (2 * Real.pi) - s₀|) → d ≤ dist (F w 0 s) (F w 0 t) := by
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  -- the compact set of times, inner parameters and outer parameters of the fundamental arc
  have hC : IsCompact (Icc (e - 1) (e + 1) ×ˢ
      (Icc (s₀ - 3 * r / 4) (s₀ + 3 * r / 4) ×ˢ Icc (s₀ + r) (s₀ + 2 * Real.pi - r))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hne : (Icc (e - 1) (e + 1) ×ˢ
      (Icc (s₀ - 3 * r / 4) (s₀ + 3 * r / 4) ×ˢ Icc (s₀ + r) (s₀ + 2 * Real.pi - r))).Nonempty :=
    ⟨(e, s₀, s₀ + r), mk_mem_prod ⟨by linarith, by linarith⟩
      (mk_mem_prod ⟨by linarith, by linarith⟩ ⟨le_refl _, by linarith⟩)⟩
  -- the distance between the two points of the knot, as a continuous function
  have hg : Continuous fun p : ℝ × ℝ => F p.1 0 p.2 := hF.continuous
  have hφ : Continuous fun p : ℝ × ℝ × ℝ => dist (F p.1 0 p.2.1) (F p.1 0 p.2.2) :=
    (hg.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).dist
      (hg.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  obtain ⟨p₀, hp₀, hmin⟩ := hC.exists_isMinOn hne hφ.continuousOn
  refine ⟨dist (F p₀.1 0 p₀.2.1) (F p₀.1 0 p₀.2.2), dist_pos.2 fun h => ?_, ?_⟩
  · -- the minimum is positive: a knot has no double point
    obtain ⟨k, hk⟩ := ((F p₀.1).injective h).2
    exact sub_ne_int_mul_two_pi_of_window hr hp₀.2.1 hp₀.2.2 k hk
  · intro w hw s hs t ht
    obtain ⟨k, hk⟩ := exists_int_add_mem_Icc_of_forall_le_abs ht
    have hper : F w 0 (t + k * (2 * Real.pi)) = F w 0 t := ((F w).periodic 0).int_mul k t
    rw [← hper]
    rw [abs_le] at hw hs
    exact isMinOn_iff.1 hmin (w, s, t + k * (2 * Real.pi))
      (mk_mem_prod ⟨by linarith [hw.1], by linarith [hw.2]⟩
        (mk_mem_prod ⟨by linarith [hs.1], by linarith [hs.2]⟩ hk))

end Invariance

end Kontsevich
