/-
Paths to the boundary on the surface of two discs with bands.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TorusSurface.Surface

/-!
# Paths on two discs with bands

In each half-plane at the third axis the square roots that give the surface depend continuously on
the time, so every point of it is joined to the last time.

## Main results

* `FurtherProofs.HaydenSundberg.exists_continuous_bandRoot`.
* `FurtherProofs.HaydenSundberg.exists_isPreconnected_of_isBandSurface`.
-/

open scoped Manifold
open Set
open Braid.ClosedBraid (cyl contDiff_cyl)

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} {θ t₀ : ℝ} {ζ₀ : ℂ}

/-- A square root at one time extends to a continuous one. -/
theorem exists_continuous_bandRoot (h : ζ₀ ^ 2 = bandRoot k t₀ θ) :
    ∃ b : ℝ → ℂ, Continuous b ∧ b t₀ = ζ₀ ∧ ∀ t, b t ^ 2 = bandRoot k t θ := by
  suffices H : ∃ b : ℝ → ℂ, Continuous b ∧ ∀ t, b t ^ 2 = bandRoot k t θ by
    obtain ⟨b, hb, hb'⟩ := H
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hb' t₀).trans h.symm) with e | e
    · exact ⟨b, hb, e, hb'⟩
    · exact ⟨-b, hb.neg, by simp [e], fun t => by simp [hb']⟩
  have hw : Continuous fun t => restTime (levelTime t - 2) :=
    contDiff_restTime.continuous.comp (contDiff_levelTime.continuous.sub continuous_const)
  set e := Complex.exp (k * θ * Complex.I) with he
  have hn : e.re ^ 2 + e.im ^ 2 = 1 := by
    have : ‖e‖ = 1 := by
      rw [he, show (k * θ * Complex.I : ℂ) = ((k * θ : ℝ) : ℂ) * Complex.I by push_cast; rfl,
        Complex.norm_exp_ofReal_mul_I]
    rw [← one_pow (M := ℝ) 2, ← this, Complex.sq_norm, Complex.normSq_apply]
    ring
  by_cases h1 : e = -1
  · refine ⟨fun t => (√(2 * restTime (levelTime t - 2) - 1) : ℂ) +
      √(1 - 2 * restTime (levelTime t - 2)) * Complex.I, ?_, fun t => ?_⟩
    · fun_prop
    · rw [bandRoot, ← he, h1]
      beta_reduce
      set w := restTime (levelTime t - 2)
      rcases le_total (2 * w) 1 with h | h
      · rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Complex.ofReal_zero, zero_add, mul_pow,
          Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
        push_cast
        ring
      · rw [Real.sqrt_eq_zero_of_nonpos (show 1 - 2 * w ≤ 0 by linarith), Complex.ofReal_zero,
          zero_mul, add_zero, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
        push_cast
        ring
  · have hpos : 0 < 1 + e.re := by
      refine lt_of_le_of_ne (by nlinarith [sq_nonneg e.im]) fun h => h1 ?_
      have hre : e.re = -1 := by linarith
      refine Complex.ext (by simp [hre]) ?_
      have : e.im ^ 2 = 0 := by rw [hre] at hn; linarith
      simpa using this
    have hq : -(1 + e) ≠ 0 := fun h => h1 (by linear_combination -h)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(1 + e)) two_pos
    refine ⟨fun t => a * (bandRoot k t θ / -(1 + e)) ^ ((2 : ℕ)⁻¹ : ℂ), continuous_const.mul
      (Continuous.cpow ((differentiable_bandRoot θ).continuous.div_const _) continuous_const
        fun t => .inl ?_), fun t => ?_⟩
    · set w := restTime (levelTime t - 2) with hwt
      have hz : bandRoot k t θ = ⟨w * (1 - e.re) - 1, -(w * e.im)⟩ := by
        rw [bandRoot, ← he, ← hwt]
        apply Complex.ext <;> simp
      rw [hz, Complex.div_re, ← add_div]
      refine div_pos ?_ (Complex.normSq_pos.2 hq)
      simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im]
      exact hpos.trans_eq (by linear_combination -w * hn)
    · rw [mul_pow, Complex.cpow_nat_inv_pow _ two_ne_zero, ha, mul_div_cancel₀ _ hq]

variable {n₀ n₁ : ℕ} {L₀ : Knot.Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Knot.Link 𝓘(ℝ, E3) E3 n₁}
  {S : Knot.LinkCobordism L₀ L₁}

/-- **Every point of two discs with bands is joined to the last time.** -/
theorem exists_isPreconnected_of_isBandSurface (hS : IsBandSurface k S) {p : E3 × ℝ}
    (hp : p ∈ S.surface) :
    ∃ C ⊆ S.surface, IsPreconnected C ∧ p ∈ C ∧ ∃ q ∈ C, q.2 = 1 := by
  obtain ⟨x, t⟩ := p
  obtain ⟨ht, θ, -, ζ, hζ, rfl⟩ := exists_pagePoint_eq ((hS _ _).1 hp.1)
  obtain ⟨b, hb, hbt, hb'⟩ := exists_continuous_bandRoot hζ
  have ht1 : t ≤ 1 := hp.2.2
  have hcyl : Continuous fun p : ℝ × ℝ => cyl p θ :=
    (contDiff_cyl contDiff_id contDiff_const).continuous
  refine ⟨(fun u => (pagePoint u θ (b u), u)) '' Icc t 1, image_subset_iff.2 fun u hu =>
    ⟨(hS _ _).2 (bandEq_pagePoint (ht.trans hu.1) (hb' u)), ?_, hu.2⟩,
    isPreconnected_Icc.image _ (Continuous.continuousOn (.prodMk (hcyl.comp ?_) continuous_id)),
    ⟨t, left_mem_Icc.2 ht1, by beta_reduce; rw [hbt]⟩, _, ⟨1, right_mem_Icc.2 ht1, rfl⟩, rfl⟩
  · exact le_trans (by linarith) hu.1
  · exact ((contDiff_levelTime.continuous.add (Complex.continuous_re.comp hb)).sqrt).prodMk
      (Complex.continuous_im.comp hb).neg

end FurtherProofs.HaydenSundberg

end
