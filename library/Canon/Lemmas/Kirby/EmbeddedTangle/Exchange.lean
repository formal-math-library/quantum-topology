/-
Two halves of a rectangle change places.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An isotopy of a rectangle that exchanges its halves

The left and the right half of the rectangle `(0, 1) × (-1, 1)` become thinner, the left one in
front and the right one behind, pass each other, and become as thick as before.

## Main definitions

* `Kirby.exchange`: this motion on the two halves.

## Main results

* `Kirby.exists_isSupportedFamily_exchange`: a motion of the rectangle that extends it.
-/

open Filter Function Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace Kirby

/-- The part of the way that the halves have gone. -/
def exchangeShift (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * s - 1 / 2)

/-- How far the halves are apart, the one in front of the other. -/
def exchangeDepth (s : ℝ) : ℝ :=
  Real.smoothTransition (4 * s) * Real.smoothTransition (4 - 4 * s)

/-- The halves `x < 1 / 2` and `1 / 2 < x` change places, the first one in front. -/
def exchange (s : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  if q.1 < 1 / 2 then
    (q.1 + exchangeShift s / 2, (1 - 3 / 4 * exchangeDepth s) * q.2 - exchangeDepth s / 2)
  else (q.1 - exchangeShift s / 2, (1 - 3 / 4 * exchangeDepth s) * q.2 + exchangeDepth s / 2)

theorem contDiff_exchangeShift : ContDiff ℝ ∞ exchangeShift :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_exchangeDepth : ContDiff ℝ ∞ exchangeDepth :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem exchangeShift_mem (s : ℝ) : exchangeShift s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem exchangeDepth_mem (s : ℝ) : exchangeDepth s ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- While the halves pass each other, they are far apart. -/
theorem exchangeShift_or (s : ℝ) :
    exchangeShift s = 0 ∨ exchangeShift s = 1 ∨ exchangeDepth s = 1 := by
  rcases le_or_gt s (1 / 4) with h | h
  · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by linarith))
  rcases le_or_gt (3 / 4) s with h' | h'
  · exact Or.inr (Or.inl (Real.smoothTransition.one_of_one_le (by linarith)))
  · refine Or.inr (Or.inr ?_)
    rw [exchangeDepth, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem exchange_zero (q : ℝ × ℝ) : exchange 0 q = q := by
  have h1 : exchangeShift 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h2 : exchangeDepth 0 = 0 := by simp [exchangeDepth]
  simp [exchange, h1, h2]

theorem exchange_one (q : ℝ × ℝ) :
    exchange 1 q = if q.1 < 1 / 2 then (q.1 + 1 / 2, q.2) else (q.1 - 1 / 2, q.2) := by
  have h1 : exchangeShift 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have h2 : exchangeDepth 1 = 0 := by simp [exchangeDepth]
  simp [exchange, h1, h2]

/-- The two halves of the rectangle without small margins. -/
def exchangeWindow (δ : ℝ) : Set (ℝ × ℝ) :=
  (Icc (δ / 2) ((1 - δ) / 2) ∪ Icc ((1 + δ) / 2) (1 - δ / 2)) ×ˢ Icc (-1 + δ) (1 - δ)

/-- **The halves of a rectangle change places**, the left one in front. -/
theorem exists_isSupportedFamily_exchange {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ : ℝ → ℝ × ℝ → ℝ × ℝ) (τ : ℝ → ℝ), IsSupportedFamily (Ioo 0 1 ×ˢ Ioo (-1) 1) φ ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
        ∀ᶠ q in 𝓝ˢ (exchangeWindow δ), ∀ t, φ t q = exchange (τ t) q := by
  have hW : IsOpen {q : ℝ × ℝ | q.1 ≠ 1 / 2} := isOpen_ne_fun continuous_fst continuous_const
  have hwin : ∀ q ∈ exchangeWindow δ, q.2 ∈ Icc (-1 + δ) (1 - δ) ∧
      ((q.1 < 1 / 2 ∧ q.1 ∈ Icc (δ / 2) ((1 - δ) / 2)) ∨
        (¬ q.1 < 1 / 2 ∧ q.1 ∈ Icc ((1 + δ) / 2) (1 - δ / 2))) := by
    rintro q ⟨h | h, h'⟩
    · exact ⟨h', Or.inl ⟨by linarith [h.2], h⟩⟩
    · exact ⟨h', Or.inr ⟨by linarith [h.1], h⟩⟩
  have hKW : exchangeWindow δ ⊆ {q : ℝ × ℝ | q.1 ≠ 1 / 2} := fun q hq => by
    rcases (hwin q hq).2 with h | h
    · exact h.1.ne
    · exact fun e => by linarith [h.2.1, e.le, e.ge]
  have hs := contDiff_exchangeShift
  have hd := contDiff_exchangeDepth
  have hf : ContDiffOn ℝ ∞ (uncurry exchange) (univ ×ˢ {q : ℝ × ℝ | q.1 ≠ 1 / 2}) := by
    rintro ⟨s, q⟩ ⟨-, hq⟩
    have hq1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1) (s, q) := continuousAt_snd.fst
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_gt_of_ne hq with h | h
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun p : ℝ × ℝ × ℝ =>
        (p.2.1 + exchangeShift p.1 / 2,
          (1 - 3 / 4 * exchangeDepth p.1) * p.2.2 - exchangeDepth p.1 / 2)) (by fun_prop) ?_
      filter_upwards [hq1.eventually_lt continuousAt_const h] with p hp
      exact if_pos hp
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun p : ℝ × ℝ × ℝ =>
        (p.2.1 - exchangeShift p.1 / 2,
          (1 - 3 / 4 * exchangeDepth p.1) * p.2.2 + exchangeDepth p.1 / 2)) (by fun_prop) ?_
      filter_upwards [continuousAt_const.eventually_lt hq1 h] with p hp
      exact if_neg hp.not_gt
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (exchange s) (exchangeWindow δ) := by
    rintro s - ⟨x, y⟩ hq ⟨x', y'⟩ hq' e
    obtain ⟨hy, hx⟩ := hwin _ hq
    obtain ⟨hy', hx'⟩ := hwin _ hq'
    have h1 := exchangeDepth_mem s
    have h2 : 0 < 1 - 3 / 4 * exchangeDepth s := by linarith [h1.2]
    simp only [exchange] at e hy hy' hx hx'
    have hne : ∀ {a a' b b' : ℝ}, a ∈ Icc (δ / 2) ((1 - δ) / 2) →
        a' ∈ Icc ((1 + δ) / 2) (1 - δ / 2) → b ∈ Icc (-1 + δ) (1 - δ) → b' ∈ Icc (-1 + δ) (1 - δ) →
        a + exchangeShift s / 2 = a' - exchangeShift s / 2 →
        (1 - 3 / 4 * exchangeDepth s) * b - exchangeDepth s / 2 ≠
          (1 - 3 / 4 * exchangeDepth s) * b' + exchangeDepth s / 2 := by
      intro a a' b b' ha ha' hb hb' h3 h4
      rcases exchangeShift_or s with h | h | h <;> simp only [h] at h3 h4 <;>
        linarith [ha.1, ha.2, ha'.1, ha'.2, hb.1, hb.2, hb'.1, hb'.2]
    rcases hx with ⟨hx, hx0⟩ | ⟨hx, hx0⟩ <;> rcases hx' with ⟨hx', hx0'⟩ | ⟨hx', hx0'⟩ <;>
      simp only [hx, hx', if_true, if_false, Prod.mk.injEq] at e
    · exact Prod.ext (by linarith [e.1]) (mul_left_cancel₀ h2.ne' (by linarith [e.2]))
    · exact absurd e.2 (hne hx0 hx0' hy hy' e.1)
    · exact absurd e.2.symm (hne hx0' hx0 hy' hy e.1.symm)
    · exact Prod.ext (by linarith [e.1]) (mul_left_cancel₀ h2.ne' (by linarith [e.2]))
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ exchangeWindow δ, Bijective (fderiv ℝ (exchange s) q) := by
    intro s _ q hq
    have h2 : (1 - 3 / 4 * exchangeDepth s) ≠ 0 := by linarith [(exchangeDepth_mem s).2]
    have h3 : HasFDerivAt (exchange s) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 - 3 / 4 * exchangeDepth s) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
      rcases lt_or_gt_of_ne (hKW hq) with h | h
      · refine HasFDerivAt.congr_of_eventuallyEq ((hasFDerivAt_fst.add_const
          (exchangeShift s / 2)).prodMk ((hasFDerivAt_snd.const_mul _).sub_const
            (exchangeDepth s / 2))) ?_
        filter_upwards [continuousAt_fst.eventually_lt continuousAt_const h] with p hp
        exact if_pos hp
      · refine HasFDerivAt.congr_of_eventuallyEq ((hasFDerivAt_fst.sub_const
          (exchangeShift s / 2)).prodMk ((hasFDerivAt_snd.const_mul _).add_const
            (exchangeDepth s / 2))) ?_
        filter_upwards [continuousAt_const.eventually_lt continuousAt_fst h] with p hp
        exact if_neg hp.not_gt
    rw [h3.fderiv]
    exact ⟨fun v w e => Prod.ext (Prod.mk.inj e).1 (mul_left_cancel₀ h2 (Prod.mk.inj e).2),
      fun v => ⟨(v.1, v.2 / (1 - 3 / 4 * exchangeDepth s)), Prod.ext rfl (mul_div_cancel₀ _ h2)⟩⟩
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ exchangeWindow δ,
      exchange s q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∨ q ∈ (∅ : Set (ℝ × ℝ)) := by
    rintro s - ⟨x, y⟩ hq
    obtain ⟨hy, hx⟩ := hwin _ hq
    have h1 := exchangeDepth_mem s
    have h2 := exchangeShift_mem s
    have h3 : (1 - 3 / 4 * exchangeDepth s) * (-1 + δ) ≤ (1 - 3 / 4 * exchangeDepth s) * y :=
      mul_le_mul_of_nonneg_left hy.1 (by linarith [h1.2])
    have h4 : (1 - 3 / 4 * exchangeDepth s) * y ≤ (1 - 3 / 4 * exchangeDepth s) * (1 - δ) :=
      mul_le_mul_of_nonneg_left hy.2 (by linarith [h1.2])
    refine Or.inl ?_
    simp only [exchange] at hy hx ⊢
    rcases hx with ⟨hx, hx0⟩ | ⟨hx, hx0⟩ <;> simp only [hx, if_true, if_false, mem_prod, mem_Ioo]
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [h1.1, h1.2, h2.1, h2.2, hx0.1, hx0.2]
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [h1.1, h1.2, h2.1, h2.2, hx0.1, hx0.2]
  obtain ⟨φ, τ, hφ, -, hτ, h0, h1, -, h⟩ := exists_supportedFamily_extending
    ((isCompact_Icc.union isCompact_Icc).prod isCompact_Icc) hW hKW hf
    (fun q _ => exchange_zero q) (isOpen_Ioo.prod isOpen_Ioo) isOpen_empty
    (fun _ _ h => h.1.elim) hinj hder hmaps
  exact ⟨φ, τ, hφ, hτ, h0, h1, h⟩

end Kirby

end
