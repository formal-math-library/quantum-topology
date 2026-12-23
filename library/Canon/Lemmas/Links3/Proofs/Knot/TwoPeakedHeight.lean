import Canon.Bridge.Proofs.Knot.BridgeNumber
import Canon.Bridge.Proofs.Knot.BridgePlat.Peaks
import Canon.Other.Proofs.Lemmas.Knot.BridgeSum.Position
import Canon.Published3.Knot.BridgePosition

/-!
# Knots with two peaks

The proof that two-bridge knots are closures of rational tangles uses knots of period one whose
height rises and falls between four critical parameters a period, two below a level and two above it
(`Canon.BridgePlat.IsTwoPeaked`).  These are the knots in bridge position with two bridges, the
level being the height of a dividing plane.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function

namespace Published3.Links.TwoPeakedHeight

open Canon Canon.BridgePlat

variable {f : ℝ → ℝ} {t : ℤ → ℝ} {c : ℝ}

/-- The local maxima of a two-peaked function are the critical parameters with odd numbers. -/
theorem isLocalMax_iff (h : IsTwoPeaked f t c) (hf : Continuous f) {s : ℝ} :
    IsLocalMax f s ↔ ∃ i, ¬ Even i ∧ s = t i := by
  rw [h.hasSimpleCriticalPoints.isLocalMax_iff hf]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨i, rfl⟩ := h.exists_eq_of_deriv_eq_zero h₁
    exact ⟨i, fun hi => h₂.not_gt (h.deriv_deriv_pos hi), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨h.crit i, h.deriv_deriv_neg hi⟩

/-- The local minima of a two-peaked function lie below the level. -/
theorem lt_of_isLocalMin (h : IsTwoPeaked f t c) (hf : Continuous f) {s : ℝ}
    (hs : IsLocalMin f s) : f s < c := by
  obtain ⟨i, rfl⟩ := h.exists_eq_of_deriv_eq_zero hs.deriv_eq_zero
  by_cases hi : Even i
  · exact h.low i hi
  · have h₁ := ((h.hasSimpleCriticalPoints.neg.isLocalMax_iff hf.neg).1 hs.neg).2
    have e : deriv (fun s => -f s) = fun s => -deriv f s := funext fun _ => deriv.fun_neg
    rw [e, deriv.fun_neg, neg_lt_zero] at h₁
    exact absurd h₁ (h.deriv_deriv_neg hi).not_gt

/-- A two-peaked periodic function has two local maxima a period. -/
theorem ncard_peaks_eq_two (h : IsTwoPeaked f t c) (hf : Continuous f) (hper : Periodic f 1) :
    (peaks f).ncard = 2 := by
  have h4 : t 4 = t 0 + 1 := h.add_four 0
  rw [ncard_peaks hper (t 0), ncard_eq_two]
  refine ⟨t 1, t 3, (h.strictMono (by norm_num)).ne, Subset.antisymm ?_ ?_⟩
  · rintro s ⟨⟨h0, h1⟩, hs⟩
    obtain ⟨i, hi, rfl⟩ := (isLocalMax_iff h hf).1 hs
    rw [← h4] at h1
    have h0' := h.strictMono.le_iff_le.1 h0
    have h1' := h.strictMono.lt_iff_lt.1 h1
    interval_cases i
    · exact absurd (by decide) hi
    · exact Or.inl rfl
    · exact absurd (by decide) hi
    · exact Or.inr rfl
  · rintro s (rfl | rfl) <;>
    exact ⟨⟨h.strictMono.monotone (by norm_num), h4 ▸ h.strictMono (by norm_num)⟩,
      (isLocalMax_iff h hf).2 ⟨_, by decide, rfl⟩⟩

/-- **Knots with two peaks.** A knot is in bridge position with two bridges, and the plane at the
height `c` is a dividing plane, exactly when its height in period one is two-peaked at the level
`c`. -/
theorem isBridgePosition_two_iff {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsBridgePosition K 2 c ↔ ∃ t, IsTwoPeaked (fun s => K.toPeriodOneKnot.curve s 2) t c := by
  have hc : (2 * π : ℝ) ≠ 0 := by positivity
  have hcd := K.toPeriodOneKnot.contDiff_curve_apply 2
  have hper : Periodic (fun s => K.toPeriodOneKnot.curve s 2) 1 :=
    K.toPeriodOneKnot.periodic_curve.comp fun p => p 2
  have hval : ∀ s, K.toPeriodOneKnot.curve s 2 = K.height 0 (2 * π * s) := fun s => rfl
  have hmax : ∀ {g : ℝ → ℝ} {s : ℝ}, IsLocalMax (fun u => g (2 * π * u)) s ↔
      IsLocalMax g (2 * π * s) := fun {g s} => by
    constructor
    · intro hs
      rw [← mul_div_cancel_left₀ s hc] at hs
      have hs' := hs.comp_continuous (g := fun u : ℝ => u / (2 * π))
        (continuous_id.div_const _).continuousAt
      convert hs' using 1
      funext u
      simp only [Function.comp, mul_div_cancel₀ u hc]
    · exact fun hs => hs.comp_continuous (g := fun u : ℝ => 2 * π * u)
        (continuous_const.mul continuous_id).continuousAt
  constructor
  · rintro ⟨⟨hM, hn⟩, hhigh, hlow⟩
    refine exists_isTwoPeaked hcd hper
      ((Canon.Knot.isMorse_iff _).1 ((Knot.Link.isMorse_toPeriodOne_iff K).2 hM)) ?_
      (fun s hs => hhigh _ (hmax.1 hs)) fun s hs => ?_
    · rw [← Canon.Knot.numMaxima_eq_ncard_peaks]
      rw [hM.encard_heightMaxima] at hn
      exact_mod_cast hn
    · have hmin := (hmax (g := fun u => -K.height 0 u)).1 hs |>.neg
      simp only [neg_neg] at hmin
      exact hlow _ hmin
  · rintro ⟨t, h⟩
    have hM : K.IsMorse := (Knot.Link.isMorse_toPeriodOne_iff K).1
      ((Canon.Knot.isMorse_iff _).2 h.hasSimpleCriticalPoints)
    refine ⟨⟨hM, ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
    · rw [hM.encard_heightMaxima, Canon.Knot.numMaxima_eq_ncard_peaks,
        ncard_peaks_eq_two h hcd.continuous hper]
    · rw [← mul_div_cancel₀ s hc] at hs ⊢
      obtain ⟨i, hi, h'⟩ := (isLocalMax_iff h hcd.continuous).1 (hmax.2 hs)
      rw [h']
      exact h.high i hi
    · rw [← mul_div_cancel₀ s hc] at hs ⊢
      have h' := (hmax (g := fun u => -K.height 0 u)).2 hs.neg |>.neg
      simp only [neg_neg] at h'
      exact lt_of_isLocalMin h hcd.continuous h'

end Published3.Links.TwoPeakedHeight

end
