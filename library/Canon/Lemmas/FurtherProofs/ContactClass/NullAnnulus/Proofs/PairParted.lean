/-
The strip between two new binding circles can be pulled apart.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairPoint
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PartedBook
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.RoundCoordinates
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pulling the strip between two new binding circles apart

An open book with two more binding circles has a strip between them.  Its half turns, forward and
backward, stay near the two circles, and each of its points keeps its angle about the old binding.
So the half turns of the upper part of the strip miss those of the lower part.

## Main results

* `FurtherProofs.ContactClass.IsPairBook.exists_turn_eq`: the turned strip.
* `FurtherProofs.ContactClass.IsPairBook.isParted`: the strip can be pulled apart.
-/

open Set FarFloer.Contact
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass.IsPairBook

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n n' d : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'} {ρ ρ' : M → ℂ}
  {H H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {t₀ σ : ℝ} {j : Fin n} {e : Fin n → Fin n'} {a b : Fin n'}
  (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b)

include h

/-- A turned point of the strip between the new circles keeps its angle about the old binding. -/
theorem exists_turn_eq {r : ℝ → ℝ} {δ : ℝ} {f : ℝ × ℝ → M}
    (hf : IsPairStrip T j t₀ σ T' ρ' a b r δ f) {s u v : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (-1 : ℝ) 1) (hv : ∀ y ∈ Icc (0 : ℝ) 1,
      π - 3 * π / 4 * u + y * v ∈ Icc (3 * π / 16) (29 * π / 16)) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ 7 / 2 ∧ H' v (f (s, u)) = roundMap T j t₀ σ ζ (3 * π / 4 * u) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · refine ⟨Complex.I, by norm_num, ?_⟩
    rw [hf.apply_zero u hu, h.isTurnedBook.turn_of_mem v (mem_iUnion.2 ⟨b, mem_range_self _⟩),
      h.apply_right, neg_neg]
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · refine ⟨-Complex.I, by norm_num, ?_⟩
    rw [hf.apply_one u hu, h.isTurnedBook.turn_of_mem v (mem_iUnion.2 ⟨a, mem_range_self _⟩),
      h.apply_left]
  have hr : 0 < r s := by
    have : r s ∈ r '' Ioo 0 1 := ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rwa [hf.image_eq] at this
  have hc : ∀ x ∈ Icc (3 * π / 16) (29 * π / 16), ∀ r : ℝ, 0 ≤ r →
      ‖pairPoint (r * Complex.exp (x * Complex.I))‖ ≤ 7 / 2 := by
    intro x hx r hr
    refine norm_pairPoint_le hr (by norm_num) ?_
    have h1 : Real.cos x ≤ Real.cos (3 * π / 16) := by
      rcases le_total x π with h2 | h2
      · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h2 hx.1
      · rw [← Real.cos_two_pi_sub x]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
            (sub_le_iff_le_add.2 ((two_mul _).trans_le (add_le_add le_rfl h2))) (by linarith [hx.2])
    have h2 := (abs_le.1 (Real.cos_bound (x := 3 * π / 16)
      (abs_le.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_four]⟩))).2
    rw [abs_of_nonneg (by positivity)] at h2
    have h3 : (3 * π / 16) ^ 2 ≤ 0.35 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h4 : 0.34 ≤ (3 * π / 16) ^ 2 := by nlinarith [Real.pi_gt_d2]
    nlinarith
  refine ⟨pairPoint (r s * Complex.exp ((π - 3 * π / 4 * u + v : ℝ) * Complex.I)),
    hc _ (by simpa using hv 1 ⟨zero_le_one, le_rfl⟩) _ hr.le, ?_⟩
  rw [hf.apply_eq s ⟨hs0, hs1⟩ u hu]
  exact h.turn_ring _ _ _ _ hr fun y hy => hc _ (hv y hy) _ hr.le

/-- The new pages of angle `0` and `π` in the coordinates about the old binding. -/
theorem roundMap_mem_pages (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {ζ : ℂ}
    {θ : ℝ} (hθ : θ = 0 ∨ θ = π) (hr : |ζ.re| ≤ 36) (hi : -40 ≤ ζ.im)
    (hζ : ζ = -Complex.I ∨ pairFunction ζ ≠ 0 ∧ (pairFunction ζ).im = 0) :
    roundMap T j t₀ σ ζ θ ∈ (⋃ i, range (L' i)) ∪ {q | ρ' q = -1 ∨ ρ' q = 1} := by
  rcases hζ with rfl | ⟨hk, hk0⟩
  · exact Or.inl (mem_iUnion.2 ⟨a, θ, h.apply_left θ⟩)
  have hexp : Complex.exp (θ * Complex.I) = 1 ∨ Complex.exp (θ * Complex.I) = -1 := by
    rcases hθ with rfl | rfl <;> simp
  rcases lt_or_ge ‖ζ‖ 36 with h1 | h1
  · refine Or.inr ?_
    obtain ⟨c, hc⟩ : ∃ c : ℝ, pairFunction ζ = c := ⟨_, Complex.ext rfl (by simpa using hk0)⟩
    rw [hc, Complex.ofReal_ne_zero] at hk
    have hk' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
    rw [mem_ofPred_eq, h.angle_ring ζ θ h1 (hc ▸ hk'), hc, Complex.norm_real, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hk with h2 | h2
    · rw [abs_of_neg h2, Complex.ofReal_neg, div_neg, mul_div_cancel_right₀ _ hk', neg_inj,
        neg_eq_iff_eq_neg]
      exact hexp
    · rw [abs_of_pos h2, mul_div_cancel_right₀ _ hk']
      exact hexp.symm
  rcases eq_or_lt_of_le hi with h2 | h2
  · refine Or.inl (mem_iUnion.2 ⟨e j, t₀ + σ * ζ.re, ?_⟩)
    rw [h.apply_old, ← T.core, roundMap, ← h2]
    simp
  · refine Or.inr ?_
    rw [mem_ofPred_eq, h.angle_eq _ fun ζ' θ' hζ' h4 => ?_, hT.angle_roundMap hσ h2]
    · exact hexp.symm
    · rw [(eq_of_roundMap_eq hσ hσ1 h4 ((Complex.abs_re_le_norm ζ').trans (hζ'.trans (by norm_num)))
        (by linarith [(abs_le.1 ((Complex.abs_im_le_norm ζ').trans hζ')).1]) hr hi).1] at hζ'
      linarith

/-- **Pulling apart.**  The strip between the new binding circles can be pulled apart off the strip
from one of them to the old binding. -/
theorem isParted (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {r : ℝ → ℝ}
    {δ₁ δ₂ ε μ : ℝ} {f g : ℝ × ℝ → M} (hf : IsPairStrip T j t₀ σ T' ρ' a b r δ₁ f)
    (hg : IsRadialStrip T j t₀ σ T' ρ' ε δ₂ g) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {F' : Fin d → ℝ × ℝ → M} (hF : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ ζ θ,
      |ζ.re| ≤ 36 → -40 ≤ ζ.im → ζ.im ≤ 36 → roundMap T j t₀ σ ζ θ ≠ F' i p) :
    IsParted L' ρ' H' (Fin.cons f (Fin.cons (fun p => g (p.1, μ * p.2)) F') :
      Fin (d + 2) → ℝ × ℝ → M) 1 0 := by
  have hin : ∀ {ζ : ℂ} {c : ℝ}, ‖ζ‖ ≤ c → |ζ.re| ≤ c ∧ |ζ.im| ≤ c := fun {ζ c} hζ =>
    ⟨(Complex.abs_re_le_norm ζ).trans hζ, (Complex.abs_im_le_norm ζ).trans hζ⟩
  -- the half turns of the upper and of the lower part
  have hup : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 4 : ℝ) (1 / 2), ∀ v, v = 0 ∨ v = π →
      ∃ ζ : ℂ, ‖ζ‖ ≤ 7 / 2 ∧ H' v (f p) = roundMap T j t₀ σ ζ (3 * π / 4 * p.2) := by
    rintro ⟨s, u⟩ ⟨hs, hu1, hu2⟩ v hv
    refine h.exists_turn_eq hf hs ⟨le_trans (by norm_num) hu1, hu2.trans (by norm_num)⟩ fun y hy =>
        ?_
    have h1 : 0 ≤ y * v ∧ y * v ≤ π := by
      rcases hv with rfl | rfl
      · simp [Real.pi_pos.le]
      · exact ⟨mul_nonneg hy.1 Real.pi_pos.le, mul_le_of_le_one_left Real.pi_pos.le hy.2⟩
    dsimp at hu1 hu2
    constructor <;> nlinarith [Real.pi_pos]
  have hlo : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (-1 / 4), ∀ v, v = 0 ∨ v = -π →
      ∃ ζ : ℂ, ‖ζ‖ ≤ 7 / 2 ∧ H' v (f p) = roundMap T j t₀ σ ζ (3 * π / 4 * p.2) := by
    rintro ⟨s, u⟩ ⟨hs, hu1, hu2⟩ v hv
    refine h.exists_turn_eq hf hs ⟨le_trans (by norm_num) hu1, hu2.trans (by norm_num)⟩ fun y hy =>
        ?_
    have h1 : -π ≤ y * v ∧ y * v ≤ 0 := by
      rcases hv with rfl | rfl
      · simp [Real.pi_pos.le]
      · constructor <;> nlinarith [hy.1, hy.2, Real.pi_pos]
    dsimp at hu1 hu2
    constructor <;> nlinarith [Real.pi_pos]
  -- a connected part of the pages of angle `0` and `π`
  set S : Set M := (fun y : ℝ => roundMap T j t₀ σ (y * Complex.I) 0) '' Icc (-40) 0 ∪
    (fun y : ℝ => roundMap T j t₀ σ (y * Complex.I) π) '' Icc (-40) (-12) ∪
    (fun φ : ℝ => roundMap T j t₀ σ (12 * Complex.exp (φ * Complex.I)) π) '' univ
  have hS : ∀ x ∈ S, ∃ (ζ : ℂ) (θ : ℝ), (θ = 0 ∨ θ = π) ∧ |ζ.re| ≤ 36 ∧ -40 ≤ ζ.im ∧
      (ζ = -Complex.I ∨ pairFunction ζ ≠ 0 ∧ (pairFunction ζ).im = 0) ∧
        roundMap T j t₀ σ ζ θ = x := by
    have h1 : ∀ y : ℝ, y ≤ 0 → (y : ℂ) * Complex.I = -Complex.I ∨
        pairFunction (y * Complex.I) ≠ 0 ∧ (pairFunction (y * Complex.I)).im = 0 := fun y hy => by
      by_cases hy1 : y = -1
      · exact Or.inl (by simp [hy1])
      refine Or.inr ⟨fun h0 => ?_, by simp [pairFunction]⟩
      have h2 := congrArg Complex.re h0
      simp only [pairFunction, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Complex.zero_re] at h2
      exact hy1 (by nlinarith)
    rintro _ ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨φ, -, rfl⟩)
    · exact ⟨_, _, Or.inl rfl, by simp, by simpa using hy.1, h1 y hy.2, rfl⟩
    · exact ⟨_, _, Or.inr rfl, by simp, by simpa using hy.1, h1 y (hy.2.trans (by norm_num)), rfl⟩
    · have h2 : ‖12 * Complex.exp (φ * Complex.I)‖ = 12 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
        norm_num
      refine ⟨_, _, Or.inr rfl, (hin h2.le).1.trans (by norm_num),
        le_trans (by norm_num) (abs_le.1 (hin h2.le).2).1, Or.inr ⟨fun h0 => ?_, ?_⟩, rfl⟩
      · have h3 := congrArg Complex.re h0
        rw [pairFunction, h2] at h3
        norm_num at h3
      · rw [pairFunction, h2, Real.smoothTransition.zero_of_nonpos (by norm_num)]
        simp
  have hmiss : ∀ (ζ : ℂ) (u : ℝ), ‖ζ‖ ≤ 7 / 2 → u ≠ 0 → |u| ≤ 1 / 2 →
      roundMap T j t₀ σ ζ (3 * π / 4 * u) ∉ S := by
    intro ζ u hζ hu hu2 hx
    obtain ⟨ζ', θ, hθ, hr, hi, -, hx⟩ := hS _ hx
    have h1 := abs_le.1 (hin hζ).2
    obtain ⟨k, hk⟩ := (eq_of_roundMap_eq hσ hσ1 hx.symm ((hin hζ).1.trans (by norm_num))
      (le_trans (by norm_num) h1.1) hr hi).2 ((lt_of_lt_of_le (by norm_num) h1.1).ne')
    obtain ⟨h2, h3⟩ := abs_le.1 hu2
    have h4 : 3 / 4 * u - θ / π = 2 * k := by
      field_simp
      linarith
    rcases hθ with rfl | rfl
    · rw [zero_div, sub_zero] at h4
      have h5 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [Int.abs_lt_one_iff (a := k) |>.1 (by exact_mod_cast h5)] at h4
      exact hu (by simpa using h4)
    · rw [div_self Real.pi_ne_zero] at h4
      have h5 : (-1 : ℝ) < k := by linarith
      have h6 : (k : ℝ) < 0 := by linarith
      have h7 : -1 < k := by exact_mod_cast h5
      have h8 : k < 0 := by exact_mod_cast h6
      omega
  refine ⟨by simp, fun i hi p hp q hq hiq heq => ?_, S, fun x hx => ?_, ?_, fun p hp => ⟨?_, ?_⟩,
    fun p hp => ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨ζ, hζ, h1⟩ := hup p hp π (Or.inr rfl)
    have h2 := abs_le.1 (hin hζ).2
    rw [Fin.cons_zero, h1] at heq
    cases i using Fin.cases with
    | zero =>
      obtain ⟨ζ', hζ', h3⟩ := hlo q ⟨hq.1, hq.2.1, hiq rfl⟩ (-π) (Or.inr rfl)
      rw [Fin.cons_zero, h3] at heq
      obtain ⟨k, hk⟩ := (eq_of_roundMap_eq hσ hσ1 heq ((hin hζ).1.trans (by norm_num))
        (le_trans (by norm_num) h2.1) ((hin hζ').1.trans (by norm_num))
        (le_trans (by norm_num) (abs_le.1 (hin hζ').2).1)).2
            ((lt_of_lt_of_le (by norm_num) h2.1).ne')
      have h4 : 3 / 4 * (p.2 - q.2) = 2 * k := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have h5 : (0 : ℝ) < k := by linarith [hp.2.1, hiq rfl]
      have h6 : (k : ℝ) < 1 := by linarith [hp.2.2, hq.2.1]
      have h7 : 0 < k := by exact_mod_cast h5
      have h8 : k < 1 := by exact_mod_cast h6
      omega
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hi rfl
      | succ i =>
        have hq' : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
          ⟨hq.1, le_trans (by norm_num) hq.2.1, hq.2.2.trans (by norm_num)⟩
        rw [Fin.cons_succ, Fin.cons_succ, h.turn_eq _ _ fun ζ' θ' hζ' => hF i q hq' ζ' θ'
          ((hin hζ').1.trans (by norm_num)) (le_trans (by norm_num) (abs_le.1 (hin hζ').2).1)
          ((abs_le.1 (hin hζ').2).2.trans (by norm_num))] at heq
        refine hF i q hq' ζ (3 * π / 4 * p.2 + π) ((hin hζ).1.trans (by norm_num))
            (le_trans (by norm_num) h2.1)
          (h2.2.trans (by norm_num)) ?_
        rw [← hT.turn_roundMap hσ hσ1 (le_trans (by norm_num) h2.1) (h2.2.trans (by norm_num)), heq,
            ← hT.map_add,
          add_neg_cancel, hT.turn_zero]
  · obtain ⟨ζ, θ, hθ, hr, hi, hζ, rfl⟩ := hS x hx
    exact h.roundMap_mem_pages hT hσ hσ1 hθ hr hi hζ
  · have hc : ∀ θ : ℝ, Continuous fun ζ : ℂ => roundMap T j t₀ σ ζ θ := fun θ =>
      (continuous_roundMap T j t₀ σ).comp (Continuous.prodMk_left θ)
    refine IsPreconnected.union (roundMap T j t₀ σ ((-12 : ℝ) * Complex.I) π)
      (Or.inr ⟨-12, by norm_num, rfl⟩) ⟨-(π / 2), mem_univ _, ?_⟩
      (IsPreconnected.union (roundMap T j t₀ σ ((-40 : ℝ) * Complex.I) π) ⟨-40, by norm_num, ?_⟩
        ⟨-40, by norm_num, rfl⟩ (isPreconnected_Icc.image _ ?_) (isPreconnected_Icc.image _ ?_))
      (isPreconnected_univ.image _ ?_)
    · refine congrArg (fun ζ => roundMap T j t₀ σ ζ π) ?_
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    · simp [roundMap]
    · exact ((hc 0).comp (by fun_prop)).continuousOn
    · exact ((hc π).comp (by fun_prop)).continuousOn
    · exact ((hc π).comp (by fun_prop)).continuousOn
  · obtain ⟨ζ, hζ, h1⟩ := hup p hp 0 (Or.inl rfl)
    rw [h.isTurnedBook.turn_zero] at h1
    rw [Fin.cons_zero, h1]
    exact hmiss ζ _ hζ ((lt_of_lt_of_le (by norm_num) hp.2.1).ne')
        (abs_le.2 ⟨le_trans (by norm_num) hp.2.1, hp.2.2⟩)
  · obtain ⟨ζ, hζ, h1⟩ := hup p hp π (Or.inr rfl)
    rw [Fin.cons_zero, h1]
    exact hmiss ζ _ hζ ((lt_of_lt_of_le (by norm_num) hp.2.1).ne')
        (abs_le.2 ⟨le_trans (by norm_num) hp.2.1, hp.2.2⟩)
  · obtain ⟨ζ, hζ, h1⟩ := hlo p hp 0 (Or.inl rfl)
    rw [h.isTurnedBook.turn_zero] at h1
    rw [Fin.cons_zero, h1]
    exact hmiss ζ _ hζ ((hp.2.2.trans_lt (by norm_num)).ne)
        (abs_le.2 ⟨le_trans (by norm_num) hp.2.1,
      hp.2.2.trans (by norm_num)⟩)
  · obtain ⟨ζ, hζ, h1⟩ := hlo p hp (-π) (Or.inr rfl)
    rw [Fin.cons_zero, h1]
    exact hmiss ζ _ hζ ((hp.2.2.trans_lt (by norm_num)).ne)
        (abs_le.2 ⟨le_trans (by norm_num) hp.2.1,
      hp.2.2.trans (by norm_num)⟩)
  · obtain ⟨s, hs, hs1⟩ : (1 : ℝ) ∈ r '' Ioo 0 1 := hf.image_eq ▸ mem_Ioi.2 one_pos
    refine ⟨(s, 0), ⟨hs, by norm_num⟩, Or.inl (Or.inl ⟨0, by norm_num, ?_⟩)⟩
    rw [Fin.cons_zero, hf.apply_eq s hs 0 (by norm_num), hs1]
    simp [pairPoint]
  · refine ⟨roundMap T j t₀ σ (12 * Complex.I) π, Or.inr ⟨π / 2, mem_univ _, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · refine congrArg (fun ζ => roundMap T j t₀ σ ζ π) ?_
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      simp
    · have h1 : pairFunction (12 * Complex.I) = 143 := Complex.ext (by norm_num [pairFunction])
        (by simp [pairFunction])
      rw [mem_ofPred_eq, h.angle_ring _ _ (by norm_num) (by norm_num [h1]), h1]
      simp
    · refine h.roundMap_notMem hσ hσ1 (by simp) (by norm_num) (fun h0 => ?_) (fun h0 => ?_) π <;>
        · have := congrArg Complex.im h0
          norm_num at this
    · rw [mem_iUnion]
      rintro ⟨i, p, hp, hi⟩
      cases i using Fin.cases with
      | zero =>
        obtain ⟨ζ, hζ, h1⟩ := h.exists_turn_eq hf hp.1 hp.2 (v := 0) fun y _ => by
          have h2 := hp.2
          constructor <;> nlinarith [Real.pi_pos, h2.1, h2.2]
        rw [h.isTurnedBook.turn_zero, ← Fin.cons_zero (α := fun _ => ℝ × ℝ → M) f, hi] at h1
        have h2 := (eq_of_roundMap_eq hσ hσ1 h1 (by simp) (by norm_num)
          ((hin hζ).1.trans (by norm_num)) (le_trans (by norm_num) (abs_le.1 (hin hζ).2).1)).1
        rw [← h2] at hζ
        norm_num at hζ
      | succ i =>
        cases i using Fin.cases with
        | zero =>
          have hq : (p.1, μ * p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
            ⟨hp.1, by nlinarith [hp.2.1], (mul_le_of_le_one_right hμ.le hp.2.2).trans hμ1⟩
          rw [Fin.cons_succ, Fin.cons_zero] at hi
          have h1 := hg.mem_of_eq _ hq (12 * Complex.I) (by norm_num) (by norm_num) hi
          rw [hg.apply_eq _ h1.1 h1.2, polarStrip] at hi
          have h2 : ‖-10 * Complex.I * ((0 + 3 * p.1 : ℝ) *
              Complex.exp ((ε * (μ * p.2) : ℝ) * Complex.I))‖ ≤ 20 := by
            rw [norm_mul, norm_mul_exp (by linarith [hp.1.1])]
            norm_num
            linarith [h1.2]
          have h3 := congrArg Complex.im (eq_of_roundMap_eq hσ hσ1 hi
            ((hin h2).1.trans (by norm_num)) (le_trans (by norm_num) (abs_le.1 (hin h2).2).1)
                (by simp)
            (by norm_num)).1
          have h4 : 0 < Real.cos (ε * (μ * p.2)) := Real.cos_pos_of_mem_Ioo ⟨by
            nlinarith [hg.pos, hg.le_one, hq.2.1, Real.pi_gt_three], by
            nlinarith [hg.pos, hg.le_one, hq.2.2, Real.pi_gt_three]⟩
          dsimp only at h3
          generalize ε * (μ * p.2) = x at h3 h4
          have h5 : -(10 * (3 * p.1 * Real.cos x)) = 12 := by
            simpa [Complex.exp_ofReal_mul_I_re] using h3
          nlinarith [h1.1]
        | succ i => exact hF i p hp _ _ (by simp) (by norm_num) (by norm_num) hi.symm

end FurtherProofs.ContactClass.IsPairBook
