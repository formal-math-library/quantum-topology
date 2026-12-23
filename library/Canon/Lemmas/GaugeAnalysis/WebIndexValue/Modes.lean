/-
Decaying solutions of the second order equation of one mode on the line.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.ModeSolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv

/-!
# One mode of the Laplacian of a cylinder

For `1 ≤ |a|` and a smooth `g` whose derivatives decay like `exp (-δ |t|)`, `δ ≤ 1/2`, the
equation `c' + a c = g` has a solution whose derivatives decay in the same way, with four times the
constants, and no bounded homogeneous solution but zero.  Composing two of them solves
`c'' = l² c + g` for `1 ≤ l`.

## Main results

* `GaugeAnalysis.WebIndexValue.exists_secondOrder`: the decaying solution with its bounds.
* `GaugeAnalysis.WebIndexValue.eq_zero_of_secondOrder`: a bounded solution without right-hand side is
  zero.
-/

open scoped ContDiff
open FloerAnalysis.Orientation

noncomputable section

namespace GaugeAnalysis.WebIndexValue

variable {a δ : ℝ}

/-- A bounded solution of `c' + a c = 0` is zero. -/
theorem eq_zero_of_firstOrder (ha : 1 ≤ |a|) {c : ℝ → ℂ} {C : ℝ}
    (hc : ∀ t, HasDerivAt c (-((a : ℂ) * c t)) t) (hC : ∀ t, ‖c t‖ ≤ C) : c = 0 := by
  have hm : (∀ _t : ℝ, 1 ≤ a) ∨ ∀ _t : ℝ, a ≤ -1 := by
    rcases le_or_gt 0 a with h | h
    · exact Or.inl fun _ => by rwa [abs_of_nonneg h] at ha
    · exact Or.inr fun _ => by rw [abs_of_neg h] at ha; linarith
  have key : ∀ (L : ℂ →L[ℝ] ℝ), (∀ z, |L z| ≤ ‖z‖) → (∀ z, L ((a : ℂ) * z) = a * L z) →
      ∀ t, L (c t) = 0 := fun L hL hLa t => by
    refine congrFun (eq_zero_of_modeEquation (κ := fun _ => a) continuous_const hm one_pos
      (c := fun s => L (c s)) (C := C) (fun s => ?_) fun s => (hL _).trans (hC s)) t
    exact (L.hasFDerivAt.comp_hasDerivAt s (hc s)).congr_deriv (by rw [map_neg, hLa])
  funext t
  exact Complex.ext
    (by simpa using key Complex.reCLM Complex.abs_re_le_norm (fun z => by simp) t)
    (by simpa using key Complex.imCLM Complex.abs_im_le_norm (fun z => by simp) t)

/-- The solution of `c' + a c = h` that decays like `h`. -/
theorem exists_firstOrder_step (ha : 1 ≤ |a|) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) {h : ℝ → ℂ}
    (hh : Continuous h) (hb : ∃ K, ∀ t, ‖h t‖ ≤ K * Real.exp (-δ * |t|)) :
    ∃ c : ℝ → ℂ, (∀ t, HasDerivAt c (h t - (a : ℂ) * c t) t) ∧
      ∀ K, (∀ t, ‖h t‖ ≤ K * Real.exp (-δ * |t|)) →
        ∀ t, ‖c t‖ ≤ 4 * K * Real.exp (-δ * |t|) := by
  have hm : (∀ _t : ℝ, 1 ≤ a) ∨ ∀ _t : ℝ, a ≤ -1 := by
    rcases le_or_gt 0 a with h | h
    · exact Or.inl fun _ => by rwa [abs_of_nonneg h] at ha
    · exact Or.inr fun _ => by rw [abs_of_neg h] at ha; linarith
  have solve : ∀ K, (∀ t, ‖h t‖ ≤ K * Real.exp (-δ * |t|)) →
      ∃ c : ℝ → ℂ, (∀ t, HasDerivAt c (h t - (a : ℂ) * c t) t) ∧
        ∀ t, ‖c t‖ ≤ 4 * K * Real.exp (-δ * |t|) := by
    intro K hK
    obtain ⟨p, hp, hpb⟩ := exists_modeSolution (κ := fun _ => a) (g := fun t => (h t).re) (K := K)
      continuous_const hm hδ (by linarith) (Complex.continuous_re.comp hh)
      fun t => (Complex.abs_re_le_norm _).trans (hK t)
    obtain ⟨q, hq, hqb⟩ := exists_modeSolution (κ := fun _ => a) (g := fun t => (h t).im) (K := K)
      continuous_const hm hδ (by linarith) (Complex.continuous_im.comp hh)
      fun t => (Complex.abs_im_le_norm _).trans (hK t)
    refine ⟨fun t => p t + q t * Complex.I, fun t => ?_, fun t => ?_⟩
    · refine ((hp t).ofReal_comp.add ((hq t).ofReal_comp.mul_const Complex.I)).congr_deriv ?_
      conv_rhs => rw [← Complex.re_add_im (h t)]
      push_cast
      ring
    · have hK0 : 0 ≤ K * Real.exp (-δ * |t|) := (norm_nonneg _).trans (hK t)
      have hd : K / (1 - δ) * Real.exp (-δ * |t|) ≤ 2 * K * Real.exp (-δ * |t|) := by
        have h1 : (0 : ℝ) < 1 - δ := by linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ h1]
        nlinarith
      calc ‖(p t : ℂ) + q t * Complex.I‖ ≤ |p t| + |q t| := by
            simpa using norm_add_le (p t : ℂ) (q t * Complex.I)
        _ ≤ _ := by linarith [(hpb t).trans hd, (hqb t).trans hd]
  obtain ⟨K₀, hK₀⟩ := hb
  obtain ⟨c, hc, hcb⟩ := solve K₀ hK₀
  refine ⟨c, hc, fun K hK t => ?_⟩
  obtain ⟨d, hd, hdb⟩ := solve K hK
  have bd : ∀ {b : ℝ → ℂ} {B : ℝ}, (∀ s, ‖b s‖ ≤ B * Real.exp (-δ * |s|)) → ∀ s, ‖b s‖ ≤ B :=
    fun {b B} hb' s => by
      have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hb' 0)
      refine (hb' s).trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.2 ?_))
      nlinarith [abs_nonneg s]
  have e := eq_zero_of_firstOrder ha (c := fun s => c s - d s) (C := 4 * K₀ + 4 * K)
    (fun s => ((hc s).sub (hd s)).congr_deriv (by ring))
    fun s => (norm_sub_le _ _).trans (add_le_add (bd hcb s) (bd hdb s))
  rw [sub_eq_zero.1 (congrFun e t)]
  exact hdb t

/-- The solution of `c' + a c = g` whose derivatives decay like those of `g`. -/
theorem exists_firstOrder (ha : 1 ≤ |a|) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g)
    (hb : ∀ k, ∃ K, ∀ t, ‖iteratedDeriv k g t‖ ≤ K * Real.exp (-δ * |t|)) :
    ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧ (∀ t, deriv c t = g t - (a : ℂ) * c t) ∧
      ∀ k K, (∀ t, ‖iteratedDeriv k g t‖ ≤ K * Real.exp (-δ * |t|)) →
        ∀ t, ‖iteratedDeriv k c t‖ ≤ 4 * K * Real.exp (-δ * |t|) := by
  have hgc : ∀ k, Continuous (iteratedDeriv k g) := fun k =>
    hg.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have hgd : ∀ k t, HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t) t := fun k t => by
    rw [iteratedDeriv_succ]
    exact (hg.differentiable_iteratedDeriv k (by exact_mod_cast ENat.natCast_lt_top k) t).hasDerivAt
  choose c hc hcb using fun k => exists_firstOrder_step ha hδ hδ' (hgc k) (hb k)
  have step : ∀ k t, HasDerivAt (c k) (c (k + 1) t) t := by
    intro k
    obtain ⟨K, hK⟩ := hb k
    obtain ⟨K', hK'⟩ := hb (k + 1)
    have hexp : ∀ s, Real.exp (-δ * |s|) ≤ 1 := fun s =>
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
    have bd : ∀ j B, (∀ s, ‖iteratedDeriv j g s‖ ≤ B * Real.exp (-δ * |s|)) →
        ∀ s, ‖c j s‖ ≤ 4 * B ∧ ‖iteratedDeriv j g s‖ ≤ B := fun j B hB s => by
      have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0)
      exact ⟨(hcb j B hB s).trans (mul_le_of_le_one_right (by linarith) (hexp s)),
        (hB s).trans (mul_le_of_le_one_right hB0 (hexp s))⟩
    have e := eq_zero_of_firstOrder ha
      (c := fun s => iteratedDeriv k g s - (a : ℂ) * c k s - c (k + 1) s)
      (C := K + |a| * (4 * K) + 4 * K')
      (fun s => (((hgd k s).sub ((hc k s).const_mul (a : ℂ))).sub (hc (k + 1) s)).congr_deriv
        (by ring))
      fun s => by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (bd k K hK s).2 ?_)) (bd (k + 1) K' hK' s).1)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (bd k K hK s).1 (abs_nonneg a)
    intro t
    rw [← sub_eq_zero.1 (congrFun e t)]
    exact hc k t
  have hit : ∀ k, iteratedDeriv k (c 0) = c k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ, ih]; exact funext fun t => (step k t).deriv
  refine ⟨c 0, contDiff_of_differentiable_iteratedDeriv fun m _ => ?_, fun t => ?_,
    fun k K hK => ?_⟩
  · rw [hit]
    exact fun t => (step m t).differentiableAt
  · rw [(hc 0 t).deriv]
    simp
  · rw [hit]
    exact hcb k K hK

/-- The solution of `c'' = l² c + g` whose derivatives decay like those of `g`. -/
theorem exists_secondOrder {l : ℝ} (hl : 1 ≤ l) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g)
    (hb : ∀ k, ∃ K, ∀ t, ‖iteratedDeriv k g t‖ ≤ K * Real.exp (-δ * |t|)) :
    ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧ (∀ t, deriv (deriv c) t = (l : ℂ) ^ 2 * c t + g t) ∧
      ∀ k K, (∀ t, ‖iteratedDeriv k g t‖ ≤ K * Real.exp (-δ * |t|)) →
        ∀ t, ‖iteratedDeriv k c t‖ ≤ 16 * K * Real.exp (-δ * |t|) := by
  have hl' : 1 ≤ |l| := le_trans hl (le_abs_self l)
  obtain ⟨v, hv, hve, hvb⟩ := exists_firstOrder (a := -l) (by rwa [abs_neg]) hδ hδ' hg hb
  obtain ⟨c, hc, hce, hcb⟩ := exists_firstOrder (a := l) hl' hδ hδ' hv fun k =>
    let ⟨K, hK⟩ := hb k
    ⟨4 * K, hvb k K hK⟩
  refine ⟨c, hc, fun t => ?_, fun k K hK t => ?_⟩
  · have hdc := (hc.differentiable (by simp)) t
    rw [show deriv c = fun s => v s - (l : ℂ) * c s from funext hce,
      deriv_fun_sub ((hv.differentiable (by simp)) t) (hdc.const_mul _),
      deriv_const_mul _ hdc, hve, hce]
    push_cast
    ring
  · exact (hcb k (4 * K) (hvb k K hK) t).trans_eq (by ring)

/-- A bounded solution of `c'' = l² c` with bounded derivative is zero. -/
theorem eq_zero_of_secondOrder {l : ℝ} (hl : 1 ≤ l) {c c' : ℝ → ℂ} {C : ℝ}
    (h : ∀ t, HasDerivAt c (c' t) t) (h' : ∀ t, HasDerivAt c' ((l : ℂ) ^ 2 * c t) t)
    (hC : ∀ t, ‖c t‖ ≤ C ∧ ‖c' t‖ ≤ C) : c = 0 := by
  have hl' : 1 ≤ |l| := le_trans hl (le_abs_self l)
  have e := eq_zero_of_firstOrder (a := -l) (by rwa [abs_neg])
    (c := fun t => c' t + (l : ℂ) * c t) (C := C + |l| * C)
    (fun t => ((h' t).add ((h t).const_mul (l : ℂ))).congr_deriv (by push_cast; ring))
    fun t => (norm_add_le _ _).trans (add_le_add (hC t).2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC t).1 (abs_nonneg l)))
  refine eq_zero_of_firstOrder hl' (fun t => (h t).congr_deriv ?_) fun t => (hC t).1
  exact eq_neg_of_add_eq_zero_left (congrFun e t)

end GaugeAnalysis.WebIndexValue

end
