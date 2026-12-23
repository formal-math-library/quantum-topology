/-
The local slice of Coulomb gauge fixing for smooth periodic connection forms.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Regularity
import Canon.Lemmas.Gauge.Uhlenbeck.SliceEstimates
import Canon.Lemmas.Gauge.Uhlenbeck.WienerForms

/-!
# The local slice for smooth periodic forms

A smooth periodic form near a Coulomb form with small `L⁴` norm is carried to a Coulomb form
nearby by a smooth periodic gauge transformation, with a radius depending only on the norm
`L²_4` of the Coulomb form.

## Main results

* `Gauge.Uhlenbeck.exists_local_slice`: the local slice.
-/

open scoped ENNReal

noncomputable section

namespace Gauge.Uhlenbeck

open Wiener

/-- **The local slice.**  Near a smooth periodic Coulomb form with small `L⁴` norm every smooth
periodic form has a Coulomb gauge, close to that form in the uniform norm, with a radius depending
only on a bound of the norm `L²_4`. -/
theorem exists_local_slice (𝔹 : Type*) [CStarAlgebra 𝔹] [FiniteDimensional ℂ 𝔹] :
    ∃ η : ℝ, 0 < η ∧ ∀ (G : Submonoid 𝔹) (𝔤 : Submodule ℝ 𝔹), GaugeGroup G 𝔤 → ∀ M : ℝ, ∀ τ > 0,
      ∃ δ > 0, ∀ a b : Fin 4 → (Fin 4 → ℝ) → 𝔹, (∀ i, SmoothPeriodic (a i)) →
        (∀ i, SmoothPeriodic (b i)) → (∀ i x, a i x ∈ 𝔤) → (∀ i x, b i x ∈ 𝔤) →
        (∀ x, div a x = 0) → ∑ i, quartic (a i) ≤ η → ∑ i, sobolev 4 (a i) ≤ M →
        ∑ i, sobolev 4 (fun x => b i x - a i x) ≤ δ →
        ∃ u, SmoothPeriodic u ∧ (∀ x, u x ∈ G) ∧ (∀ x, div (gaugeAct u b) x = 0) ∧
          ∀ i x, ‖gaugeAct u b i x - a i x‖ ≤ τ := by
  obtain ⟨η, hη, hcontr⟩ := exists_four_mul_sqMass_linearPart_le 𝔹
  obtain ⟨C, hC, hmass⟩ := exists_sq_mass_fcoeff_le 𝔹
  refine ⟨η, hη, fun G 𝔤 hG M τ hτ => ?_⟩
  obtain ⟨δ, hδ, hslice⟩ := exists_transform_invDiv_eq_zero hG (Real.sqrt (C * M)) hτ
  refine ⟨δ ^ 2 / C, by positivity, fun a b ha hb hag hbg hdiv hq hM hd => ?_⟩
  set aW : Fin 4 → Wiener 𝔹 1 := fun i => ofSmooth 1 (a i) (ha i) with haW
  set bW : Fin 4 → Wiener 𝔹 0 := fun i => ofSmooth 0 (b i) (hb i) with hbW
  have hsq : ∀ (i : Fin 4) (K : ℝ) (f : Fin 4 → (Fin 4 → ℝ) → 𝔹), (∀ j, SmoothPeriodic (f j)) →
      ∑ j, sobolev 4 (f j) ≤ K → mass 1 (fcoeff (f i)) ≤ ENNReal.ofReal (Real.sqrt (C * K)) := by
    intro i K f hf hK
    have h1 : sobolev 4 (f i) ≤ K :=
      (Finset.single_le_sum (f := fun j => sobolev 4 (f j)) (fun j _ => sobolev_nonneg _ _)
        (Finset.mem_univ i)).trans hK
    have h2 : mass 1 (fcoeff (f i)) ^ 2 ≤ ENNReal.ofReal (Real.sqrt (C * K)) ^ 2 := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg hC.le ((sobolev_nonneg 4 (f i)).trans h1))]
      exact (hmass _ (hf i)).trans (ENNReal.ofReal_le_ofReal (by gcongr))
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2
  have hsubsm : ∀ i, SmoothPeriodic fun x => b i x - a i x := fun i =>
    ⟨(hb i).1.sub (ha i).1, fun x m => by simp [(hb i).2 x m, (ha i).2 x m]⟩
  have haM : ∀ i, ‖aW i‖ ≤ Real.sqrt (C * M) := fun i => by
    refine norm_le_of_mass_le (Real.sqrt_nonneg _) ?_
    rw [haW, coef_ofSmooth]
    exact hsq i M a ha hM
  have hbd : ∀ i, ‖bW i - incl (aW i)‖ ≤ δ := fun i => by
    refine norm_le_of_mass_le hδ.le ?_
    rw [coef_sub, coef_incl, hbW, haW, coef_ofSmooth, coef_ofSmooth]
    have hfc : fcoeff (b i) - fcoeff (a i) = fcoeff fun x => b i x - a i x :=
      funext fun n => (fcoeff_sub (hb i).continuous (ha i).continuous n).symm
    rw [hfc]
    have h01 : mass ((0 : ℕ) : ℤ) (fcoeff fun x => b i x - a i x) ≤
        mass 1 (fcoeff fun x => b i x - a i x) := by
      refine ENNReal.tsum_le_tsum fun n => mul_le_mul' ?_ le_rfl
      exact_mod_cast zpow_le_zpow_right₀ (one_le_wt n) (by norm_num : ((0 : ℕ) : ℤ) ≤ 1)
    refine h01.trans ((hsq i _ (fun j x => b j x - a j x) hsubsm hd).trans ?_)
    rw [mul_div_cancel₀ _ hC.ne', Real.sqrt_sq hδ.le]
  obtain ⟨ξ, hξ, hzero, hτi⟩ := hslice aW bW haM
    (fun i x => by rw [haW, eval_ofSmooth]; exact hag i x)
    (invDiv_ofSmooth_eq_zero ha hdiv) (hcontr a ha aW (fun i => coef_ofSmooth 1 (ha i)) hq)
    (fun i x => by rw [hbW, eval_ofSmooth]; exact hbg i x) hbd
  set u : Wiener 𝔹 1 := NormedSpace.exp ξ with hu
  set v : Wiener 𝔹 1 := NormedSpace.exp (-ξ) with hv
  set c := transform bW ξ with hc
  have hexpincl : ∀ η : Wiener 𝔹 1, incl (NormedSpace.exp η) = NormedSpace.exp (incl η) := fun η =>
    eval_ext fun x => by rw [eval_incl, eval_exp, eval_exp, eval_incl]
  have huv : u * v = 1 ∧ v * u = 1 := by
    have hcomm : Commute ξ (-ξ) := (Commute.refl ξ).neg_right
    have hball : ∀ η : Wiener 𝔹 1, η ∈ Metric.eball (0 : Wiener 𝔹 1)
        (NormedSpace.expSeries ℂ (Wiener 𝔹 1)).radius := fun η => by
      simp [NormedSpace.expSeries_radius_eq_top]
    constructor
    · rw [hu, hv, ← NormedSpace.exp_add_of_commute_of_mem_ball hcomm (hball _) (hball _),
        add_neg_cancel, NormedSpace.exp_zero]
    · rw [hu, hv, ← NormedSpace.exp_add_of_commute_of_mem_ball hcomm.symm (hball _) (hball _),
        neg_add_cancel, NormedSpace.exp_zero]
  have hv' : ∀ f, NormedSpace.exp (-incl ξ) * f = incl v * f := fun f => by
    rw [hv, hexpincl, map_neg]
  have huv0 : incl u * incl v = 1 := by rw [← incl_mul, huv.1, incl_one]
  have hvu0 : incl v * incl u = 1 := by rw [← incl_mul, huv.2, incl_one]
  have hci : ∀ i, c i = incl v * (bW i * incl u + deriv i u) := fun i => by
    rw [hc, transform, conjExp_apply, Wiener.logDeriv, hv', hv', ← hexpincl, ← mul_add]
  have hdu : ∀ i, deriv i u = incl u * c i - bW i * incl u := fun i => by
    rw [hci, ← mul_assoc, huv0, one_mul]
    abel
  have hdv : ∀ i, deriv i v = incl v * bW i - c i * incl v := fun i => by
    have h0 := deriv_mul i v u
    rw [huv.2, Wiener.deriv_one] at h0
    have h1 : deriv i v * incl u = -(incl v * deriv i u) := eq_neg_of_add_eq_zero_left h0.symm
    calc deriv i v = deriv i v * incl u * incl v := by rw [mul_assoc, huv0, mul_one]
      _ = -(incl v * (incl u * c i - bW i * incl u)) * incl v := by rw [h1, hdu]
      _ = -(incl v * incl u * c i * incl v) + incl v * bW i * (incl u * incl v) := by noncomm_ring
      _ = incl v * bW i - c i * incl v := by rw [huv0, hvu0]; noncomm_ring
  have hb_all : ∀ i (s : ℕ), mass s (coef (bW i)) ≠ ⊤ := fun i s => by
    rw [hbW, coef_ofSmooth]
    exact mass_fcoeff_ne_top (hb i) s
  have hcsum : ∀ n, ∑ i, derivSymbol i n • coef (c i) n = 0 :=
    sum_mul_coef_eq_zero_of_invDiv_eq_zero hzero
  have hreg := mass_ne_top_of_coulomb hb_all hdu hdv huv.2 hcsum
  have hξg := (mem_fibre.1 hξ).1
  refine ⟨fun x => eval x u, ⟨(smoothPeriodic_series fun s => (hreg s).1).1,
    periodic_series (coef u)⟩, fun x => ?_, ?_⟩
  · show eval x u ∈ G
    rw [hu, eval_exp]
    exact hG.exp_mem (hξg x)
  have hact : ∀ i x, gaugeAct (fun y => eval y u) b i x = eval x (c i) := fun i x => by
    have hb' : eval x (bW i) = b i x := by rw [hbW, eval_ofSmooth]
    rw [gaugeAct, pd_eval (fun s => (hreg s).1), hc, eval_transform, hb', hu, eval_exp,
      NormedSpace.star_exp, hG.star_eq_neg _ (hξg x)]
  refine ⟨fun x => ?_, fun i x => ?_⟩
  · have hfun : ∀ i, gaugeAct (fun y => eval y u) b i = series (coef (c i)) := fun i =>
      funext (hact i)
    simp only [div, hfun]
    exact sum_pd_series_eq_zero (fun i s => (hreg s).2.2 i) hcsum x
  · rw [hact]
    have h1 : eval x (c i - incl (aW i)) = eval x (c i) - a i x := by
      rw [map_sub, eval_incl, haW, eval_ofSmooth]
    rw [← h1]
    exact (norm_evalFun_le x _).trans (hτi i)

end Gauge.Uhlenbeck
