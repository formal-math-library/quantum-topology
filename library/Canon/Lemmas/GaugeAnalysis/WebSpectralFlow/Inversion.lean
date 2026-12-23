/-
The image and the kernel of the operator along the path.
-/
import Canon.Lemmas.GaugeAnalysis.WebSpectralFlow.ZeroMode

/-!
# Inversion of the operator along the path

On decaying periodic quadruples of triples the operator along the path is bijective away from the
zero mode.  So a right-hand side is an image exactly when the falling part of the weighted
integral of its mean vanishes, and the kernel is that of the zero mode.

## Main definitions

* `GaugeAnalysis.WebSpectralFlow.meanVec`: the mean of a quadruple of triples.

## Main results

* `GaugeAnalysis.WebSpectralFlow.exists_flowOp_eq`: the image.
* `GaugeAnalysis.WebSpectralFlow.isZeroModeSolution_meanVec`: the mean of a solution solves the zero
  mode.
* `GaugeAnalysis.WebSpectralFlow.eq_meanVec_of_flowOp_eq_zero`: the kernel.
-/

open MeasureTheory EllipticTorus
open scoped ContDiff
open GaugeAnalysis.WebIndexValue
open GaugeAnalysis.WebObstructed (IsPath cubeMean isPath_cubeMean)

noncomputable section

namespace GaugeAnalysis.WebSpectralFlow

variable {δ : ℝ}

/-- The mean over a period of a quadruple of triples. -/
def meanVec (F : Fin 4 → Fin 3 → SpaceTime → ℝ) (t : ℝ) : Fin 4 → Fin 3 → ℝ :=
  fun k l => cubeMean (F k l) t

/-- The mean of a decaying quadruple decays. -/
theorem isPathQuad_meanVec (hδ : 0 ≤ δ) {F : Fin 4 → Fin 3 → SpaceTime → ℝ}
    (hF : ∀ k l, IsDecaying δ (F k l)) : IsPathQuad δ (meanVec F) :=
  fun k l => isPath_cubeMean hδ (hF k l)

/-- The quadruple with complex values. -/
def toComplex (F : Fin 4 → Fin 3 → SpaceTime → ℝ) : Fin 4 → Fin 3 → SpaceTime → ℂ :=
  fun k l p => Complex.ofRealCLM (F k l p)

/-- The zero coefficient is the mean. -/
theorem coeffVec_toComplex_zero (F : Fin 4 → Fin 3 → SpaceTime → ℝ) (t : ℝ) :
    coeffVec (toComplex F) 0 t = fun k l => ((meanVec F t k l : ℝ) : ℂ) :=
  funext fun k => funext fun l => sliceCoeff_ofReal_zero (F k l) t

/-- With complex values decay and periodicity persist. -/
theorem toComplex_spec {F : Fin 4 → Fin 3 → SpaceTime → ℝ}
    (hF : ∀ k l, IsDecaying δ (F k l) ∧ IsSlicePeriodic (F k l)) (k : Fin 4) (l : Fin 3) :
    IsDecaying δ (toComplex F k l) ∧ IsSlicePeriodic (toComplex F k l) :=
  ⟨(hF k l).1.clm_comp _, (hF k l).2.comp _⟩

/-- The operator on complex values. -/
theorem flowOp_toComplex {F : Fin 4 → Fin 3 → SpaceTime → ℝ} (hF : ∀ k l, ContDiff ℝ ∞ (F k l)) :
    flowOp (toComplex F) = toComplex (flowOp F) :=
  funext fun k => funext fun l => funext fun p => flowOp_clm_comp Complex.ofRealCLM hF k l p

/-- The symbol of the zero mode vanishes. -/
theorem symbolCLM_zero (v : Mode) : symbolCLM (gradient 0) v = 0 := by
  have e : gradient 0 = 0 := funext fun μ => by simp [gradient]
  rw [symbolCLM_apply, e, symbolMap_eq]
  funext k
  fin_cases k <;> simp

/-- The coefficient of a solution satisfies the equation of its mode. -/
theorem hasDerivAt_coeffVec_of_eq (hδ : 0 ≤ δ) {F : Fin 4 → Fin 3 → SpaceTime → ℂ}
    (hF : ∀ k l, IsDecaying δ (F k l) ∧ IsSlicePeriodic (F k l)) (n : Fin 3 → ℤ) (t : ℝ) :
    HasDerivAt (coeffVec F n) (coeffVec (flowOp F) n t - symbolCLM (gradient n) (coeffVec F n t) -
      smallTerm (coeffVec F n) t) t := by
  have h := hasDerivAt_coeffVec hδ (fun k l => (hF k l).1) n t
  refine h.congr_deriv ?_
  rw [coeffVec_flowOp hδ hF, h.deriv]
  abel

/-- **The mean of a solution solves the equation of the zero mode.** -/
theorem isZeroModeSolution_meanVec (hδ : 0 ≤ δ) {F : Fin 4 → Fin 3 → SpaceTime → ℝ}
    (hF : ∀ k l, IsDecaying δ (F k l) ∧ IsSlicePeriodic (F k l)) :
    IsZeroModeSolution (meanVec F) (meanVec (flowOp F)) := fun t => by
  have h := hasDerivAt_coeffVec_of_eq hδ (toComplex_spec hF) 0 t
  rw [flowOp_toComplex fun k l => (hF k l).1.1, symbolCLM_zero, sub_zero,
    coeffVec_toComplex_zero] at h
  refine hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun l => ?_
  have hk := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 h k) l)
  have e : (Complex.reCLM ∘ fun s => coeffVec (toComplex F) 0 s k l) =
      fun s => meanVec F s k l := funext fun s => by simp [coeffVec_toComplex_zero]
  rw [e] at hk
  refine hk.congr_deriv ?_
  simp [smallTerm, coeffVec_toComplex_zero, bracketMap_ofReal, -Complex.ofReal_tanh]

/-- Functions with the same coefficients are equal. -/
theorem eq_of_coeffVec_eq {F G : Fin 4 → Fin 3 → SpaceTime → ℂ}
    (hF : ∀ k l, ContDiff ℝ ∞ (F k l) ∧ IsSlicePeriodic (F k l))
    (hG : ∀ k l, ContDiff ℝ ∞ (G k l) ∧ IsSlicePeriodic (G k l))
    (h : ∀ n t, coeffVec F n t = coeffVec G n t) : F = G := by
  have hser : ∀ {f : SpaceTime → ℂ}, ContDiff ℝ ∞ f → IsSlicePeriodic f → ∀ p : SpaceTime,
      ∑' n, character n p.2 • sliceCoeff f n p.1 = f p := fun {f} hf hp p =>
    have hsl : ContDiff ℝ ∞ fun x => f (p.1, x) := hf.comp (contDiff_const.prodMk contDiff_id)
    tsum_character_smul_coeff (hp p.1) hsl.continuous
      (summable_norm_of_kerNorm (kerNorm_coeff_ne_top 0 (hp p.1) hsl)) p.2
  funext k l p
  rw [← hser (hF k l).1 (hF k l).2 p, ← hser (hG k l).1 (hG k l).2 p]
  exact tsum_congr fun n =>
    congrArg (character n p.2 • ·) (congrFun (congrFun (h n p.1) k) l)

/-- **A quadruple in the kernel is its mean.** -/
theorem eq_meanVec_of_flowOp_eq_zero (hδ : 0 ≤ δ) {F : Fin 4 → Fin 3 → SpaceTime → ℝ}
    (hF : ∀ k l, IsDecaying δ (F k l) ∧ IsSlicePeriodic (F k l))
    (h : ∀ k l p, flowOp F k l p = 0) (k : Fin 4) (l : Fin 3) (p : SpaceTime) :
    F k l p = meanVec F p.1 k l := by
  have hz : ∀ n, n ≠ 0 → coeffVec (toComplex F) n = 0 := fun n hn => by
    have hb : ∃ C, ∀ t, ‖coeffVec (toComplex F) n t‖ ≤ C := by
      choose C hC using fun a b => (toComplex_spec hF a b).1.exists_bound
      refine ⟨∑ a, ∑ b, |C a b|, fun t => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
      have h1 : |C a b| ≤ ∑ a, ∑ b, |C a b| :=
        (Finset.single_le_sum (fun b _ => abs_nonneg (C a b)) (Finset.mem_univ b)).trans
          (Finset.single_le_sum (f := fun a => ∑ b, |C a b|)
            (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a))
      exact (norm_sliceCoeff_le (hC a b) n t).trans
        ((mul_le_mul (le_abs_self _) (exp_le_one hδ t) (Real.exp_pos _).le (abs_nonneg _)).trans
          ((mul_one _).trans_le h1))
    obtain ⟨C, hC⟩ := hb
    refine eq_zero_of_mode (symbolCLM_sq n) (norm_symbolCLM_le n) (one_le_modeLength hn)
      (fun t => (hasDerivAt_coeffVec_of_eq hδ (toComplex_spec hF) n t).congr_deriv ?_) hC
    have e : coeffVec (flowOp (toComplex F)) n t = 0 := by
      rw [flowOp_toComplex fun a b => (hF a b).1.1]
      funext a b
      simp [coeffVec, sliceCoeff, coeff, toComplex, h]
    rw [e, zero_sub]
  have hsl : ContDiff ℝ ∞ fun x => toComplex F k l (p.1, x) :=
    (toComplex_spec hF k l).1.1.comp (contDiff_const.prodMk contDiff_id)
  have e := tsum_character_smul_coeff ((toComplex_spec hF k l).2 p.1) hsl.continuous
    (summable_norm_of_kerNorm (kerNorm_coeff_ne_top 0 ((toComplex_spec hF k l).2 p.1) hsl)) p.2
  rw [tsum_eq_single 0 fun n hn => by
    rw [show coeff (fun x => toComplex F k l (p.1, x)) n = 0 from
      congrFun (congrFun (congrFun (hz n hn) p.1) k) l, smul_zero]] at e
  rw [show coeff (fun x => toComplex F k l (p.1, x)) 0 = _ from
    congrFun (congrFun (coeffVec_toComplex_zero F p.1) k) l, character_zero, one_smul] at e
  exact (Complex.ofReal_injective e).symm

/-- Iterated derivatives of the coefficients are coefficients. -/
theorem iteratedDeriv_coeffVec (hδ : 0 ≤ δ) {F : Fin 4 → Fin 3 → SpaceTime → ℂ}
    (hF : ∀ k l, IsDecaying δ (F k l)) (n : Fin 3 → ℤ) (i : ℕ) :
    iteratedDeriv i (coeffVec F n) =
      coeffVec (fun k l => (dirDeriv (1, 0))^[i] (F k l)) n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    simp only [Function.iterate_succ_apply']
    exact funext fun t =>
      (hasDerivAt_coeffVec hδ (fun k l => (hF k l).iterate_dirDeriv (1, 0) i) n t).deriv

/-- Derivatives of an entry are bounded by those of the quadruple. -/
theorem norm_iteratedDeriv_entry_le {u : ℝ → Mode} (hu : ContDiff ℝ ∞ u) (i : ℕ) (k : Fin 4)
    (l : Fin 3) (t : ℝ) :
    ‖iteratedDeriv i (fun s => u s k l) t‖ ≤ ‖iteratedDeriv i u t‖ := by
  let P : Mode →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) l).comp
    (ContinuousLinearMap.proj (φ := fun _ : Fin 4 => Fin 3 → ℂ) k)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    show (fun s => u s k l) = P ∘ u from rfl]
  refine (P.norm_iteratedFDeriv_comp_left hu.contDiffAt (by exact_mod_cast le_top)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (P.opNorm_le_bound zero_le_one fun v => ?_))
  simpa [P] using (norm_le_pi_norm (v k) l).trans (norm_le_pi_norm v k)

/-- **The image.** -/
theorem exists_flowOp_eq (hδ : 0 ≤ δ) (hδ' : δ ≤ slope) {Y : Fin 4 → Fin 3 → SpaceTime → ℝ}
    (hY : ∀ k l, IsDecaying δ (Y k l) ∧ IsSlicePeriodic (Y k l))
    (h0 : fallingPart (weighted (meanVec Y)) = 0) :
    ∃ F : Fin 4 → Fin 3 → SpaceTime → ℝ, (∀ k l, IsDecaying δ (F k l) ∧ IsSlicePeriodic (F k l)) ∧
      ∀ k l p, flowOp F k l p = Y k l p := by
  have hδh : δ ≤ 1 / 2 := hδ'.trans (by norm_num [slope])
  obtain ⟨m, hm, hms⟩ := exists_zeroMode_solution hδ hδ'
    (isPathQuad_meanVec hδ fun k l => (hY k l).1) h0
  have hYc := toComplex_spec hY
  let g : (Fin 3 → ℤ) → ℝ → Mode := fun n => coeffVec (toComplex Y) n
  have hg : ∀ n, ContDiff ℝ ∞ (g n) := fun n => contDiff_pi.2 fun a => contDiff_pi.2 fun b =>
    contDiff_sliceCoeff hδ (hYc a b).1 n
  choose C hC using fun (r i : ℕ) a b => exists_sliceCoeff_bound r
    ((hYc a b).1.iterate_dirDeriv (1, 0) i) (by
      induction i with
      | zero => exact (hYc a b).2
      | succ i ih => rw [Function.iterate_succ_apply']; exact ih.dirDeriv _)
  let T : ℕ → ℕ → ℝ := fun r j => ∑ i ∈ Finset.range (j + 1), ∑ a, ∑ b, |C r i a b|
  have hT0 : ∀ r j, 0 ≤ T r j := fun r j => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  have hgb : ∀ r j n, ∀ i ≤ j, ∀ t,
      ‖iteratedDeriv i (g n) t‖ ≤ T r j / weight n ^ r * Real.exp (-δ * |t|) := by
    intro r j n i hi t
    rw [iteratedDeriv_coeffVec hδ (fun a b => (hYc a b).1)]
    have := hT0 r j
    have := pow_pos (weight_pos n) r
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (weight_pos n) r), mul_comm]
    refine (hC r i a b n t).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_)
      (Real.exp_pos _).le)
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ a, ∑ b, |C r i a b|)
      (fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    exact (Finset.single_le_sum (fun b _ => abs_nonneg (C r i a b)) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, |C r i a b|)
        (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a))
  choose u hu hub using fun (n : Fin 3 → ℤ) (hn : n ≠ 0) => exists_modeSolution (g := g n)
    (symbolCLM_sq n) (norm_symbolCLM_le n) (one_le_modeLength hn) hδ hδh (hg n).continuous
    (fun t => by simpa using hgb 0 0 n 0 le_rfl t)
  let w : (Fin 3 → ℤ) → ℝ → Mode := fun n =>
    if hn : n = 0 then fun t k l => ((m t k l : ℝ) : ℂ) else u n hn
  have hw : ∀ n t, HasDerivAt (w n)
      (g n t - symbolCLM (gradient n) (w n t) - smallTerm (w n) t) t := fun n t => by
    by_cases hn : n = 0
    · subst hn
      simp only [w, dif_pos, symbolCLM_zero, sub_zero]
      refine hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun l =>
        (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hms t) k) l).ofReal_comp.congr_deriv ?_
      simp [g, smallTerm, coeffVec_toComplex_zero, bracketMap_ofReal, -Complex.ofReal_tanh]
    · simp only [w, dif_neg hn]
      exact hu n hn t
  have hws : ∀ n, ContDiff ℝ ∞ (w n) := fun n => contDiff_modeSolution (hg n) (hw n)
  choose B hB0 hB using exists_derivative_bound
  have hwb : ∀ a b j r, ∃ D, ∀ n t,
      weight n ^ r * ‖iteratedDeriv j (fun s => w n s a b) t‖ ≤ D * Real.exp (-δ * |t|) := by
    intro a b j r
    obtain ⟨D, hD⟩ := (hm a b).decay j
    refine ⟨max D (B j * (2 * Real.pi) ^ j * T (r + j) j), fun n t => ?_⟩
    by_cases hn : n = 0
    · subst hn
      simp only [w, dif_pos]
      rw [show weight (0 : Fin 3 → ℤ) = 1 by simp [weight], one_pow, one_mul]
      refine le_trans ?_ ((hD t).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (Complex.ofRealLI.norm_iteratedFDeriv_comp_left
        ((hm a b).smooth.contDiffAt) (by exact_mod_cast le_top)).le
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right D _) (Real.exp_pos _).le)
      set K : ℝ := T (r + j) j / weight n ^ (r + j) with hKdef
      have hl := one_le_modeLength hn
      have h32 : ∀ s, ‖w n s‖ ≤ 32 * K * Real.exp (-δ * |s|) := by
        refine norm_le_of_mode (symbolCLM_sq n) (norm_symbolCLM_le n) hl hδ hδh
          (hg n).continuous (hw n) (C := 32 * (T 0 0 / weight n ^ 0)) (fun s => ?_)
          (fun s => by simpa using hgb (r + j) j n 0 (Nat.zero_le _) s)
        simp only [w, dif_neg hn]
        refine (hub n hn s).trans ?_
        simp only [pow_zero, div_one]
        exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (hT0 0 0)) (exp_le_one hδ s)
      have h := hB j (symbolCLM (gradient n)) (modeLength n) δ K (g n) (w n) (norm_symbolCLM_le n)
        hl (hg n) (hw n) h32 (fun i hi s => hgb (r + j) j n i hi s) t
      have hK0 : 0 ≤ K := div_nonneg (hT0 _ _) (pow_nonneg (weight_pos n).le _)
      calc weight n ^ r * ‖iteratedDeriv j (fun s => w n s a b) t‖
          ≤ weight n ^ r * (B j * modeLength n ^ j * K * Real.exp (-δ * |t|)) :=
            mul_le_mul_of_nonneg_left ((norm_iteratedDeriv_entry_le (hws n) j a b t).trans h)
              (pow_nonneg (weight_pos n).le _)
        _ ≤ weight n ^ r * (B j * (2 * Real.pi * weight n) ^ j * K * Real.exp (-δ * |t|)) := by
            have := hB0 j
            have := weight_pos n
            gcongr
            exact modeLength_le n
        _ = _ := by
            rw [hKdef, mul_pow, pow_add]
            field_simp [(pow_pos (weight_pos n) r).ne', (pow_pos (weight_pos n) j).ne']
  have hsm : ∀ a b n, ContDiff ℝ ∞ fun s => w n s a b := fun a b n =>
    contDiff_pi.1 (contDiff_pi.1 (hws n) a) b
  choose hW hWp hWc _ _ using fun a b => exists_modeSeries hδ (hsm a b) (hwb a b)
  set W : Fin 4 → Fin 3 → SpaceTime → ℂ := fun a b p =>
    ∑' n, character n p.2 * w n p.1 a b with hWdef
  have hWs : ∀ a b, IsDecaying δ (W a b) ∧ IsSlicePeriodic (W a b) := fun a b =>
    ⟨hW a b, hWp a b⟩
  have hcw : ∀ n, coeffVec W n = w n := fun n =>
    funext fun t => funext fun a => funext fun b => hWc a b n t
  have heq : flowOp W = toComplex Y := by
    refine eq_of_coeffVec_eq (fun a b => flowOp_spec (fun i j => (hW i j).1) hWp a b)
      (fun a b => ⟨(hYc a b).1.1, (hYc a b).2⟩) fun n t => ?_
    rw [coeffVec_flowOp hδ hWs, hcw, (hw n t).deriv]
    abel
  refine ⟨fun a b p => Complex.reCLM (W a b p), fun a b => ⟨(hW a b).clm_comp _, (hWp a b).comp _⟩,
    fun k l p => ?_⟩
  rw [flowOp_clm_comp Complex.reCLM (fun a b => (hW a b).1), heq]
  exact Complex.ofReal_re _

end GaugeAnalysis.WebSpectralFlow

end
