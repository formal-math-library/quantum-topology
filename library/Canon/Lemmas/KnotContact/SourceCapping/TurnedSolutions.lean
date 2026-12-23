/-
The capping operators of the source in positive degree.
-/
import Canon.Lemmas.KnotContact.SourceCapping.FullTurn
import Canon.Lemmas.KnotContact.SourceCapping.Solutions

/-!
# Solutions after a full turn

In the direction of a full turn the equation has a term of order zero.  It has a solution without
zeros that grows like `|z| ^ 2`; products with it turn solutions into holomorphic functions.  So in
positive degree the boundary conditions of a closing path after a full turn are those of a capping
operator.

## Main results

* `KnotContact.SourceCapping.exists_isFramedBy_completed`: values on the boundary that frame the
  completed operators.
-/

open Set Filter Topology
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

/-- The equation of the factor of a full turn has a solution without zeros. -/
theorem exists_turnFactor_solution : ∃ ρ : ℂ → ℂ, ContDiffOn ℝ ∞ ρ upperHalf ∧
    (∀ z ∈ upperHalf, ρ z ≠ 0) ∧ (∀ z ∈ upperHalf, ρ z * turnFactor z = z ^ 2 + 1) ∧
      ∀ z ∈ upperHalf, planeDbar ρ z = -((turnFactor z)⁻¹ * turnDbar z) * ρ z := by
  set ρ : ℂ → ℂ := fun z => if ‖z‖ < 3 then (z + I) ^ 2 else (z ^ 2 + 1) / turnFactor z
  have hI {z : ℂ} (h : ¬ ‖z‖ < 3) : z ≠ I := by
    rintro rfl
    norm_num at h
  have hmul (z : ℂ) (hz : z ∈ upperHalf) : ρ z * turnFactor z = z ^ 2 + 1 := by
    simp only [ρ]
    split_ifs with h
    · rw [turnFactor_of_le hz h.le]
      field_simp [add_I_ne_zero_of_mem hz]
      linear_combination -Complex.I_sq
    · exact div_mul_cancel₀ _ (turnFactor_ne_zero hz (hI h))
  have hnear {z : ℂ} (h : ‖z‖ < 3) : ρ =ᶠ[𝓝[upperHalf] z] fun z => (z + I) ^ 2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt.eventually_lt_const h)]
      with w hw using if_pos hw
  have hfar {z : ℂ} (h : ¬ ‖z‖ < 3) :
      ρ =ᶠ[𝓝[upperHalf] z] fun z => (z ^ 2 + 1) / turnFactor z := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (hI h))]
      with w hw hw' using eq_div_of_mul_eq (turnFactor_ne_zero hw hw') (hmul w hw)
  have hρ : ContDiffOn ℝ ∞ ρ upperHalf := fun z hz => by
    by_cases h : ‖z‖ < 3
    · exact (ContDiff.contDiffWithinAt (by fun_prop)).congr_of_eventuallyEq (hnear h) (if_pos h)
    · exact (((contDiff_id.pow 2).add contDiff_const).contDiffWithinAt.mul
        ((contDiffOn_turnFactor z hz).inv (turnFactor_ne_zero hz (hI h)))).congr_of_eventuallyEq
          (hfar h) (if_neg h)
  refine ⟨ρ, hρ, fun z hz => ?_, hmul, fun z hz => ?_⟩
  · by_cases h : ‖z‖ < 3
    · simp only [ρ, if_pos h]
      exact pow_ne_zero 2 (add_I_ne_zero_of_mem hz)
    · intro h0
      have h1 := hmul z hz
      rw [h0, zero_mul, eq_comm] at h1
      have h2 : (z - I) * (z + I) = 0 := by linear_combination h1 - Complex.I_sq
      exact (mul_ne_zero (sub_ne_zero.2 (hI h)) (add_I_ne_zero_of_mem hz)) h2
  · by_cases h : ‖z‖ < 3
    · have h1 := (((hasDerivAt_id z).add_const I).pow 2).hasFDerivAt.restrictScalars ℝ
      rw [turnDbar_of_lt hz h, planeDbar, (h1.hasFDerivWithinAt.congr_of_eventuallyEq (hnear h)
        (if_pos h)).fderivWithin (uniqueDiffOn_upperHalf z hz)]
      simp
      linear_combination 2 * (z + I) * Complex.I_sq
    · have h1 := planeDbar_mul hz hρ contDiffOn_turnFactor
      have h2 := (((hasDerivAt_id z).pow 2).add_const 1).hasFDerivAt.restrictScalars ℝ
      have h3 : planeDbar (fun w => ρ w * turnFactor w) z = 0 := by
        rw [planeDbar, (h2.hasFDerivWithinAt.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall hmul) (hmul z hz)).fderivWithin
            (uniqueDiffOn_upperHalf z hz)]
        simp
        linear_combination 2 * z * Complex.I_sq
      rw [h3] at h1
      have h4 := turnFactor_ne_zero hz (hI h)
      change 0 = ρ z * turnDbar z + _ at h1
      field_simp
      linear_combination -h1

/-- The factor of a full turn up to real numbers on the boundary, by a function without zeros that
far out depends on the argument alone. -/
theorem exists_fullTurn_phase {ρ : ℂ → ℂ} (hρ : ContDiffOn ℝ ∞ ρ upperHalf)
    (hρ0 : ∀ z ∈ upperHalf, ρ z ≠ 0)
    (hmul : ∀ z ∈ upperHalf, ρ z * turnFactor z = z ^ 2 + 1) :
    ∃ ν : ℂ → ℂ, ContDiffOn ℝ ∞ ν upperHalf ∧ (∀ z ∈ upperHalf, ν z ≠ 0) ∧
      (∀ z ∈ upperHalf, 6 ≤ ‖z‖ → ν z = Complex.exp (-(2 * z.arg) * I)) ∧
        ∀ s : ℝ, ∃ t : ℝ, t ≠ 0 ∧ turnFactor s = t * ν s := by
  set χ : ℂ → ℝ := fun z => Real.smoothTransition (26 - ‖z‖ ^ 2)
  set σ : ℂ → ℂ := fun z => ρ z - 1 + χ z
  have hfar {z : ℂ} (hz : z ∈ upperHalf) (h : 5 ≤ ‖z‖) : σ z = z ^ 2 + χ z := by
    have h1 := hmul z hz
    rw [turnFactor_of_ge (by linarith), mul_one] at h1
    simp only [σ, h1]
    ring
  have hnear {z : ℂ} (h : ‖z‖ ≤ 5) : σ z = ρ z := by
    have h1 : χ z = 1 := Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg z])
    simp [σ, h1]
  have hσ : ContDiffOn ℝ ∞ σ upperHalf := (hρ.sub contDiffOn_const).add
    (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_norm_sq ℝ)))).contDiffOn
  have hσ0 (z : ℂ) (hz : z ∈ upperHalf) : σ z ≠ 0 := by
    obtain h | h := le_total ‖z‖ 5
    · rw [hnear h]
      exact hρ0 z hz
    · rw [hfar hz h]
      intro h1
      have h2 := congrArg norm (eq_neg_of_add_eq_zero_left h1)
      rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg
        (Real.smoothTransition.nonneg _)] at h2
      have h3 : χ z ≤ 1 := Real.smoothTransition.le_one _
      nlinarith
  refine ⟨fun z => (σ z)⁻¹ * ‖σ z‖, (hσ.inv hσ0).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (hσ.norm ℝ hσ0)), fun z hz => ?_, fun z hz h => ?_, fun s => ?_⟩
  · exact mul_ne_zero (inv_ne_zero (hσ0 z hz))
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hσ0 z hz)))
  · have h1 : χ z = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith)
    have h2 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have h3 : σ z = ‖z‖ ^ 2 * Complex.exp (2 * z.arg * I) := by
      rw [hfar hz (by linarith), h1, Complex.ofReal_zero, add_zero]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    have h4 : ‖σ z‖ = ‖z‖ ^ 2 := by
      rw [hfar hz (by linarith), h1, Complex.ofReal_zero, add_zero, norm_pow]
    beta_reduce
    rw [h4, h3, neg_mul, Complex.exp_neg]
    push_cast
    field_simp
  · have hs : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
    obtain ⟨p, hp, h1⟩ : ∃ p : ℝ, p ≠ 0 ∧ σ s * turnFactor s = p := by
      obtain h | h := le_total ‖(s : ℂ)‖ 5
      · exact ⟨s ^ 2 + 1, by positivity, by rw [hnear h, hmul _ hs]; push_cast; rfl⟩
      · refine ⟨s ^ 2 + χ s, ?_, by rw [hfar hs h, turnFactor_of_ge (by linarith)]; push_cast; ring⟩
        have h2 := hσ0 s hs
        rw [hfar hs h] at h2
        exact_mod_cast h2
    have h2 := hσ0 s hs
    have h3 : (‖σ s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h2)
    refine ⟨p / ‖σ s‖, div_ne_zero hp (norm_ne_zero_iff.2 h2), ?_⟩
    push_cast
    rw [← h1]
    field_simp

/-- Spans of real multiples. -/
theorem span_range_smul {ι : Type*} {t : ι → ℝ} (ht : ∀ i, t i ≠ 0) (v : ι → Vec) :
    Submodule.span ℝ (range fun i => t i • v i) = Submodule.span ℝ (range v) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    rw [← inv_smul_smul₀ (ht i) (v i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable {E : CappingEnds} {N : Fin 2 → ℕ} {n : ℕ}

/-- **Explicit solutions after a full turn**: values on the boundary frame the operator of the
source after a full turn, if neither of its two rotations then has an index less than zero. -/
theorem ClosingPath.exists_isFramedBy_turned (P : ClosingPath E) (hN : ∀ i, N i ≤ 2)
    (hk : ∀ i, (N i : ℤ) = E.halfTurns i + 1 + if i = 1 then 2 else 0) (hn : N 0 + N 1 + 1 = n) :
    ∃ f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ), (∀ i, ∀ z ∈ (f i).support, z ∈ upperHalf ∧ z ≠ 0) ∧
      (⟨0, Fin.elim0, fun s => ((fullTurn P.axis s).restrictScalars ℝ).comp (P.frame s),
        gaugePotential (fun z => (fullTurn P.axis z).inverse) 0, E.radial, 0, Fin.elim0⟩ :
          DiscProblem).IsFramedBy fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z) := by
  obtain ⟨ρ, hρ, hρ0, hmul, hρd⟩ := exists_turnFactor_solution
  obtain ⟨ν, hν, hν0, hνR, hνt⟩ := exists_fullTurn_phase hρ hρ0 hmul
  have hreal (s : ℝ) : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  obtain ⟨C, hC⟩ : ∃ C, ∀ z ∈ upperHalf, ‖ρ z‖ ≤ C * (1 + ‖z‖) ^ (2 * (1 : ℤ) : ℝ) := by
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 4).inter_left (isClosed_le
      continuous_const Complex.continuous_im)).exists_bound_of_continuousOn
        (hρ.continuousOn.mono inter_subset_left)
    refine ⟨max C 1, fun z hz => ?_⟩
    have h2 : (1 + ‖z‖) ^ (2 * (1 : ℤ) : ℝ) = (1 + ‖z‖) ^ 2 := by
      rw [Int.cast_one, mul_one, Real.rpow_two]
    have h3 := norm_nonneg z
    rw [h2]
    obtain h | h := le_total ‖z‖ 4
    · exact ((hC z ⟨hz, mem_closedBall_zero_iff.2 h⟩).trans (le_max_left C 1)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
    · have h4 := hmul z hz
      rw [turnFactor_of_ge h, mul_one] at h4
      have h5 : ‖ρ z‖ ≤ ‖z‖ ^ 2 + 1 := by
        rw [h4]
        exact (norm_add_le _ _).trans_eq (by rw [norm_pow, norm_one])
      nlinarith [le_max_right C 1]
  refine P.exists_isFramedBy_of_turn (b := fun z => -((turnFactor z)⁻¹ * turnDbar z))
    (ν := ν) (ρ := ρ) (k := 1) (C := C) hN (by simpa using hk) (fun s => ?_)
    (contDiffOn_gaugePotential_fullTurn _)
    (fun z hz h => gaugePotential_fullTurn_of_gt _ hz (by linarith)) (fun z hz v => ?_) hν hν0
    (by simpa using hνR) hρ hρ0 hρd (fun s => ?_) hC hn
  · obtain ⟨t, ht, h1⟩ := hνt s
    set L : Vec →L[ℝ] Vec := (fullTurn P.axis s).restrictScalars ℝ
    have h2 (i : Fin 3) : L (Complex.exp (P.angle i * closingTime s * I) • P.axis i) =
        (if i = 1 then t else 1) • ((if i = 1 then ν s else 1) *
          Complex.exp (P.angle i * closingTime s * I)) • P.axis i := by
      refine (map_smul (fullTurn P.axis s) _ _).trans ?_
      rw [fullTurn_apply]
      by_cases h : i = 1
      · subst h
        rw [if_pos rfl, if_pos rfl, h1, P.axis.coord_apply, P.axis.repr_self,
          Finsupp.single_eq_same]
        match_scalars
        simp
        ring
      · simp [h]
    rw [ContinuousLinearMap.coe_comp, range_comp, P.range_frame]
    refine (Submodule.map_coe L.toLinearMap _).symm.trans
      (congrArg _ ((Submodule.map_span _ _).trans ?_))
    rw [← range_comp]
    refine (congrArg (fun v => Submodule.span ℝ (range v)) (funext h2)).trans
      (span_range_smul (fun i => ?_) _)
    split_ifs
    exacts [ht, one_ne_zero]
  · rw [gaugePotential_fullTurn_apply _ hz, ← neg_mul]
    rfl
  · obtain ⟨t, ht, h1⟩ := hνt s
    have h2 : ρ s * ν s = ((s ^ 2 + 1) / t : ℝ) := by
      have h3 := hmul s (hreal s)
      have h4 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
      rw [h1] at h3
      push_cast
      rw [← h3]
      field_simp
    rw [h2, Complex.ofReal_im]

/-- **Explicit solutions** for the completed operators of the source: values on the boundary frame
them, if neither of the two rotations has an index less than zero. -/
theorem SourceCapping.exists_isFramedBy_completed (S : SourceCapping E) {a b : ℕ}
    (ha : E.halfTurns 0 + 1 = a) (hb : (E.halfTurns 1 + 1 + bif E.hasFullTurn then 2 else 0) = b)
    (ha2 : a ≤ 2) (hb2 : b ≤ 2) (hn : a + b + 1 = n) :
    ∃ f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ), (∀ i, ∀ z ∈ (f i).support, z ∈ upperHalf ∧ z ≠ 0) ∧
      (⟨0, Fin.elim0, S.completed.frame, S.completed.potential, E.radial, 0, Fin.elim0⟩ :
        DiscProblem).IsFramedBy fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z) := by
  have hN (i : Fin 2) : ![a, b] i ≤ 2 := by fin_cases i <;> assumption
  rw [completed]
  cases h : E.hasFullTurn <;> rw [h] at hb
  · exact S.exists_isFramedBy_of_turn (b := fun _ => 0) (ν := fun _ => 1) (ρ := fun _ => 1)
      (k := 0) (C := 1) hN (fun i => by fin_cases i <;> simp [← ha, ← hb])
      (fun s => by simpa [toEndProblem] using S.range_frame s) contDiffOn_const (fun _ _ _ => rfl)
      (fun _ _ _ => by simp) contDiffOn_const (fun _ _ => one_ne_zero)
      (fun _ _ _ => by simp) contDiffOn_const (fun _ _ => one_ne_zero)
      (fun _ _ => by simp [planeDbar]) (fun _ => by simp) (fun _ _ => by simp) hn
  · exact S.exists_isFramedBy_turned hN (fun i => by fin_cases i <;> simp [← ha, ← hb]) hn

end KnotContact

end
