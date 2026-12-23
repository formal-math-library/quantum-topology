/-
Linear differential equations with a simple pole: the proofs' notions and the official ones.
-/
import Canon.Other.Proofs.Lemmas.Analysis.SimplePole
import Canon.Published3.Analysis.SimplePole
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Linear differential equations with a simple pole

The proofs state non-resonance through units among the bounded operators, and construct the
normal-form solution by its power series.  The official notions ask for bijective maps, and say when
a function is the solution in normal form.

## Main results

* `Published3.Links.SimplePole.isNonResonant_iff`: non-resonance agrees in every Banach algebra.
* `Published3.Links.SimplePole.isNormalFormSolution_iff`: the official solutions in normal form are
  the functions that agree near `0` with the one constructed in the proofs.
-/

open Filter Topology

namespace Published3.Links.SimplePole

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- **Non-resonance agrees** in every Banach algebra. -/
theorem isNonResonant_iff [CompleteSpace 𝔸] (C : 𝔸) :
    Canon.SimplePole.IsNonResonant C ↔ IsNonResonant C := by
  refine forall_congr' fun m => imp_congr Nat.pos_iff_ne_zero ?_
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have h : ⇑(Canon.SimplePole.shifted C m) = fun x => m • x - (C * x - x * C) := by
    funext x
    simp [Canon.SimplePole.shifted, Canon.SimplePole.bracket_apply, Nat.cast_smul_eq_nsmul]
  rw [h]

section Unique

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- An analytic solution `D` of `t D' = C D - D C + t R D` with `D 0 = 0` vanishes near `0` if `C`
is non-resonant. -/
theorem eventually_eq_zero {C : A} {R D : ℝ → A} (hC : IsNonResonant C) (hR : ContinuousAt R 0)
    (hD : AnalyticAt ℝ D 0) (h0 : D 0 = 0)
    (h : ∀ᶠ t in 𝓝[>] 0, t • deriv D t = C * D t - D t * C + t • (R t * D t)) :
    ∀ᶠ t in 𝓝 0, D t = 0 := by
  by_contra hne
  obtain ⟨n, g, hg, hg0, heq⟩ := hD.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  simp only [sub_zero] at heq
  have hn : n ≠ 0 := by
    rintro rfl
    exact hg0 (by simpa [h0] using heq.self_of_nhds.symm)
  have hlim : ∀ᶠ t in 𝓝[>] 0,
      n • g t + t • deriv g t - (C * g t - g t * C) - t • (R t * g t) = 0 := by
    filter_upwards [h, nhdsWithin_le_nhds heq.eventually_nhds,
      nhdsWithin_le_nhds hg.eventually_analyticAt, self_mem_nhdsWithin] with t h1 h2 h3 ht
    have ht0 : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
    have e : deriv D t = t ^ n • deriv g t + (n * t ^ (n - 1)) • g t :=
      (((hasDerivAt_pow n t).smul h3.differentiableAt.hasDerivAt).congr_of_eventuallyEq h2).deriv
    have et : t * t ^ (n - 1) = t ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [e, h2.self_of_nhds] at h1
    have e' : t ^ n • (n • g t + t • deriv g t - (C * g t - g t * C) - t • (R t * g t)) = 0 := by
      simp only [mul_smul_comm, smul_mul_assoc, smul_add, smul_smul] at h1
      rw [← sub_eq_zero, mul_left_comm t, et] at h1
      rw [← h1, ← Nat.cast_smul_eq_nsmul ℝ]
      module
    exact (smul_eq_zero.1 e').resolve_left (pow_ne_zero n ht0)
  have hcont : ContinuousAt (fun t => n • g t + t • deriv g t - (C * g t - g t * C) -
      t • (R t * g t)) 0 := by
    have hg' := hg.deriv.continuousAt
    have hgc := hg.continuousAt
    fun_prop
  have h1 := tendsto_nhds_unique_of_eventuallyEq (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds hlim
  exact hg0 ((hC n hn).1 (by simpa using h1))

open NormedSpace in
/-- The analytic part `H` of a solution `H t ^ C` satisfies `t H' = C H - H C + t R H`. -/
theorem smul_deriv_analyticPart {C : A} {R Y H : ℝ → A} {r : ℝ} (h : ∀ t ∈ Set.Ioo 0 r,
    Y t = H t * exp (Real.log t • C) ∧ HasDerivAt Y ((t⁻¹ • C + R t) * Y t) t) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 r) : t • deriv H t = C * H t - H t * C + t • (R t * H t) := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hE (s : ℝ) : exp (Real.log s • C) * exp (Real.log s • -C) = 1 := by
    rw [← exp_add_of_commute ((Commute.refl C).neg_right.smul_left _ |>.smul_right _), smul_neg,
      add_neg_cancel, exp_zero]
  have hH : ∀ s ∈ Set.Ioo 0 r, H s = Y s * exp (Real.log s • -C) := fun s hs => by
    rw [(h s hs).1, mul_assoc, hE, mul_one]
  have hexp : HasDerivAt (fun s : ℝ => exp (Real.log s • -C))
      (t⁻¹ • (exp (Real.log t • -C) * -C)) t :=
    (hasDerivAt_exp_smul_const (-C) (Real.log t)).scomp t (Real.hasDerivAt_log ht.1.ne')
  have hd := (((h t ht).2.mul hexp).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hH)).deriv
  rw [hd, mul_assoc _ (Y t), ← hH t ht, mul_smul_comm, ← mul_assoc (Y t), ← hH t ht, smul_add,
    smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul, add_mul, smul_add, smul_mul_assoc, smul_smul,
    mul_inv_cancel₀ ht.1.ne', one_smul, mul_neg]
  abel

end Unique

variable [CompleteSpace 𝔸]

/-- A power series with geometrically bounded coefficients is analytic at `0`. -/
theorem analyticAt_tsum {a : ℕ → 𝔸} {s B : ℝ} (hs : 0 < s) (ha : ∀ m, ‖a m‖ * s ^ m ≤ B) :
    AnalyticAt ℂ (fun t : ℂ => ∑' m, t ^ m • a m) 0 := by
  refine (Complex.differentiableOn_tsum_of_summable_norm (u := fun m => B * (1 / 2) ^ m)
    (summable_geometric_two.mul_left B) (fun m => by fun_prop) Metric.isOpen_ball
    fun m t ht => ?_).analyticAt (Metric.ball_mem_nhds 0 (half_pos hs))
  rw [mem_ball_zero_iff] at ht
  rw [norm_smul, norm_pow]
  calc ‖t‖ ^ m * ‖a m‖ ≤ (s / 2) ^ m * ‖a m‖ := by gcongr
    _ = ‖a m‖ * s ^ m * (1 / 2) ^ m := by rw [div_pow, div_pow]; ring
    _ ≤ B * (1 / 2) ^ m := by gcongr; exact ha m

/-- The same for real arguments. -/
theorem analyticAt_tsum_ofReal {a : ℕ → 𝔸} {s B : ℝ} (hs : 0 < s) (ha : ∀ m, ‖a m‖ * s ^ m ≤ B) :
    AnalyticAt ℝ (fun t : ℝ => ∑' m, (t : ℂ) ^ m • a m) 0 := by
  have h := (analyticAt_tsum hs ha).restrictScalars (𝕜 := ℝ)
  rw [← Complex.ofReal_zero] at h
  exact h.comp (Complex.ofRealCLM.analyticAt 0)

open Canon.SimplePole in
/-- **The normal-form solutions agree.**  Let `C` be non-resonant and let the coefficients of the
regular part be bounded geometrically.  The official solutions in normal form are then the functions
that agree with the solution of the proofs for small positive arguments. -/
theorem isNormalFormSolution_iff {C : 𝔸} {r : ℕ → 𝔸} {M ρ : ℝ} (hC : IsNonResonant C) (hρ : 0 < ρ)
    (hr : ∀ j, ‖r j‖ * ρ ^ j ≤ M) (Y : ℝ → 𝔸) :
    IsNormalFormSolution C (fun t => regularPart r t) Y ↔
      ∀ᶠ t in 𝓝[>] 0, Y t = solution C r t := by
  have hC' := (isNonResonant_iff C).2 hC
  obtain ⟨B, hB⟩ := exists_norm_coeff_mul_pow_le hC' hr (half_pos hρ).le (half_lt_self hρ)
  have hH : AnalyticAt ℝ (fun t : ℝ => holomorphicPart C r t) 0 :=
    analyticAt_tsum_ofReal (half_pos hρ) hB
  have hR : AnalyticAt ℝ (fun t : ℝ => regularPart r t) 0 := analyticAt_tsum_ofReal hρ hr
  have hH0 : holomorphicPart C r ((0 : ℝ) : ℂ) = 1 := by
    rw [holomorphicPart, tsum_eq_single 0 fun m hm => by simp [hm]]
    simp [coeff_zero]
  have hsol : ∀ t ∈ Set.Ioo 0 ρ, solution C r t =
      holomorphicPart C r t * NormedSpace.exp (Real.log t • C) ∧
        HasDerivAt (solution C r) ((t⁻¹ • C + regularPart r t) * solution C r t) t := by
    intro t ht
    have h := isSolutionOn_solution hC' hr t ht
    rw [Canon.NilpotentODE.poleCoeff, ← Complex.ofReal_inv, Complex.coe_smul] at h
    exact ⟨by rw [solution, Canon.NilpotentODE.logExp, Complex.coe_smul], h⟩
  constructor
  · rintro ⟨H, hHan, hHone, r', hr', h⟩
    have h0 := eventually_eq_zero hC hR.continuousAt (hHan.sub hH)
      (sub_eq_zero.2 (hHone.trans hH0.symm)) (by
      filter_upwards [Ioo_mem_nhdsGT hr', Ioo_mem_nhdsGT hρ,
        nhdsWithin_le_nhds hHan.eventually_analyticAt,
        nhdsWithin_le_nhds hH.eventually_analyticAt] with t h1 h2 h3 h4
      have e1 := smul_deriv_analyticPart h h1
      have e2 := smul_deriv_analyticPart hsol h2
      have e3 := (h3.differentiableAt.hasDerivAt.sub h4.differentiableAt.hasDerivAt).deriv
      rw [e3, smul_sub, e1, e2]
      simp only [Pi.sub_apply, mul_sub, sub_mul, smul_sub]
      abel)
    filter_upwards [Ioo_mem_nhdsGT hr', Ioo_mem_nhdsGT hρ, nhdsWithin_le_nhds h0] with t h1 h2 h3
    rw [(h t h1).1, (hsol t h2).1, sub_eq_zero.1 h3]
  · intro h
    obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    refine ⟨_, hH, hH0, min ε ρ, lt_min hε hρ, fun t ht => ?_⟩
    have h1 : t ∈ Set.Ioo 0 ε := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have h2 : t ∈ Set.Ioo 0 ρ := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    have h3 : Y t = solution C r t := h h1
    rw [h3]
    exact ⟨(hsol t h2).1, (hsol t h2).2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h1) h)⟩

end Published3.Links.SimplePole
