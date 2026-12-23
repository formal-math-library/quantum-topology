/-
The exchange of the necks of a closed disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedBy
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedStar
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedIndex

/-!
# The exchange of the necks

Operators with one end are put in at all ends of a linear problem with punctures, at small scales.
A solution that tends to radial vectors at the first puncture and at infinity, and vanishes near the
other punctures, is cut off at both necks.  The section over the closed disc that arises exchanges
translation at the one neck for translation at the other one.

## Main results

* `KnotContact.exists_exchange`: the section.
-/

open Set Filter Topology Bornology
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (uniqueDiffOn_upperHalf)

private theorem invert_mem_iff {z : ℂ} : invert z ∈ upperHalf ↔ z ∈ upperHalf := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp [invert]
  · exact ⟨fun h => invert_invert h0 ▸ invert_mem_upperHalf h, invert_mem_upperHalf⟩

/-- A map that decays at an end is small near the end. -/
private theorem exists_norm_lt {g : ℂ → Vec} {σ ε : ℝ}
    (h : IsExpDecaying σ fun w => g (Complex.exp w)) (hε : 0 < ε) :
    ∃ N, ∀ z ∈ upperHalf, z ≠ 0 → N ≤ σ * Real.log ‖z‖ → ‖g z‖ < ε := by
  obtain ⟨N, hN⟩ := h.exists_norm_lt hε
  refine ⟨N, fun z hz h0 hzN => ?_⟩
  have h1 := hN (Complex.log z) (by
    simp [endStrip, Complex.log_im, Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi]) (by
      rwa [Complex.log_re])
  rwa [Complex.exp_log h0] at h1

section CutOff

variable {γ : ℂ → ℝ} {B : ℂ → Vec →L[ℝ] Vec} {ξ : ℂ → Vec} {R : ℝ} {z : ℂ}

/-- The derivative of type `(0, 1)` of a real function. -/
private def conjDeriv (γ : ℂ → ℝ) (z : ℂ) : ℂ :=
  fderiv ℝ γ z 1 + Complex.I * fderiv ℝ γ z Complex.I

/-- A function with values between zero and one is stationary where it is one of these. -/
private theorem conjDeriv_eq_zero (h : ∀ z, γ z ∈ Icc 0 1) (hz : γ z = 0 ∨ γ z = 1) :
    conjDeriv γ z = 0 := by
  have h1 : fderiv ℝ γ z = 0 := by
    rcases hz with hz | hz
    · exact IsLocalMin.fderiv_eq_zero (.of_forall fun w => hz ▸ (h w).1)
    · exact IsLocalMax.fderiv_eq_zero (.of_forall fun w => hz ▸ (h w).2)
  simp [conjDeriv, h1]

/-- The derivative in a holomorphic coordinate. -/
private theorem conjDeriv_comp {g : ℂ → ℂ} {c : ℂ} (hγ : DifferentiableAt ℝ γ (g z))
    (hg : HasFDerivAt g (c • ContinuousLinearMap.id ℝ ℂ) z) :
    conjDeriv (fun w => γ (g w)) z = (starRingEnd ℂ) c * conjDeriv γ (g z) := by
  have h1 (v : ℂ) : fderiv ℝ (fun w => γ (g w)) z v =
      (c * v).re * fderiv ℝ γ (g z) 1 + (c * v).im * fderiv ℝ γ (g z) Complex.I := by
    have h2 := (hγ.hasFDerivAt.comp z hg).fderiv
    rw [Function.comp_def] at h2
    rw [h2, ← smul_eq_mul (α := ℝ), ← smul_eq_mul (α := ℝ), ← map_smul, ← map_smul, ← map_add,
      Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    rfl
  rw [conjDeriv, conjDeriv, h1, h1]
  apply Complex.ext <;> simp
  ring

/-- The operator on a section that is cut off. -/
private theorem dbarOperator_cut (hz : z ∈ upperHalf) (hγ : DifferentiableAt ℝ γ z)
    (hξ : DifferentiableWithinAt ℝ ξ upperHalf z) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (fun w => γ w • ξ w) z =
      γ z • dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ z + conjDeriv γ z • ξ z := by
  have h1 : fderivWithin ℝ (fun w => γ w • ξ w) upperHalf z = _ :=
    (hγ.hasFDerivAt.hasFDerivWithinAt.smul hξ.hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_upperHalf z hz)
  rw [dbarOperator_apply _ _ hz, dbarOperator_apply _ _ hz, conjDeriv, h1, map_smul]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_add, add_smul,
    mul_smul, Complex.coe_smul, smul_comm (γ z) Complex.I]
  abel

/-- The cut-off of the neck in the coordinate `-1 / z`. -/
private def cut (R : ℝ) : ℂ → ℝ :=
  Function.update (fun z => Real.smoothTransition (‖invert z‖ / R - 1)) 0 1

private theorem cut_mem (R : ℝ) (z : ℂ) : cut R z ∈ Icc 0 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [cut]
  · rw [cut, Function.update_of_ne hz]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem cut_eq_one (hR : 0 < R) (hz : 2 * (R * ‖z‖) ≤ 1) : cut R z = 1 := by
  rcases eq_or_ne z 0 with rfl | h
  · exact Function.update_self ..
  have h0 := norm_pos_iff.2 h
  rw [cut, Function.update_of_ne h, Real.smoothTransition.one_of_one_le]
  rw [norm_invert, le_sub_iff_add_le, le_div_iff₀ hR, one_add_one_eq_two, ← one_div, le_div_iff₀ h0]
  linarith

private theorem cut_eq_zero (hR : 0 < R) (hz : 1 ≤ R * ‖z‖) : cut R z = 0 := by
  have h0 : 0 < ‖z‖ := pos_of_mul_pos_right (one_pos.trans_le hz) hR.le
  rw [cut, Function.update_of_ne (norm_pos_iff.1 h0), Real.smoothTransition.zero_of_nonpos]
  rwa [norm_invert, sub_nonpos, div_le_one hR, inv_le_comm₀ h0 hR, inv_le_iff_one_le_mul₀' hR]

private theorem contDiff_cut (hR : 0 < R) : ContDiff ℝ ∞ (cut R) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine (contDiffAt_const (c := 1)).congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ w : ℂ in 𝓝 0, 2 * (R * ‖w‖) < 1 :=
      (by fun_prop : Continuous fun w : ℂ => 2 * (R * ‖w‖)).continuousAt.eventually_lt_const
        (by simp)
    filter_upwards [h1] with w hw using cut_eq_one hR hw.le
  · refine (Real.smoothTransition.contDiff.contDiffAt.comp z ((((contDiffAt_norm ℝ
      (invert_ne_zero hz)).comp z (contDiffAt_invert hz)).div_const R).sub
        (contDiffAt_const (c := 1)))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using Function.update_of_ne hw ..

/-- The image of translation at the neck. -/
private theorem invertForm_operator {C : EndOperator} {r : Vec} (hC : C.IsCap r)
    (hR : C.IsStatic R) (hz : z ∈ upperHalf) :
    invertForm (C.operator (neckVariation r R)) z = conjDeriv (cut R) z • r := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [conjDeriv_eq_zero (cut_mem R) (.inr (cut_eq_one hR.1 (by simp)))]
    simp [invertForm]
  have h1 : (fun w => neckVariation r R (invert w)) =ᶠ[𝓝 z] fun w => cut R w • r := by
    filter_upwards [isOpen_ne.mem_nhds h0] with w hw
    rw [cut, Function.update_of_ne hw, neckVariation]
  rw [EndOperator.operator, invertForm_dbarOperator hz h0 ((contDiff_neckVariation
    hR.1).differentiable (by simp) _).differentiableWithinAt, dbarOperator_congr h1,
    dbarOperator_cut hz ((contDiff_cut hR.1).differentiable (by simp) z)
      (differentiableWithinAt_const r), add_eq_right, dbarOperator_apply _ _ hz]
  by_cases h2 : R ≤ ‖invert z‖
  · simp [invertForm, hC.potential_radial hR (invert_mem_upperHalf hz) h2]
  · rw [cut_eq_zero hR.1, zero_smul]
    rw [norm_invert, not_le, inv_lt_comm₀ (norm_pos_iff.2 h0) hR.1] at h2
    exact ((inv_lt_iff_one_lt_mul₀' hR.1).1 h2).le

private theorem contDiff_conjDeriv (hR : 0 < R) : ContDiff ℝ ∞ (conjDeriv (cut R)) := by
  have h := (contDiff_cut hR).fderiv_right (m := ∞) (by simp)
  exact (Complex.ofRealCLM.contDiff.comp (h.clm_apply contDiff_const)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (h.clm_apply contDiff_const)))

/-- A map that tends to `c • r` at infinity, times the derivative of the cut-off at a small scale,
is near the image of translation at the neck. -/
private theorem eventually_isNearNeck {C : EndOperator} {r : Vec} {c L η : ℝ} (hC : C.IsCap r)
    (hR : C.IsStatic R) (hr : r ≠ 0) (hc : c ≠ 0) (hη : 0 < η)
    (hξ : ∀ z ∈ upperHalf, L < ‖z‖ → ContDiffWithinAt ℝ ∞ ξ upperHalf z)
    (h0 : ∀ z ∉ upperHalf, ξ z = 0)
    (hξr : ∀ ε > 0, ∃ N, ∀ z ∈ upperHalf, N ≤ ‖z‖ → ‖ξ z - c • r‖ < ε) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, let φ : ℂ → Vec := fun z => (ν * conjDeriv (cut R) (ν * z)) • c⁻¹ • ξ z
      φ ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) ∧
        C.IsNearNeck r R η fun z => ν⁻¹ • φ (z / ν) := by
  have hR0 := hR.1
  have hs {z : ℂ} (hz : 2 * (R * ‖z‖) ≤ 1 ∨ 1 ≤ R * ‖z‖) : conjDeriv (cut R) z = 0 :=
    conjDeriv_eq_zero (cut_mem R) (hz.symm.imp (cut_eq_zero hR0) (cut_eq_one hR0))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R⁻¹).exists_bound_of_continuousOn
    (contDiff_conjDeriv hR0).continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hR0.le))
  have hM' (z : ℂ) : ‖conjDeriv (cut R) z‖ ≤ M := by
    rcases le_total ‖z‖ R⁻¹ with h | h
    · exact hM z (mem_closedBall_zero_iff.2 h)
    · rwa [hs (.inr ((inv_le_iff_one_le_mul₀' hR0).1 h)), norm_zero]
  obtain ⟨N, hN⟩ := hξr (|c| * (η / (M + 1))) (by positivity)
  have h1 : ∀ᶠ ν : ℝ in 𝓝 0, 2 * (R * (ν * max L N)) < 1 :=
    (by fun_prop : Continuous fun ν : ℝ => 2 * (R * (ν * max L N))).continuousAt.eventually_lt_const
      (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with ν hν hν0
  replace hν0 : 0 < ν := hν0
  have hν' {z : ℂ} (hz : 1 ≤ 2 * (R * (ν * ‖z‖))) : max L N < ‖z‖ := by
    refine lt_of_not_ge fun h => hν.not_ge (hz.trans ?_)
    gcongr
  intro φ
  have hφ {z : ℂ} (hz : 2 * (R * (ν * ‖z‖)) ≤ 1 ∨ 1 ≤ R * (ν * ‖z‖)) : φ z = 0 := by
    simp only [φ]
    rw [hs, mul_zero, zero_smul]
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hν0.le]
  refine ⟨mem_discTargets_of_eq_zero (fun z hz => ?_) ?_ (fun i => i.elim0)
    (hasBasis_cobounded_norm.eventually_iff.2 ⟨(R * ν)⁻¹, trivial, fun z hz _ => hφ (.inr ?_)⟩),
    fun z => ?_⟩
  · rw [puncturedHalf_elim0] at hz
    simp only [φ, h0 z hz, smul_zero]
  · rw [puncturedHalf_elim0]
    intro z hz
    rcases lt_or_ge (2 * (R * (ν * ‖z‖))) 1 with h | h
    · refine (contDiffWithinAt_const (c := (0 : Vec))).congr_of_eventuallyEq
        (nhdsWithin_le_nhds ?_) (hφ (.inl h.le))
      filter_upwards [(by fun_prop : Continuous fun w : ℂ =>
        2 * (R * (ν * ‖w‖))).continuousAt.eventually_lt_const h] with w hw using hφ (.inl hw.le)
    · exact (contDiff_const.mul ((contDiff_conjDeriv hR0).comp (contDiff_const.mul
        contDiff_id))).contDiffWithinAt.smul ((hξ z hz ((le_max_left _ _).trans_lt
          (hν' h))).const_smul _)
  · rw [← mul_assoc]
    exact (inv_le_iff_one_le_mul₀' (by positivity)).1 hz
  · have h2 : ν⁻¹ • φ (z / ν) = conjDeriv (cut R) z • c⁻¹ • ξ (z / ν) := by
      have : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν0.ne'
      simp only [φ]
      rw [mul_div_cancel₀ _ this, ← Complex.coe_smul, smul_smul, Complex.ofReal_inv,
        inv_mul_cancel_left₀ this]
    have h3 : z / ν ∈ upperHalf ↔ z ∈ upperHalf := by
      rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im, le_div_iff₀ hν0, zero_mul]
      rfl
    beta_reduce
    by_cases hz : z ∈ upperHalf
    · rw [h2, invertForm_operator hC hR hz, ← smul_sub, norm_smul]
      refine ⟨?_, fun h => ?_⟩
      · rcases lt_or_ge (2 * (R * ‖z‖)) 1 with h | h
        · rw [hs (.inl h.le), norm_zero, zero_mul]
          exact hη.le
        · have h4 : ‖z / ν‖ = ‖z‖ / ν := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hν0.le]
          have h5 := hN (z / ν) (h3.2 hz) ((le_max_right _ _).trans (hν' (by
            rwa [h4, mul_div_cancel₀ _ hν0.ne'])).le)
          have h6 : ‖c⁻¹ • ξ (z / ν) - r‖ ≤ η / (M + 1) := by
            rw [← inv_smul_smul₀ hc r, ← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs,
              inv_mul_le_iff₀ (abs_pos.2 hc)]
            exact h5.le
          refine (mul_le_mul (hM' z) h6 (norm_nonneg _) hM0).trans ?_
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith
      · have h4 := h.self_of_nhds
        rw [invertForm_operator hC hR hz] at h4
        rw [(smul_eq_zero.1 h4).resolve_right hr, zero_smul]
    · have h4 : ν⁻¹ • φ (z / ν) = 0 := by
        rw [h2, h0 _ (mt h3.1 hz), smul_zero, smul_zero]
      have h5 : invertForm (C.operator (neckVariation r R)) z = 0 :=
        smul_eq_zero_of_right _ (if_neg fun h => hz (invert_mem_iff.1 h.1))
      rw [h4, h5, sub_zero, norm_zero]
      exact ⟨hη.le, fun _ => rfl⟩

end CutOff

variable {m a : ℕ} {x : Fin (m + 1) → ℝ} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
  {B : ℂ → Vec →L[ℝ] Vec} {r r' : Vec} {ψ : Fin a → ℂ → Vec} {C' : EndOperator}
  {E : Fin (m + 1) → EndOperator}

/-- **The exchange of the necks.**  Off the ends the solution `f` is a section `S` whose image is
the sum of those of translation at the first neck and at infinity, up to the images of the added
unknowns. -/
theorem exists_exchange {f : ℂ → Vec} {c : Fin a → ℝ} {c₀ c₁ R R₁ η : ℝ}
    (hE : (E 0).IsCap r') (hER : (E 0).IsStatic R) (hC' : C'.IsCap r) (hCR : C'.IsStatic R)
    (hR₁ : R₁ ≤ R) (hη : 0 < η) (hr : r ≠ 0) (hr' : r' ≠ 0) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hψ : ∃ η > 0, ∀ j, ∀ z : ℂ, (1 ≤ η * ‖z‖ ∨ ∃ i, ‖z - x i‖ ≤ η) → ψ j z = 0)
    (hf : ContDiffOn ℝ ∞ f (puncturedHalf x)) (hf0 : ∀ z ∉ puncturedHalf x, f z = 0)
    (hfF : ∀ s : ℝ, (∀ i, s ≠ x i) → f s ∈ (F s).range)
    (hBf : dbarOperator x B f = ∑ j, c j • ψ j)
    (hfx : ∀ i : Fin m, f =ᶠ[𝓝 (x i.succ : ℂ)] 0)
    (hf₀ : IsExpDecaying (-1) fun w => f (x 0 + Complex.exp w) - c₀ • r')
    (hf₁ : IsExpDecaying 1 fun w => f (Complex.exp w) - c₁ • r) :
    ∃ ρ > 0, ∀ δ > 0, ∃ t > 0, ∀ (lam : Fin (m + 1) → ℝ) (ν κ η' : ℝ)
      (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)),
      (∀ i, lam i ∈ Ioo 0 t) → ν ∈ Ioo 0 t →
      (⟨m + 1, x, F, B, r, a, ψ⟩ : DiscProblem).IsClosedBy E C' lam ν R₁ κ η' T →
      ∃ φ₀ φ₁ S : ℂ → Vec,
        φ₀ ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) ∧
        (E 0).IsNearNeck r' R η (fun z => (lam 0)⁻¹ • φ₀ (z / lam 0)) ∧
        φ₁ ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) ∧
        C'.IsNearNeck r R η (fun z => ν⁻¹ • φ₁ (z / ν)) ∧
        (ContDiffOn ℝ ∞ S upperHalf ∧ (∀ z ∉ upperHalf, S z = 0) ∧
          ∀ s : ℝ, S s ∈ (T.1 s).range) ∧
        (∀ z ∈ upperHalf, (‖z - x 0‖ ≤ R * lam 0 ∨ 1 ≤ R * (ν * ‖z‖) ∨
          ∃ i : Fin m, ‖z - x i.succ‖ ≤ ρ) → S z = 0) ∧
        (∀ z ∈ upperHalf, δ ≤ ‖z - x 0‖ → δ * ‖z‖ ≤ 1 → S z = f z) ∧
        ∀ z ∈ upperHalf, z ≠ x 0 → dbarOperator (Fin.elim0 : Fin 0 → ℝ) T.2 S z =
          c₀ • ((starRingEnd ℂ) (z - x 0) ^ 2)⁻¹ • φ₀ (-1 / (z - x 0)) + c₁ • φ₁ z +
            ∑ j, c j • ψ j z := by
  have hR := hER.1
  obtain ⟨η₀, hη₀, hψ⟩ := hψ
  have hfs {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ x 0) : ContDiffWithinAt ℝ ∞ f upperHalf z ∧
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) B f z = ∑ j, c j • ψ j z := by
    by_cases h : ∃ i : Fin m, z = x i.succ
    · obtain ⟨i, rfl⟩ := h
      refine ⟨(contDiffWithinAt_const (c := (0 : Vec))).congr_of_eventuallyEq
        (nhdsWithin_le_nhds (hfx i)) (hfx i).self_of_nhds, ?_⟩
      rw [dbarOperator_congr (hfx i), dbarOperator_zero, Finset.sum_eq_zero fun j _ => by
        rw [hψ j _ (.inr ⟨i.succ, by simpa using hη₀.le⟩), smul_zero]]
      rfl
    · have h1 : z ∈ puncturedHalf x := ⟨hz, Fin.forall_fin_succ.2 ⟨h0, fun i hi => h ⟨i, hi⟩⟩⟩
      refine ⟨(hf z h1).mono_of_mem_nhdsWithin (puncturedHalf_mem_nhdsWithin h1), ?_⟩
      have h2 := congrFun hBf z
      rw [dbarOperator, if_pos h1] at h2
      rw [dbarOperator_apply _ _ hz, h2, Finset.sum_apply]
      rfl
  obtain ⟨ρ, hρ, hfρ⟩ : ∃ ρ > 0, ∀ (i : Fin m) (z : ℂ), ‖z - x i.succ‖ ≤ ρ → f z = 0 := by
    have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ (i : Fin m) (z : ℂ), ‖z - x i.succ‖ ≤ ρ → f z = 0 :=
      eventually_all.2 fun i => by
        obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hfx i)
        filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ z hz using
          h ((dist_eq_norm _ _).trans_lt (hz.trans_lt hρ.2))
    obtain ⟨ρ, h, hρ⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ρ, hρ, h⟩
  refine ⟨ρ, hρ, fun δ hδ => ?_⟩
  have hx₀ (w : ℂ) : x 0 + w ∈ upperHalf ↔ w ∈ upperHalf := by simp [upperHalf]
  have h₀ := eventually_isNearNeck (ξ := fun u => f (x 0 + invert u)) (L := 0) hE hER hr' hc₀ hη
    (fun u hu hu0 => ((hfs ((hx₀ _).2 (invert_mem_iff.2 hu)) (by
      simpa using invert_ne_zero (norm_pos_iff.1 hu0))).1.comp u (contDiffAt_const.add
        (contDiffAt_invert (norm_pos_iff.1 hu0))).contDiffWithinAt fun w hw =>
          (hx₀ _).2 (invert_mem_iff.2 hw)))
    (fun u hu => hf0 _ fun h => hu (invert_mem_iff.1 ((hx₀ _).1 h.1)))
    (fun ε hε => by
      obtain ⟨N, hN⟩ := exists_norm_lt (g := fun w => f (x 0 + w) - c₀ • r') hf₀ hε
      refine ⟨Real.exp N, fun u hu hu0 => ?_⟩
      have h1 := (Real.exp_pos N).trans_le hu0
      refine hN _ (invert_mem_iff.2 hu) (invert_ne_zero (norm_pos_iff.1 h1)) ?_
      rw [norm_invert, Real.log_inv, neg_one_mul, neg_neg]
      exact (Real.le_log_iff_exp_le h1).2 hu0)
  have h₁ := eventually_isNearNeck (ξ := f) (L := |x 0|) hC' hCR hr hc₁ hη
    (fun z hz h => (hfs hz fun h0 => by simp [h0] at h).1) (fun z hz => hf0 z fun h => hz h.1)
    (fun ε hε => by
      obtain ⟨N, hN⟩ := exists_norm_lt (g := fun w => f w - c₁ • r) hf₁ hε
      refine ⟨Real.exp N, fun u hu hu0 => ?_⟩
      have h1 := (Real.exp_pos N).trans_le hu0
      refine hN _ hu (norm_pos_iff.1 h1) ?_
      rw [one_mul]
      exact (Real.le_log_iff_exp_le h1).2 hu0)
  obtain ⟨δ', hδ', hδδ, hδη, hδx⟩ : ∃ δ' > 0, δ' ≤ δ ∧ δ' ≤ η₀ ∧ δ' * (1 + |x 0|) ≤ 1 :=
    ⟨min δ (min η₀ (1 + |x 0|)⁻¹), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), by
        rw [← le_div_iff₀ (by positivity), one_div]
        exact (min_le_right _ _).trans (min_le_right _ _)⟩
  have h₂ : ∀ᶠ τ : ℝ in 𝓝 0, R * τ < ρ ∧ 2 * (R * τ) < δ' :=
    ((by fun_prop : Continuous fun τ : ℝ => R * τ).continuousAt.eventually_lt_const
      (by simpa)).and ((by fun_prop : Continuous fun τ : ℝ =>
        2 * (R * τ)).continuousAt.eventually_lt_const (by simpa))
  obtain ⟨t, ht, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (h₀.and (h₁.and (nhdsWithin_le_nhds h₂)))
  refine ⟨t, ht, fun lam ν κ η' T hlam hν hT => ?_⟩
  obtain ⟨⟨hφ₀, hφ₀'⟩, -, -, h0⟩ := h (hlam 0)
  obtain ⟨-, ⟨hφ₁, hφ₁'⟩, -, h1⟩ := h hν
  have hl : 0 < lam 0 := (hlam 0).1
  have hn₀ (z : ℂ) : ‖lam 0 * invert (z - x 0)‖ = lam 0 / ‖z - x 0‖ := by
    rw [norm_mul, norm_invert, Complex.norm_real, Real.norm_of_nonneg hl.le, div_eq_mul_inv]
  have hn₁ (z : ℂ) : ‖ν * z‖ = ν * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.1.le]
  have hb₀ {z : ℂ} (hz : δ' ≤ ‖z - x 0‖) : cut R (lam 0 * invert (z - x 0)) = 1 := by
    refine cut_eq_one hR ?_
    rw [hn₀, ← mul_div_assoc, ← mul_div_assoc, div_le_one (hδ'.trans_le hz)]
    exact h0.le.trans hz
  have hb₁ {z : ℂ} (hz : δ' * ‖z‖ ≤ 1) : cut R (ν * z) = 1 := by
    refine cut_eq_one hR ?_
    rw [hn₁, ← mul_assoc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)).trans hz
  set S : ℂ → Vec := fun z => cut R (lam 0 * invert (z - x 0)) • cut R (ν * z) • f z with hS
  have hS0 {z : ℂ} (hz : ‖z - x 0‖ ≤ R * lam 0 ∨ 1 ≤ R * (ν * ‖z‖) ∨
      ∃ i : Fin m, ‖z - x i.succ‖ ≤ ρ) : S z = 0 := by
    rcases hz with hz | hz | ⟨i, hz⟩
    · rcases eq_or_ne z (x 0) with rfl | hz0
      · simp [hS, hf0 (x 0) fun h => h.2 0 rfl]
      · simp only [hS]
        rw [cut_eq_zero hR, zero_smul]
        rwa [hn₀, ← mul_div_assoc, one_le_div (norm_pos_iff.2 (sub_ne_zero.2 hz0))]
    · simp only [hS]
      rw [cut_eq_zero (z := ν * z) hR (by rwa [hn₁]), zero_smul, smul_zero]
    · simp only [hS]
      rw [hfρ i z hz, smul_zero, smul_zero]
  have hfar {z : ℂ} (hz : S z ≠ 0) : (∀ i, R₁ * lam i ≤ ‖z - x i‖) ∧ R₁ * (ν * ‖z‖) ≤ 1 := by
    have h2 := not_or.1 (mt hS0 hz)
    have h3 := not_or.1 h2.2
    rw [not_le] at h2 h3
    refine ⟨Fin.forall_fin_succ.2 ⟨?_, fun i => ?_⟩, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hR₁ hl.le).trans h2.1.le
    · exact (mul_le_mul_of_nonneg_right hR₁ (hlam i.succ).1.le).trans
        ((h (hlam i.succ)).2.2.1.le.trans (le_of_not_ge fun h4 => h3.2 ⟨i, h4⟩))
    · exact (mul_le_mul_of_nonneg_right hR₁ (by have := hν.1; positivity)).trans h3.1.le
  have hd₀ {z : ℂ} (hz : z ≠ x 0) :
      ContDiffAt ℝ ∞ (fun w : ℂ => cut R (lam 0 * invert (w - x 0))) z :=
    (contDiff_cut hR).contDiffAt.comp z (contDiffAt_const.mul
      ((contDiffAt_invert (sub_ne_zero.2 hz)).comp z (contDiffAt_id.sub contDiffAt_const)))
  have hd₁ : ContDiff ℝ ∞ fun w : ℂ => cut R (ν * w) :=
    (contDiff_cut hR).comp (contDiff_const.mul contDiff_id)
  refine ⟨_, _, S, hφ₀, hφ₀', hφ₁, hφ₁', ⟨fun z hz => ?_, fun z hz => ?_, fun s => ?_⟩,
    fun z _ => hS0, fun z _ hz hz' => ?_, fun z hz hz0 => ?_⟩
  · rcases eq_or_ne z (x 0) with rfl | hz0
    · refine (contDiffWithinAt_const (c := (0 : Vec))).congr_of_eventuallyEq
        (nhdsWithin_le_nhds ?_) (hS0 (.inl (by simpa using (mul_pos hR hl).le)))
      filter_upwards [Metric.closedBall_mem_nhds _ (mul_pos hR hl)] with w hw using
        hS0 (.inl (mem_closedBall_iff_norm.1 hw))
    · exact (hd₀ hz0).contDiffWithinAt.smul (hd₁.contDiffWithinAt.smul (hfs hz hz0).1)
  · simp [hS, hf0 z fun h => hz h.1]
  · by_cases h2 : S s = 0
    · exact h2 ▸ zero_mem _
    · have h3 (y : ℝ) : ‖(s : ℂ) - y‖ = |s - y| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hT.frame_eq s (fun i => h3 _ ▸ (hfar h2).1 i) (by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using (hfar h2).2)]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hfF s fun i hi => h2 (by
        simp [hS, hf0 s fun h => h.2 i (congrArg _ hi)])))
  · simp only [hS]
    rw [hb₀ (hδδ.trans hz), hb₁ (le_trans (by gcongr) hz'), one_smul, one_smul]
  · have h2 : z - x 0 ≠ 0 := sub_ne_zero.2 hz0
    have hfz := (hfs hz hz0).1.differentiableWithinAt (by simp)
    have hd := hd₁.differentiable (by simp) z
    have hc := (contDiff_cut hR).differentiable (by simp)
    have e1 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) T.2 S z =
        dbarOperator (Fin.elim0 : Fin 0 → ℝ) B S z := by
      rw [dbarOperator_apply _ _ hz, dbarOperator_apply _ _ hz]
      by_cases h3 : S z = 0
      · rw [h3, map_zero, map_zero]
      · rw [hT.potential_eq z hz (hfar h3).1 (hfar h3).2]
    have e2 := dbarOperator_cut (B := B) hz ((hd₀ hz0).differentiableAt (by simp))
      (hd.differentiableWithinAt.smul hfz)
    have e3 := dbarOperator_cut (B := B) hz hd hfz
    have e4 : conjDeriv (fun w : ℂ => cut R (ν * w)) z = ν * conjDeriv (cut R) (ν * z) := by
      have := conjDeriv_comp (hc _) ((hasFDerivAt_id z).const_mul (ν : ℂ))
      rwa [Complex.conj_ofReal] at this
    have e5 : conjDeriv (fun w : ℂ => cut R (lam 0 * invert (w - x 0))) z =
        ((starRingEnd ℂ) (z - x 0) ^ 2)⁻¹ *
          (lam 0 * conjDeriv (cut R) (lam 0 * invert (z - x 0))) := by
      have := conjDeriv_comp (c := lam 0 * ((z - x 0) ^ 2)⁻¹) (hc _)
        ((((hasFDerivAt_invert h2).comp z ((hasFDerivAt_id z).sub_const (x 0 : ℂ))).const_mul
          (lam 0 : ℂ)).congr_fderiv (by ext; simp [mul_assoc]))
      refine this.trans ?_
      rw [map_mul, Complex.conj_ofReal, map_inv₀, map_pow, mul_assoc, mul_left_comm]
      rfl
    have e6 : cut R (lam 0 * invert (z - x 0)) • cut R (ν * z) • ∑ j, c j • ψ j z =
        ∑ j, c j • ψ j z := by
      by_cases h3 : η₀ * ‖z‖ < 1 ∧ η₀ < ‖z - x 0‖
      · rw [hb₀ (hδη.trans h3.2.le), hb₁ (le_trans (by gcongr) h3.1.le), one_smul, one_smul]
      · rw [not_and_or, not_lt, not_lt] at h3
        rw [Finset.sum_eq_zero fun j _ => by rw [hψ j z (h3.imp_right (⟨0, ·⟩)), smul_zero],
          smul_zero, smul_zero]
    refine e1.trans (e2.trans ?_)
    change _ • dbarOperator _ B (fun w => cut R (ν * w) • f w) z + _ • cut R (ν * z) • f z =
      c₀ • ((starRingEnd ℂ) (z - x 0) ^ 2)⁻¹ • (lam 0 * conjDeriv (cut R)
        (lam 0 * invert (z - x 0))) • c₀⁻¹ • f (x 0 + invert (invert (z - x 0))) +
          c₁ • (ν * conjDeriv (cut R) (ν * z)) • c₁⁻¹ • f z + _
    rw [e3, (hfs hz hz0).2, smul_add, e6, invert_invert h2, add_sub_cancel, ← e4, smul_comm c₁,
      smul_inv_smul₀ hc₁, smul_comm c₀, smul_comm c₀, smul_inv_smul₀ hc₀, smul_smul, ← e5]
    rcases le_total δ' ‖z - x 0‖ with h3 | h3
    · rw [conjDeriv_eq_zero (γ := fun w : ℂ => cut R (lam 0 * invert (w - x 0)))
        (fun _ => cut_mem R _) (.inr (hb₀ h3)), hb₀ h3, one_smul, zero_smul, zero_smul, add_zero,
        zero_add, add_comm]
    · have h4 : ‖z‖ ≤ 1 + |x 0| := by
        have h5 := norm_add_le (z - x 0) (x 0)
        rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h5
        nlinarith [abs_nonneg (x 0)]
      have h5 : δ' * ‖z‖ ≤ 1 := (by gcongr : _ ≤ δ' * (1 + |x 0|)).trans hδx
      rw [conjDeriv_eq_zero (γ := fun w : ℂ => cut R (ν * w)) (fun _ => cut_mem R _)
        (.inr (hb₁ h5)), hb₁ h5, one_smul, zero_smul, smul_zero, add_zero, add_zero, add_comm]

end KnotContact

end
