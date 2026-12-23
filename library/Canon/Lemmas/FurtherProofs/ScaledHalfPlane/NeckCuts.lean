/-
A partition of unity with small slopes about points that are far from each other.
-/
import Canon.Lemmas.Analysis.LogCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cut-off functions of long necks

About finitely many points `x i` there are annuli with a large modulus, the necks.  A partition of
unity that varies only in the necks has slopes that are small compared with the inverse of the
distance to `x i`.

## Main definitions

* `ScaledHalfPlane.neckSet Λ x ρ k`: the part outside all necks, or inside one, with the necks.
* `ScaledHalfPlane.IsNeckCut Λ x ρ k δ β`: functions with support there that vary slowly.

## Main results

* `ScaledHalfPlane.exists_neckCuts`: the partition of unity.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace ScaledHalfPlane

/-- The function `φ` is a cut-off function of the disc of radius `r` about `x`, with the slope
`δ`. -/
private structure IsDiscCut (e : ℝ) (x : ℂ) (r δ : ℝ) (φ : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  mem_Icc : ∀ z, φ z ∈ Icc (0 : ℝ) 1
  eq_one : ∀ z, ‖z - x‖ ≤ e * r → φ z = 1
  eq_zero : ∀ z, r ≤ ‖z - x‖ → φ z = 0
  slope : ∀ z, ‖z - x‖ * ‖fderiv ℝ φ z‖ ≤ δ

private theorem exists_discCut {δ : ℝ} (hδ : 0 < δ) : ∃ e : ℝ, 0 < e ∧ e < 1 ∧
    ∀ (x : ℂ) (r : ℝ), 0 < r → ∃ φ, IsDiscCut e x r δ φ := by
  obtain ⟨e, w, he, he1, hw, hw01, hw1, hw0, hw'⟩ := exists_logCutoff hδ one_pos
  refine ⟨e, he, he1, fun x r hr => ⟨fun z => w (r⁻¹ * ‖z - x‖),
    contDiff_iff_contDiffAt.2 fun z => ?_, fun z => hw01 _, fun z hz => hw1 _ ?_,
    fun z hz => hw0 _ ?_, fun z => ?_⟩⟩
  · by_cases hz : z = x
    · have h : Tendsto (fun y => r⁻¹ * ‖y - x‖) (𝓝 z) (𝓝 0) := by
        have h : ContinuousAt (fun y => r⁻¹ * ‖y - x‖) z := by fun_prop
        simpa [hz] using h.tendsto
      exact contDiffAt_const.congr_of_eventuallyEq
        ((h.eventually (gt_mem_nhds he)).mono fun y hy => hw1 _ hy.le)
    · exact hw.contDiffAt.comp z (contDiffAt_const.mul
        ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hz)))
  · rw [inv_mul_le_iff₀ hr]
    linarith
  · rwa [le_inv_mul_iff₀ hr, mul_one]
  · by_cases hz : z = x
    · simpa [hz] using hδ.le
    · have h₁ : HasFDerivAt (fun y => ‖y - x‖) (fderiv ℝ (fun y => ‖y - x‖) z) z :=
        (((contDiffAt_id (𝕜 := ℝ) (n := 1)).sub contDiffAt_const).norm ℝ
          (sub_ne_zero.2 hz)).differentiableAt (by simp) |>.hasFDerivAt
      have h₂ := ((hw.differentiable (by simp)) (r⁻¹ * ‖z - x‖)).hasDerivAt.comp_hasFDerivAt z
        (h₁.const_mul r⁻¹)
      have h₃ : ‖fderiv ℝ (fun y => ‖y - x‖) z‖ ≤ 1 := by
        simpa using norm_fderiv_le_of_lipschitz ℝ (C := 1) (x₀ := z)
          (by simpa only [dist_eq_norm] using LipschitzWith.dist_left x)
      have h₄ := hw' (r⁻¹ * ‖z - x‖) (by positivity)
      have h₅ : fderiv ℝ (fun z => w (r⁻¹ * ‖z - x‖)) z = _ := h₂.fderiv
      rw [h₅, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      calc _ = r⁻¹ * ‖z - x‖ * |deriv w (r⁻¹ * ‖z - x‖)| * ‖fderiv ℝ (fun y => ‖y - x‖) z‖ := by
            ring
        _ ≤ r⁻¹ * ‖z - x‖ * |deriv w (r⁻¹ * ‖z - x‖)| * 1 := by gcongr
        _ = |r⁻¹ * ‖z - x‖ * deriv w (r⁻¹ * ‖z - x‖)| := by
          rw [mul_one, abs_mul (r⁻¹ * ‖z - x‖), abs_of_nonneg (a := r⁻¹ * ‖z - x‖) (by positivity)]
        _ ≤ δ := abs_le.2 ⟨h₄.1, h₄.2.trans hδ.le⟩

section Necks

variable {ι : Type*} {Λ : ℝ} {x ρ : ι → ℝ}

/-- The part of the plane outside all necks, or inside one of them, together with the necks. -/
def neckSet (Λ : ℝ) (x ρ : ι → ℝ) : Option ι → Set ℂ
  | none => {z | ∀ i, Real.exp (-Λ) * ρ i < ‖z - x i‖}
  | some i => {z | ‖z - x i‖ < Real.exp Λ * ρ i}

theorem isOpen_neckSet [Finite ι] (k : Option ι) : IsOpen (neckSet Λ x ρ k) := by
  cases k with
  | none =>
    simp only [neckSet, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop)
  | some i => exact isOpen_lt (by fun_prop) (by fun_prop)

/-- The function `β` has its support in one part of the plane, and varies slowly in the necks. -/
structure IsNeckCut (Λ : ℝ) (x ρ : ι → ℝ) (k : Option ι) (δ : ℝ) (β : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ β
  mem_Icc : ∀ z, β z ∈ Icc (0 : ℝ) 1
  tsupport_subset : tsupport β ⊆ neckSet Λ x ρ k
  slope : ∀ z, ∀ s : ℝ, 0 ≤ s → (∀ i, z ∈ neckSet Λ x ρ k → z ∈ neckSet Λ x ρ none →
    z ∈ neckSet Λ x ρ (some i) → s ≤ ‖z - x i‖) → s * ‖fderiv ℝ β z‖ ≤ δ

variable {e δ : ℝ} {r : ι → ℝ} {φ : ι → ℂ → ℝ}

/-- The inner parts are far from each other. -/
theorem le_norm_sub_of_necks (hx : ∀ i j, i ≠ j → Real.exp Λ * (ρ i + ρ j) ≤ |x i - x j|) {i j : ι}
    (hij : i ≠ j) {z : ℂ} (hz : ‖z - x i‖ ≤ Real.exp Λ * ρ i) : Real.exp Λ * ρ j ≤ ‖z - x j‖ := by
  have h₁ : |x i - x j| = ‖(x i : ℂ) - x j‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (x i : ℂ) z (x j)
  rw [norm_sub_rev (x i : ℂ) z] at h₂
  linarith [hx i j hij]

/-- Where the cut-off function of a disc varies is its neck. -/
private theorem IsDiscCut.mem_neckSet (hΛ : 0 < Λ) (hρ : ∀ i, 0 < ρ i)
    (hx : ∀ i j, i ≠ j → Real.exp Λ * (ρ i + ρ j) ≤ |x i - x j|) {i : ι}
    (hr : Real.exp (-Λ) * ρ i < e * r i ∧ r i < Real.exp Λ * ρ i)
    (hφ : IsDiscCut e (x i) (r i) δ (φ i)) {z : ℂ} (hz : fderiv ℝ (φ i) z ≠ 0) :
    z ∈ neckSet Λ x ρ none ∧ z ∈ neckSet Λ x ρ (some i) := by
  have hc : ContinuousAt (fun y : ℂ => ‖y - x i‖) z := by fun_prop
  have h₁ : e * r i ≤ ‖z - x i‖ := by
    by_contra! h
    have h' : φ i =ᶠ[𝓝 z] fun _ => 1 :=
      (hc.eventually_lt_const h).mono fun y hy => hφ.eq_one y hy.le
    exact hz (h'.fderiv_eq.trans (fderiv_const_apply _))
  have h₂ : ‖z - x i‖ ≤ r i := by
    by_contra! h
    have h' : φ i =ᶠ[𝓝 z] fun _ => 0 :=
      (hc.eventually_const_lt h).mono fun y hy => hφ.eq_zero y hy.le
    exact hz (h'.fderiv_eq.trans (fderiv_const_apply _))
  refine ⟨fun j => ?_, h₂.trans_lt hr.2⟩
  by_cases hij : i = j
  · exact hij ▸ hr.1.trans_le h₁
  · exact (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) (hρ j)).trans_le
      (le_norm_sub_of_necks hx hij (h₂.trans hr.2.le))

variable [Fintype ι]

private theorem sum_eq (hx : ∀ i j, i ≠ j → Real.exp Λ * (ρ i + ρ j) ≤ |x i - x j|)
    (hr : ∀ i, Real.exp (-Λ) * ρ i < e * r i ∧ r i < Real.exp Λ * ρ i)
    (hφ : ∀ i, IsDiscCut e (x i) (r i) δ (φ i)) {i : ι} {z : ℂ} (hz : φ i z ≠ 0) :
    ∑ j, φ j z = φ i z := by
  refine Fintype.sum_eq_single i fun j hj => (hφ j).eq_zero z ((hr j).2.le.trans
    (le_norm_sub_of_necks hx hj.symm ?_))
  by_contra! h
  exact hz ((hφ i).eq_zero z ((hr i).2.le.trans h.le))

/-- The cut-off functions of discs in the necks, and what is left outside. -/
private theorem isNeckCut (hΛ : 0 < Λ) (hρ : ∀ i, 0 < ρ i)
    (hx : ∀ i j, i ≠ j → Real.exp Λ * (ρ i + ρ j) ≤ |x i - x j|)
    (hr : ∀ i, Real.exp (-Λ) * ρ i < e * r i ∧ r i < Real.exp Λ * ρ i) (hδ : 0 ≤ δ)
    (hφ : ∀ i, IsDiscCut e (x i) (r i) δ (φ i)) (k : Option ι) :
    IsNeckCut Λ x ρ k ((Fintype.card ι + 1) * δ) (k.elim (fun z => 1 - ∑ i, φ i z) φ) := by
  have hs (i) (z : ℂ) (s : ℝ) (hs : 0 ≤ s) (h : z ∈ neckSet Λ x ρ none →
      z ∈ neckSet Λ x ρ (some i) → s ≤ ‖z - x i‖) : s * ‖fderiv ℝ (φ i) z‖ ≤ δ := by
    by_cases h0 : fderiv ℝ (φ i) z = 0
    · simpa [h0] using hδ
    · obtain ⟨h₁, h₂⟩ := (hφ i).mem_neckSet hΛ hρ hx (hr i) h0
      exact (mul_le_mul_of_nonneg_right (h h₁ h₂) (norm_nonneg _)).trans ((hφ i).slope z)
  cases k with
  | some i =>
    refine ⟨(hφ i).contDiff, (hφ i).mem_Icc, ?_, fun z s h0 h => ?_⟩
    · have h : tsupport (φ i) ⊆ {z | ‖z - x i‖ ≤ r i} := closure_minimal
        (fun z hz => not_lt.1 fun h => hz ((hφ i).eq_zero z h.le))
        (isClosed_le (by fun_prop) (by fun_prop))
      exact h.trans fun z hz => lt_of_le_of_lt hz (hr i).2
    · refine (hs i z s h0 fun h₁ h₂ => h i h₂ h₁ h₂).trans ?_
      nlinarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  | none =>
    refine ⟨contDiff_const.sub (ContDiff.sum fun i _ => (hφ i).contDiff), fun z => ?_, ?_,
      fun z s h0 h => ?_⟩
    · by_cases h : ∃ i, φ i z ≠ 0
      · obtain ⟨i, hi⟩ := h
        have := (hφ i).mem_Icc z
        simp only [Option.elim_none, sum_eq hx hr hφ hi]
        exact ⟨by linarith [this.2], by linarith [this.1]⟩
      · push Not at h
        simp [h]
    · have h : tsupport (fun z => 1 - ∑ i, φ i z) ⊆ {z | ∀ i, e * r i ≤ ‖z - x i‖} :=
        closure_minimal (fun z hz i => not_lt.1 fun h => hz (by
          have h1 := (hφ i).eq_one z h.le
          simp only [sum_eq hx hr hφ (i := i) (z := z) (by simp [h1]), h1, sub_self]))
          (by
            simp only [ofPred_forall]
            exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop))
      exact h.trans fun z hz i => (hr i).1.trans_le (hz i)
    · have h₁ : fderiv ℝ (fun z => 1 - ∑ i, φ i z) z = -∑ i, fderiv ℝ (φ i) z := by
        rw [fderiv_const_sub, fderiv_fun_sum fun i _ => (hφ i).contDiff.differentiable (by simp) z]
      simp only [Option.elim_none, h₁, norm_neg]
      calc _ ≤ s * ∑ i, ‖fderiv ℝ (φ i) z‖ := by gcongr; exact norm_sum_le _ _
        _ = ∑ i, s * ‖fderiv ℝ (φ i) z‖ := Finset.mul_sum ..
        _ ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ => hs i z s h0 fun h₁ h₂ => h i h₁ h₁ h₂
        _ = Fintype.card ι * δ := by simp
        _ ≤ (Fintype.card ι + 1) * δ := by gcongr; linarith

/-- **The partition of unity** of long necks. -/
theorem exists_neckCuts (ι : Type*) [Fintype ι] {δ : ℝ} (hδ : 0 < δ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ x ρ : ι → ℝ, (∀ i, 0 < ρ i) →
      (∀ i j, i ≠ j → Real.exp Λ * (ρ i + ρ j) ≤ |x i - x j|) →
      ∃ β β' : Option ι → ℂ → ℝ, (∀ k, IsNeckCut Λ x ρ k δ (β k)) ∧
        (∀ k, IsNeckCut Λ x ρ k δ (β' k)) ∧ (∀ k z, β k z ≠ 0 → β' k z = 1) ∧
        ∀ z, ∑ k, β k z = 1 := by
  obtain ⟨e, he, he1, hφ⟩ := exists_discCut (δ := δ / (Fintype.card ι + 1)) (by positivity)
  have hδ' : (Fintype.card ι + 1) * (δ / (Fintype.card ι + 1)) = δ := by field_simp
  have hΛ : 0 < Real.log (2 / e ^ 2) := Real.log_pos ((one_lt_div (by positivity)).2 (by nlinarith))
  refine ⟨Real.log (2 / e ^ 2), hΛ, fun x ρ hρ hx => ?_⟩
  have hexp : Real.exp (Real.log (2 / e ^ 2)) = 2 / e ^ 2 := Real.exp_log (by positivity)
  have hexp' : Real.exp (-Real.log (2 / e ^ 2)) = e ^ 2 / 2 := by
    rw [Real.exp_neg, hexp, inv_div]
  have hlevel (a : ℝ) (ha : e ^ 2 ≤ a) (ha1 : a ≤ 1) : ∃ φ : ι → ℂ → ℝ,
      (∀ i, IsDiscCut e (x i) (ρ i / a) (δ / (Fintype.card ι + 1)) (φ i)) ∧
      (∀ i z, φ i z ≠ 0 → ∑ j, φ j z = φ i z) ∧ ∀ k : Option ι,
        IsNeckCut (Real.log (2 / e ^ 2)) x ρ k δ (k.elim (fun z => 1 - ∑ i, φ i z) φ) := by
    have ha0 : 0 < a := (by positivity : 0 < e ^ 2).trans_le ha
    have hr (i) : Real.exp (-Real.log (2 / e ^ 2)) * ρ i < e * (ρ i / a) ∧
        ρ i / a < Real.exp (Real.log (2 / e ^ 2)) * ρ i := by
      rw [hexp, hexp', div_lt_iff₀ ha0]
      have h₁ : ρ i ≤ ρ i / a := le_div_self (hρ i).le ha0 ha1
      have h₂ : 0 < (e - e ^ 2 / 2) * ρ i := mul_pos (by nlinarith) (hρ i)
      have h₃ : 2 ≤ 2 / e ^ 2 * a := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      exact ⟨by linarith [mul_le_mul_of_nonneg_left h₁ he.le], by nlinarith [hρ i]⟩
    choose φ hφ' using fun i => hφ (x i) (ρ i / a) (div_pos (hρ i) ha0)
    exact ⟨φ, hφ', fun i z => sum_eq hx hr hφ',
      fun k => hδ' ▸ isNeckCut hΛ hρ hx hr (by positivity) hφ' k⟩
  obtain ⟨φ₁, hφ₁, -, hN₁⟩ := hlevel 1 (by nlinarith) le_rfl
  obtain ⟨φ₂, hφ₂, hs₂, hN₂⟩ := hlevel e (by nlinarith) he1.le
  obtain ⟨φ₃, hφ₃, -, hN₃⟩ := hlevel (e ^ 2) le_rfl (by nlinarith)
  refine ⟨fun k => k.elim (fun z => 1 - ∑ i, φ₂ i z) φ₂,
    fun k => k.elim (fun z => 1 - ∑ i, φ₁ i z) φ₃, hN₂, fun k => ?_, fun k z hz => ?_, fun z => ?_⟩
  · cases k with
    | none => exact hN₁ none
    | some i => exact hN₃ (some i)
  · cases k with
    | none =>
      have h (i) : φ₁ i z = 0 := by
        by_contra h
        have h₁ : ‖z - x i‖ ≤ e * (ρ i / e) := by
          rw [mul_div_cancel₀ _ he.ne']
          by_contra! h'
          exact h ((hφ₁ i).eq_zero z (by simpa using h'.le))
        have h₂ := (hφ₂ i).eq_one z h₁
        exact hz (by simp [hs₂ i z (by simp [h₂]), h₂])
      simp [h]
    | some i =>
      refine (hφ₃ i).eq_one z ?_
      by_contra! h
      exact hz ((hφ₂ i).eq_zero z (le_trans (by field_simp; rfl) h.le))
  · simp

end Necks

end ScaledHalfPlane

end
