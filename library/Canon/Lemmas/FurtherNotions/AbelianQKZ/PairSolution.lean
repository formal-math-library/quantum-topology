/-
The canonical solutions of the abelian qKZ equation on two modules.
-/
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Asymptotics
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RMatrixSwap

/-!
# The abelian qKZ equation on two modules

The equation `f (s + 1) = R s * f s`, for the commutative R-matrix `R` of sign `σ`, has a right and
a left canonical solution: the inverse of the twist at `s - 1`, and the inverse of the twist of the
exchanged pair at `-s`.  They are asymptotic to `s ^ κ` and `(-s) ^ κ` in their zones, and their
quotient is the limit of the windows of the R-matrix.

## Main definitions

* `FurtherNotions.AbelianQKZ.rightSol`, `FurtherNotions.AbelianQKZ.leftSol`

## Main results

* `FurtherNotions.AbelianQKZ.eventually_rightSol_add_one`,
  `FurtherNotions.AbelianQKZ.eventually_leftSol_add_one`
* `FurtherNotions.AbelianQKZ.tendsto_rightSol`, `FurtherNotions.AbelianQKZ.tendsto_leftSol`
* `FurtherNotions.AbelianQKZ.eventually_rightSol_mul_windowLim`
-/

noncomputable section

open Filter Topology QuantumGroup QuantumGroup.GTL

namespace FurtherNotions.AbelianQKZ

universe u

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {R : Type*} [NormedRing R]
  [NormedAlgebra ℂ R] (π : RepPair C ħ R) (l : ℕ) (c : I → I → LaurentPolynomial ℤ)

/-- The right canonical solution: the inverse of the twist at `s - 1`. -/
def rightSol (σ : Bool) (s : ℂ) : π.cartan :=
  Ring.inverse (π.twistElt l c σ (s - 1))

/-- The left canonical solution: the inverse of the twist of the exchanged pair at `-s`. -/
def leftSol (σ : Bool) (s : ℂ) : π.cartan :=
  Ring.inverse (π.swapHom (π.swap.twistElt l c (!σ) (-s)))

variable {π l c} [FiniteDimensional ℂ R] {P : Bool → I → Finset ℂ} {K : ℕ} {σ : Bool}

/-- The right solution solves the equation. -/
theorem eventually_rightSol_add_one (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    ∀ᶠ s in codiscrete ℂ, IsUnit (rightSol π l c σ s) ∧
      rightSol π l c σ (s + 1) = π.rMatrix l c σ s * rightSol π l c σ s := by
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  filter_upwards [(tendsto_add_codiscrete (-1)).eventually (regStepSet_mem_codiscrete hω F)]
    with s hs
  rw [← sub_eq_add_neg] at hs
  have e := hF.regStepSolution_eq hω hs
  have hu := hF.isUnit_regStepSolution hω hs
  rw [RepPair.neg_inv_smul_stepLog] at e hu
  rw [sub_add_cancel] at e
  change π.twistElt l c σ (s - 1) = π.rMatrix l c σ s * π.twistElt l c σ s at e
  change IsUnit (π.twistElt l c σ (s - 1)) at hu
  have hu' : IsUnit (π.twistElt l c σ s) := isUnit_of_mul_isUnit_right (e ▸ hu)
  refine ⟨hu.ringInverse, ?_⟩
  rw [rightSol, rightSol, add_sub_cancel_right]
  refine hu.mul_right_cancel ?_
  rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one, e, mul_left_comm,
    Ring.inverse_mul_cancel _ hu', mul_one]

/-- The left solution is invertible off a discrete set. -/
theorem eventually_isUnit_leftSol (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hω : ∀ t : ℝ, t ≤ 0 → -stepShift ħ l σ ≠ t) :
    ∀ᶠ s in codiscrete ℂ, IsUnit (leftSol π l c σ s) := by
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (π := π.swap) (l := l) (c := c)
    (P := fun b => P (!b)) (fun b => h (!b)) (!σ)
  rw [← stepShift_not] at hω
  filter_upwards [tendsto_neg_codiscrete (regStepSet_mem_codiscrete hω F)] with s hs
  have hu := hF.isUnit_regStepSolution hω hs
  rw [RepPair.neg_inv_smul_stepLog] at hu
  exact (hu.map π.swapHom).ringInverse

/-- The quotient of the two solutions is the limit of the windows of the R-matrix. -/
theorem eventually_rightSol_mul_windowLim (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    ∀ᶠ s in codiscrete ℂ, rightSol π l c σ s * π.windowLim l c σ s = leftSol π l c σ s := by
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  filter_upwards [(tendsto_add_codiscrete (-1)).eventually (regStepSet_mem_codiscrete hω F)]
    with s hs
  rw [← sub_eq_add_neg] at hs
  have e := hF.regStepSolution_eq hω hs
  have hu := hF.isUnit_regStepSolution hω hs
  rw [RepPair.neg_inv_smul_stepLog] at e hu
  rw [sub_add_cancel] at e
  change π.twistElt l c σ (s - 1) = π.rMatrix l c σ s * π.twistElt l c σ s at e
  change IsUnit (π.twistElt l c σ (s - 1)) at hu
  rw [rightSol, leftSol, RepPair.windowLim, mul_comm (π.twistElt l c σ s), ← e, ← mul_assoc,
    Ring.inverse_mul_cancel _ hu, one_mul]

/-- A function into a commutative Banach algebra with values asymptotic to `exp (-log s • κ)` has
inverses asymptotic to `exp (log s • κ)`. -/
theorem tendsto_inverse_mul_exp {T : Type*} [NormedCommRing T] [NormedAlgebra ℂ T]
    [CompleteSpace T] {α : Type*} {f : Filter α} {g : α → T} {z : α → ℂ} {κ : T}
    (hg : Tendsto (fun x => g x * NormedSpace.exp (z x • κ)) f (𝓝 1)) :
    Tendsto (fun x => Ring.inverse (g x) * NormedSpace.exp (-(z x • κ))) f (𝓝 1) := by
  have hinv : ContinuousAt Ring.inverse (1 : T) := by
    simpa using NormedRing.inverse_continuousAt (1 : Tˣ)
  have := hinv.tendsto.comp hg
  rw [Ring.inverse_one] at this
  refine this.congr fun x => ?_
  have he : NormedSpace.exp (z x • κ) * NormedSpace.exp (-(z x • κ)) = 1 := by
    rw [← cexp_add, add_neg_cancel, NormedSpace.exp_zero]
  rw [Function.comp_apply, Ring.mul_inverse_rev, mul_comm]
  congr 1
  exact Ring.inverse_unit (⟨_, _, he, (mul_comm _ _).trans he⟩ : Tˣ)

/-- Continuous maps of commutative Banach algebras respect the exponential. -/
theorem map_cexp {S T : Type*} [NormedCommRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    [NormedCommRing T] [NormedAlgebra ℂ T] (φ : S →ₐ[ℂ] T) (hφ : Continuous φ) (x : S) :
    φ (NormedSpace.exp x) = NormedSpace.exp (φ x) := by
  let := NormedAlgebra.restrictScalars ℚ ℂ S
  let := NormedAlgebra.restrictScalars ℚ ℂ T
  exact NormedSpace.map_exp φ hφ x

/-- Moving by one does not change the asymptotics. -/
theorem tendsto_log_sub_one_sub_log {α : Type*} {f : Filter α} {s : α → ℂ}
    (hs : Tendsto (fun x => (s x).re) f atTop) :
    Tendsto (fun x => Complex.log (s x - 1) - Complex.log (s x)) f (𝓝 0) := by
  have h1 : Tendsto (fun x => (s x - 1)⁻¹) f (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => ((s x).re - 1)⁻¹) ?_
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) hs))
    filter_upwards [hs.eventually_gt_atTop 1] with x hx
    rw [norm_inv]
    exact inv_anti₀ (by linarith) ((by simp : (s x).re - 1 ≤ (s x - 1).re).trans
      (Complex.re_le_norm _))
  have h2 : Tendsto (fun x => -Complex.log (1 + (s x - 1)⁻¹)) f (𝓝 0) := by
    have h3 : Tendsto (fun x => 1 + (s x - 1)⁻¹) f (𝓝 1) := by simpa using h1.const_add 1
    simpa using (h3.clog (by simp)).neg
  refine h2.congr' ?_
  filter_upwards [hs.eventually_gt_atTop 1] with x hx
  have := log_add_one_eq (z := s x - 1) (by simpa using hx)
  rw [sub_add_cancel] at this
  rw [this]
  ring

/-- **The right solution in its zone** is analytic, invertible and asymptotic to `s ^ κ`. -/
theorem tendsto_rightSol (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) {α : Type*} {f : Filter α} {s : α → ℂ}
    (hs : Tendsto (fun x => (s x).re) f atTop)
    (hz : 0 ≤ (stepShift ħ l σ).re ∨ ∃ n : ℂ, (stepShift ħ l σ / n).re = 0 ∧ 0 < (n⁻¹).re ∧
      Tendsto (fun x => (s x / n).re) f atTop) :
    (∀ᶠ x in f, AnalyticAt ℂ (rightSol π l c σ) (s x) ∧ IsUnit (rightSol π l c σ (s x))) ∧
      Tendsto (fun x => rightSol π l c σ (s x) *
        NormedSpace.exp (-(Complex.log (s x) • π.stepResidue l c))) f (𝓝 1) := by
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  obtain ⟨hreg, hlim⟩ := tendsto_regStepSolution_mul_exp hF hω (s := fun x => s x - 1)
    (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right f (-1) hs)
    (hz.imp_right fun ⟨n, h0, h1, h2⟩ => ⟨n, h0, h1,
      (tendsto_atTop_add_const_right f (-(n⁻¹).re) h2).congr fun x => by
        rw [sub_div, Complex.sub_re, one_div, sub_eq_add_neg]⟩)
  rw [RepPair.neg_inv_smul_stepLog] at hlim
  constructor
  · refine hreg.mono fun x hx => ?_
    have ha := hF.analyticAt_regStepSolution hω hx
    have hu := hF.isUnit_regStepSolution hω hx
    rw [RepPair.neg_inv_smul_stepLog] at ha hu
    refine ⟨?_, hu.ringInverse⟩
    obtain ⟨u, hu⟩ := hu
    exact (analyticAt_inverse (𝕜 := ℂ) u).comp_of_eq
      (ha.comp_of_eq (f := fun v : ℂ => v - 1) (by fun_prop) rfl) hu.symm
  · have h1 := tendsto_inverse_mul_exp hlim
    have h2 : Tendsto (fun x => NormedSpace.exp
        ((Complex.log (s x - 1) - Complex.log (s x)) • π.stepResidue l c)) f (𝓝 1) := by
      have := (tendsto_log_sub_one_sub_log hs).smul_const (π.stepResidue l c)
      rw [zero_smul] at this
      simpa [NormedSpace.exp_zero, Function.comp_def] using (continuous_cexp.tendsto _).comp this
    have h3 := h1.mul h2
    rw [mul_one] at h3
    refine h3.congr fun x => ?_
    rw [mul_assoc, ← cexp_add]
    congr 2
    module

variable [DecidableEq I]

/-- **The left solution in its zone** is analytic, invertible and asymptotic to `(-s) ^ κ`. -/
theorem tendsto_leftSol (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (hc : C.IsTCartanInverse l c)
    (hω : ∀ t : ℝ, t ≤ 0 → -stepShift ħ l σ ≠ t) {α : Type*} {f : Filter α} {s : α → ℂ}
    (hs : Tendsto (fun x => (-s x).re) f atTop)
    (hz : (stepShift ħ l σ).re ≤ 0 ∨ ∃ n : ℂ, (stepShift ħ l σ / n).re = 0 ∧ 0 < (n⁻¹).re ∧
      Tendsto (fun x => (-s x / n).re) f atTop) :
    (∀ᶠ x in f, AnalyticAt ℂ (leftSol π l c σ) (s x) ∧ IsUnit (leftSol π l c σ (s x))) ∧
      Tendsto (fun x => leftSol π l c σ (s x) *
        NormedSpace.exp (-(Complex.log (-s x) • π.stepResidue l c))) f (𝓝 1) := by
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (π := π.swap) (l := l) (c := c)
    (P := fun b => P (!b)) (fun b => h (!b)) (!σ)
  rw [← stepShift_not] at hω
  obtain ⟨hreg, hlim⟩ := tendsto_regStepSolution_mul_exp hF hω (s := fun x => -s x) hs
    (by simpa [stepShift_not, neg_div] using hz)
  rw [RepPair.neg_inv_smul_stepLog] at hlim
  set Φ : π.swap.cartan →L[ℂ] π.cartan :=
    ⟨π.swapHom.toLinearMap, RepPair.continuous_algHom (π := π.swap) π.swapHom⟩
  constructor
  · refine hreg.mono fun x hx => ?_
    have ha := hF.analyticAt_regStepSolution hω hx
    have hu := hF.isUnit_regStepSolution hω hx
    rw [RepPair.neg_inv_smul_stepLog] at ha hu
    replace hu := hu.map π.swapHom
    refine ⟨?_, hu.ringInverse⟩
    obtain ⟨u, hu⟩ := hu
    exact (analyticAt_inverse (𝕜 := ℂ) u).comp_of_eq ((Φ.analyticAt _).comp_of_eq
      (ha.comp_of_eq (f := fun v : ℂ => -v) (by fun_prop) rfl) rfl) hu.symm
  · refine tendsto_inverse_mul_exp ?_
    have := (Φ.continuous.tendsto 1).comp hlim
    rw [show Φ 1 = 1 from map_one π.swapHom] at this
    refine this.congr fun x => ?_
    have e := map_cexp π.swapHom (RepPair.continuous_algHom (π := π.swap) π.swapHom)
      (Complex.log (-s x) • π.swap.stepResidue l c)
    rw [map_smul, RepPair.swapHom_stepResidue hc] at e
    exact (map_mul π.swapHom _ _).trans (congrArg _ e)

/-- The left solution solves the equation. -/
theorem eventually_leftSol_add_one (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hc : C.IsTCartanInverse l c) (hω : (stepShift ħ l σ).im ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, leftSol π l c σ (s + 1) = π.rMatrix l c σ s * leftSol π l c σ s := by
  have hω' := ne_ofReal_of_im_ne_zero hω
  have h1 := eventually_rightSol_mul_windowLim (l := l) (c := c) h hω'
  filter_upwards [h1, (tendsto_add_codiscrete 1).eventually h1,
    eventually_rightSol_add_one (l := l) (c := c) h hω',
    RepPair.eventually_windowLim_add_one h hc hω] with s h1 h2 h3 h4
  rw [← h1, ← h2, h3.2, h4, mul_assoc]

end FurtherNotions.AbelianQKZ

end
