/-
Products of sections with compact support with exponential weights over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Weight

/-!
# Exponential factors over orbifolds

Let `τ` be a smooth function with bounded derivatives on an orbifold.  On products of sections with
`exp (ε τ)` which are of class `L²_1` an operator of Dirac type, whose part of order zero commutes
with functions of `τ`, is the operator on the sections and a term of order zero.  The products with
sections with compact support are of class `L²_1`.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsExponent.isBoundedCutoff`: functions of `τ` with compact
  support are cut-offs.
* `FurtherProofs.Orbifold.MetricBundle.diracOperator_exp_smul`: operators on products.
* `FurtherProofs.Orbifold.MetricBundle.exists_isJet_exp_smul`: sections with compact support.
-/

open scoped ContDiff Topology
open MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {τ : X → ℝ}

/-- Functions with compact support of an exponent are cut-offs. -/
theorem MetricFrame.IsExponent.isBoundedCutoff (h : T.IsExponent τ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) : T.IsBoundedCutoff fun x => ψ (τ x) := by
  obtain ⟨B, hB⟩ := h.exists_bound
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hc
  obtain ⟨D, hD⟩ := (hψ.continuous_deriv (by simp)).bounded_above_of_compact_support hc.deriv
  refine ⟨hψ.comp_contMDiff h.contMDiff, max C (D * B), fun x =>
    ⟨(hC _).trans (le_max_left _ _), fun i => ?_⟩⟩
  rw [T.frameDeriv_fun_comp h.contMDiff (hψ.differentiable (by simp) _), abs_mul]
  exact (mul_le_mul (hD _) (hB x i) (abs_nonneg _) ((norm_nonneg _).trans (hD 0))).trans
    (le_max_right _ _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V}
  {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}

namespace MetricBundle

variable (hτ : T.IsExponent τ)
  (hB : ∀ {θ : ℝ → ℝ} (hθ : T.IsBoundedCutoff fun x => θ (τ x)) (f : Lp V 2 T.volume),
    B (lpSmul V hθ f) = lpSmul W hθ (B f)) (ε : ℝ)
include hB

/-- **Operators on products with exponential functions.** -/
theorem diracOperator_exp_smul {u : X → V} {J K : F.jets} (hK : F.IsJet K.1 u)
    (hJ : F.IsJet J.1 fun x => Real.exp (ε * τ x) • u x) :
    F.diracOperator γ B J - T.weightTerm γ (hτ.const_mul ε) (F.jetValue J) =ᵐ[T.volume]
      fun x => Real.exp (ε * τ x) • F.diracOperator γ B K x := by
  let ρ (k : ℕ) : ContDiffBump (0 : ℝ) := ⟨k + 1, k + 2, by positivity, by linarith⟩
  let θ (k : ℕ) (t : ℝ) : ℝ := Real.exp (ε * t) * ρ k t
  have hρ (k) := hτ.isBoundedCutoff (ρ k).contDiff (ρ k).hasCompactSupport
  have hθ (k) : T.IsBoundedCutoff fun x => θ k (τ x) := hτ.isBoundedCutoff
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul (ρ k).contDiff)
      (ρ k).hasCompactSupport.mul_left
  have h1 (k) : F.jetSmul (hρ k) J = F.jetSmul (hθ k) K := by
    have h := hJ.smulJet (hρ k)
    simp only [smul_smul, mul_comm (ρ k _)] at h
    exact Subtype.ext (h.eq (hK.smulJet (hθ k)))
  have h2 (k) := ((diracOperator_jetSmul (γ := γ) (hρ k) J (hB (hρ k) _)).symm.trans
    (congrArg (F.diracOperator γ B) (h1 k))).trans
      (diracOperator_jetSmul (γ := γ) (hθ k) K (hB (hθ k) _))
  filter_upwards [Lp.coeFn_sub (F.diracOperator γ B J)
      (T.weightTerm γ (hτ.const_mul ε) (F.jetValue J)),
    T.coeFn_weightTerm γ (hτ.const_mul ε) (F.jetValue J), hJ.fst_ae_eq, hK.fst_ae_eq,
    ae_all_iff.2 fun k => Lp.ext_iff.1 (h2 k),
    ae_all_iff.2 fun k => Lp.coeFn_add (lpSmul W (hρ k) (F.diracOperator γ B J))
      (T.lpSymbol γ (hρ k) (F.jetValue J)),
    ae_all_iff.2 fun k => Lp.coeFn_add (lpSmul W (hθ k) (F.diracOperator γ B K))
      (T.lpSymbol γ (hθ k) (F.jetValue K)),
    ae_all_iff.2 fun k => coeFn_lpSmul (hρ k) (F.diracOperator γ B J),
    ae_all_iff.2 fun k => coeFn_lpSmul (hθ k) (F.diracOperator γ B K),
    ae_all_iff.2 fun k => T.coeFn_lpSymbol (γ := γ) (hρ k) (F.jetValue J),
    ae_all_iff.2 fun k => T.coeFn_lpSymbol (γ := γ) (hθ k) (F.jetValue K)]
    with x e1 e2 eJ eK e4 e5 e6 e7 e8 e9 e10
  have eJ : F.jetValue J x = Real.exp (ε * τ x) • u x := eJ
  have eK : F.jetValue K x = u x := eK
  obtain ⟨k, hk⟩ := exists_nat_gt |τ x|
  have h3 : ρ k =ᶠ[𝓝 (τ x)] 1 := (ρ k).eventuallyEq_one_of_mem_ball
    (mem_ball_zero_iff.2 (hk.trans (lt_add_one _)))
  have h4 : θ k =ᶠ[𝓝 (τ x)] fun t => Real.exp (ε * t) := h3.mono fun t ht => by
    rw [show θ k t = Real.exp (ε * t) * ρ k t from rfl, ht, Pi.one_apply, mul_one]
  have h5 : HasDerivAt (θ k) (Real.exp (ε * τ x) * ε) (τ x) := by
    have h8 := ((hasDerivAt_id (τ x)).const_mul ε).exp
    rw [mul_one] at h8
    exact h8.congr_of_eventuallyEq h4
  have h6 : HasDerivAt (ρ k) 0 (τ x) := (hasDerivAt_const (τ x) (1 : ℝ)).congr_of_eventuallyEq h3
  have e := e4 k
  rw [e5, e6, Pi.add_apply, Pi.add_apply, e7, e8, e9, e10, h3.self_of_nhds, h4.self_of_nhds, eJ, eK,
    Pi.one_apply, one_smul] at e
  simp only [T.frameDeriv_fun_comp hτ.contMDiff h6.differentiableAt, h6.deriv, zero_mul, zero_smul,
    Finset.sum_const_zero, add_zero] at e
  rw [e1, Pi.sub_apply, e2, e, eJ, add_sub_assoc, ← Finset.sum_sub_distrib,
    Finset.sum_eq_zero fun i _ => ?_, add_zero]
  rw [T.frameDeriv_fun_comp hτ.contMDiff h5.differentiableAt, h5.deriv, hτ.frameDeriv_const_mul,
    map_smul, smul_smul, ← sub_smul]
  exact smul_eq_zero_of_left (by ring) _

/-- **Products of sections with compact support** with exponential functions. -/
theorem exists_isJet_exp_smul {u : X → V} {K : F.jets} (hK : F.IsJet K.1 u)
    (hc : HasCompactSupport u) : ∃ J : F.jets, F.IsJet J.1 (fun x => Real.exp (ε * τ x) • u x) ∧
      F.diracOperator γ B J - T.weightTerm γ (hτ.const_mul ε) (F.jetValue J) =ᵐ[T.volume]
        fun x => Real.exp (ε * τ x) • F.diracOperator γ B K x := by
  obtain ⟨m, hm⟩ := hc.isCompact.exists_bound_of_continuousOn hτ.contMDiff.continuous.continuousOn
  let ρ : ContDiffBump (0 : ℝ) := ⟨|m| + 1, |m| + 2, by positivity, by linarith⟩
  have hθ : T.IsBoundedCutoff fun x => Real.exp (ε * τ x) * ρ (τ x) := hτ.isBoundedCutoff
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul ρ.contDiff)
      ρ.hasCompactSupport.mul_left
  have h1 : (fun x => (Real.exp (ε * τ x) * ρ (τ x)) • u x) = fun x => Real.exp (ε * τ x) • u x :=
    funext fun x => by
      by_cases hx : x ∈ tsupport u
      · rw [ρ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ((hm x hx).trans
          ((le_abs_self m).trans (le_add_of_nonneg_right zero_le_one)))), mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero, smul_zero]
  have h2 : F.IsJet (F.jetSmul hθ K).1 fun x => Real.exp (ε * τ x) • u x := h1 ▸ hK.smulJet hθ
  exact ⟨_, h2, diracOperator_exp_smul hτ hB ε hK h2⟩

end MetricBundle

end FurtherProofs.Orbifold
