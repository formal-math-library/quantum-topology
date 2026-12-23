/-
Families of operators on slow paths over an orbifold which are moved to other families.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultTrajectories

/-!
# Moved families of operators

The operators along a trajectory over a closed three-orbifold are moved to complex linear operators
at another time.  The complex linear operators of one family can be moved to those of another one.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.dolbeaultTerm_eq`: the terms of order zero
  of the operators which are moved to `∂̄ + ∂̄*`.
* `FurtherProofs.Orbifold.SlowOperators.IsFamily.exists_isFamily_switch`: **moved families.**
-/

open Module UniformSpace
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction Manifold Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (IsPathOperator IsSlidingTerm IsSwitch diagonal_apply isBoundedTerm_id
  isSwitch_switchTime switchTime)

section Abstract

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {θ : EReal → ℝ} {k₁ k₂ : EReal → EReal → End ℝ S}
  {B₁ B₂ : C(EReal × EReal, Completion S →L[ℝ] Completion S)}

/-- Terms at the time `-∞` of the first variable. -/
private theorem exists_isSlidingTerm_bot (h : IsSlidingTerm hT k₁ B₁) :
    ∃ C, IsSlidingTerm hT (fun _ q => k₁ ⊥ q) C := by
  refine ⟨B₁.comp ⟨fun z => (⊥, z.2), by fun_prop⟩, fun p q => ?_, fun n =>
    (h.exists_norm_embed_le n).imp fun C hC _ q => hC ⊥ q⟩
  have h1 := h.isOrderZero ⊥ q
  simp only [EReal.add_bot] at h1
  refine (congrArg _ (BoundedContinuousFunction.ext fun t => ?_)).mp h1
  simp [diagonal_apply]

private theorem exists_isSlidingTerm_switch (h₁ : IsSlidingTerm hT k₁ B₁)
    (h₂ : IsSlidingTerm hT k₂ B₂) (hθ : IsSwitch θ) :
    ∃ C, IsSlidingTerm hT (fun p q => (1 - θ p) • k₁ ⊥ q + θ p • k₂ ⊥ q) C := by
  obtain ⟨_, h₁⟩ := exists_isSlidingTerm_bot h₁
  obtain ⟨_, h₂⟩ := exists_isSlidingTerm_bot h₂
  obtain ⟨_, h₁⟩ := h₁.exists_smul_comp isBoundedTerm_id isBoundedTerm_id (hθ.const_add_mul 1 (-1))
  obtain ⟨_, h₂⟩ := h₂.exists_smul_comp isBoundedTerm_id isBoundedTerm_id hθ
  refine ⟨_, (congrArg (IsSlidingTerm hT · _) (funext fun p => funext fun q => ?_)).mp (h₁.add h₂)⟩
  simp only [LinearMap.id_comp, LinearMap.comp_id]
  module

/-- The adjoint of a term which slides. -/
private theorem inner_eq {k k' : EReal → EReal → End ℝ S}
    {B : C(EReal × EReal, Completion S →L[ℝ] Completion S)} (h : IsSlidingTerm hT k B)
    (h' : ∀ p q (u : S), (B (p, q)).adjoint u = k' p q u) (p q : EReal) (u w : S) :
    ⟪k p q u, w⟫ = ⟪u, k' p q w⟫ := by
  rw [← Completion.inner_coe, ← h.apply_eq, ← ContinuousLinearMap.adjoint_inner_right, h',
    Completion.inner_coe]

private theorem inner_switch {k k' l l' : End ℝ S} (hk : ∀ u w, ⟪k u, w⟫ = ⟪u, k' w⟫)
    (hl : ∀ u w, ⟪l u, w⟫ = ⟪u, l' w⟫) (r s : ℝ) (u w : S) :
    ⟪(r • k + s • l) u, w⟫ = ⟪u, (r • k' + s • l') w⟫ := by
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hk, hl]

/-- The extension of an operator between two others. -/
private theorem eq_smul_add_smul {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {r : ℝ}
    {D G H H' : End ℝ S} {κ β γ : Completion S →L[ℝ] Completion S} (hH : H = H')
    (hκ : ∀ u : S, κ u = (((1 - r) • D + r • G - H) u : S)) (hβ : ∀ u : S, β u = (D u - H' u : S))
    (hγ : ∀ u : S, γ u = (G u - H' u : S)) : κ = (1 - r) • β + r • γ := by
  subst hH
  refine DFunLike.coe_injective (Completion.ext (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) fun u => ?_)
  rw [hκ, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, hβ, hγ, ← Completion.coe_smul,
    ← Completion.coe_smul, ← Completion.coe_add]
  refine congrArg _ ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  module

end Abstract

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {hv : v.IsSmooth} {X : Type*} [AddCommGroup X]
  [Module ℝ X] {𝒮 : SlowOperators hv X}
  {k₁ k₁' k₂ k₂' : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)}
  {K₁ K₂ : C(EReal × EReal, N.ZeroTerm)} {D₁ D₂ D : EReal → EReal → X → X}

/-- Operators which are moved from the early operators of one family to those of another one are a
family. -/
theorem SlowOperators.IsFamily.exists_isFamily_switch (h₁ : 𝒮.IsFamily k₁ k₁' K₁ D₁)
    (h₂ : 𝒮.IsFamily k₂ k₂' K₂ D₂)
    (hD : ∀ p q, IsPathOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)
      (fun t => (1 - switchTime (t + p)) • k₁ ⊥ (t + q) + switchTime (t + p) • k₂ ⊥ (t + q))
      𝒮.path (D p q)) : ∃ k' K, 𝒮.IsFamily
        (fun p q => (1 - switchTime p) • k₁ ⊥ q + switchTime p • k₂ ⊥ q) k' K D := by
  obtain ⟨K, hK⟩ := exists_isSlidingTerm_switch h₁.isSlidingTerm h₂.isSlidingTerm
    isSwitch_switchTime
  exact ⟨fun p q => (1 - switchTime p) • k₁' ⊥ q + switchTime p • k₂' ⊥ q, K, hK,
    hK.adjoint_apply fun p q => inner_switch (inner_eq h₁.isSlidingTerm h₁.adjoint_coe ⊥ q)
      (inner_eq h₂.isSlidingTerm h₂.adjoint_coe ⊥ q) _ _, hD⟩

variable {Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {h : N.term.IsTrajectory Y Z a} {K : C(EReal × EReal, N.ZeroTerm)}

/-- The term of order zero of a connection without a perturbation. -/
theorem SliceDatum.limitTerm_zero_coe (hY : N.bundle.IsConnection Y)
    (u : SmoothSection N.bundle.imaginaryPairs) : (0 : SliceTerm N.bundle).limitTerm hY u =
      ((N.bundle.hessian hY.1 u - N.bundle.isParallelSymbol_imaginaryPairs.operator u :
        SmoothSection N.bundle.imaginaryPairs) :
          Completion (SmoothSection N.bundle.imaginaryPairs)) :=
  (SliceTerm.limitTerm_coe _ _ u).trans (congrArg (fun w : SmoothSection N.bundle.imaginaryPairs =>
    ((w - N.bundle.isParallelSymbol_imaginaryPairs.operator u :
      SmoothSection N.bundle.imaginaryPairs) :
        Completion (SmoothSection N.bundle.imaginaryPairs))) (add_zero _))

/-- **The terms of order zero** of the operators which are moved to `∂̄ + ∂̄*`. -/
theorem SliceDatum.UnitForm.IsSmooth.dolbeaultTerm_eq
    (hK : IsSlidingTerm N.solvableOperator (hv.dolbeaultTerm h) K) (p q : EReal) :
    K (p, q) = (1 - switchTime p) • N.term.limitTerm (h.isConnection_withEnds q) +
      switchTime p •
        v.dolbeaultPart ((0 : SliceTerm N.bundle).limitTerm (h.isConnection_withEnds q)) :=
  eq_smul_add_smul (QuaternionBundle.hessian_eq_operator _) (hK.apply_eq p q)
    (N.term.limitTerm_coe _) (hv.dolbeaultPart_apply (D := N.bundle.hessian
      (h.isConnection_withEnds q).1) (SliceDatum.limitTerm_zero_coe _))

end FurtherProofs.Orbifold
