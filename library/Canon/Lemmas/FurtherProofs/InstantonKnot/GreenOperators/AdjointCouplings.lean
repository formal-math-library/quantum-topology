/-
The adjoints of coupled operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledOperators

/-!
# Adjoint coupled operators

The adjoint of a coupled operator is a coupled operator. We bound the values of its second equation.

## Main results

* `FurtherProofs.InstantonKnot.inner_coupledOperator`: the adjoint of a coupled operator.
* `FurtherProofs.InstantonKnot.norm_greenOperator_adjoint_le`: the values of the second equation.
-/

open ContinuousLinearMap FloerAnalysis MeasureTheory
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R₁ : PathOperator H₁}
  {R₂ : PathOperator H₂} {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂} {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁}
  {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂} {κ : ℝ}

/-- The adjoint of a sum of two Green operators. -/
theorem adjoint_greenSum (R₁ : PathOperator H₁) (R₂ : PathOperator H₂) :
    adjoint (greenSum R₁ R₂) = greenSum (adjoint R₁) (adjoint R₂) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  rw [inner_eq_add_inner_lpProd, inner_eq_add_inner_lpProd, lpProd_greenSum, lpProd_greenSum]
  exact congrArg₂ (· + ·) (adjoint_inner_left R₁ _ _) (adjoint_inner_left R₂ _ _)

/-- The adjoint equation of an operator `1 + b R`. -/
theorem inner_greenOperator_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (R : PathOperator H) (b : ℝ →ᵇ H →L[ℝ] H) (f g : SquarePaths H) :
    ⟪greenOperator R b f, adjoint R g⟫ = ⟪R f, greenOperator (adjoint R) (adjointTerm b) g⟫ := by
  change ⟪f + fibreMul volume 2 b (R f), adjoint R g⟫ =
    ⟪R f, g + fibreMul volume 2 (adjointTerm b) (adjoint R g)⟫
  rw [inner_add_left, inner_add_right, adjoint_inner_right R, ← adjoint_fibreMul,
    adjoint_inner_right (fibreMul volume 2 b)]

/-- **The adjoint of a coupled operator** is a coupled operator. -/
theorem inner_coupledOperator (f g : SquarePaths (WithLp 2 (H₁ × H₂))) :
    ⟪coupledOperator R₁ R₂ N N' b₁ b₂ κ f, adjoint (greenSum R₁ (adjoint R₂)) g⟫ =
      ⟪greenSum R₁ (adjoint R₂) f, coupledOperator (adjoint R₁) (adjoint R₂) (-N') (-N)
        (adjointTerm b₁) (adjointTerm b₂) κ g⟫ := by
  obtain ⟨f, rfl⟩ := (lpProd H₁ H₂ volume).symm.surjective f
  obtain ⟨g, rfl⟩ := (lpProd H₁ H₂ volume).symm.surjective g
  rw [adjoint_greenSum, inner_eq_add_inner_lpProd, inner_eq_add_inner_lpProd, lpProd_greenSum,
    lpProd_greenSum, ← Prod.mk.eta (p := f), ← Prod.mk.eta (p := g), lpProd_coupledOperator,
    lpProd_coupledOperator, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  have h1 := inner_greenOperator_adjoint R₁ b₁ f.1 g.1
  have h2 := inner_greenOperator_adjoint (adjoint R₂) (adjointTerm b₂) f.2 g.2
  have h3 := adjoint_inner_left N' (adjoint R₁ g.1) (adjoint R₂ f.2)
  have h4 := adjoint_inner_right N (R₁ f.1) (adjoint (adjoint R₂) g.2)
  change ⟪_ - _, adjoint R₁ g.1⟫ + ⟪_ + _, adjoint (adjoint R₂) g.2⟫ =
    ⟪R₁ f.1, _ - _⟫ + ⟪adjoint R₂ f.2, _ + _⟫
  rw [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right, h1, h2, map_neg, neg_apply,
    neg_apply, smul_neg, smul_neg, inner_neg_right, inner_neg_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, h3, h4]
  ring

/-- **The values of the second equation** of a coupled operator. -/
theorem norm_greenOperator_adjoint_le {K K' : ℝ} (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hN : ∀ f, ‖N (R₁ f)‖ ≤ K * (‖R₁ f‖ + ‖greenOperator R₁ b₁ f‖)) (hN' : ‖N'‖ ≤ K')
    (f : SquarePaths H₁) (g : SquarePaths H₂) :
    ‖greenOperator (adjoint R₂) (adjointTerm b₂) g‖ ≤ (1 + κ * K) * (1 + κ * K') *
      (‖R₁ f‖ + ‖adjoint R₂ g‖ + ‖greenOperator R₁ b₁ f - κ • adjoint N' (adjoint R₂ g)‖ +
        ‖greenOperator (adjoint R₂) (adjointTerm b₂) g + κ • N (R₁ f)‖) := by
  have hK' : 0 ≤ K' := (norm_nonneg _).trans hN'
  have h1 : ‖greenOperator R₁ b₁ f‖ ≤
      ‖greenOperator R₁ b₁ f - κ • adjoint N' (adjoint R₂ g)‖ + κ * (K' * ‖adjoint R₂ g‖) := by
    refine (norm_le_norm_sub_add _ (κ • adjoint N' (adjoint R₂ g))).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_of_nonneg hκ]
    gcongr
    exact (adjoint N').le_of_opNorm_le (by rwa [LinearIsometryEquiv.norm_map]) _
  have h2 : ‖greenOperator (adjoint R₂) (adjointTerm b₂) g‖ ≤
      ‖greenOperator (adjoint R₂) (adjointTerm b₂) g + κ • N (R₁ f)‖ +
        κ * (K * (‖R₁ f‖ + ‖greenOperator R₁ b₁ f‖)) := by
    refine (norm_le_add_norm_add _ (κ • N (R₁ f))).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_of_nonneg hκ]
    gcongr
    exact hN f
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ hK)
  have h4 : 0 ≤ κ * K := by positivity
  have h5 : 0 ≤ κ * K' := by positivity
  have h6 : 0 ≤ κ * K * (κ * K') := by positivity
  have n1 := norm_nonneg (R₁ f)
  have n2 := norm_nonneg (adjoint R₂ g)
  have n3 := norm_nonneg (greenOperator R₁ b₁ f - κ • adjoint N' (adjoint R₂ g))
  have n4 := norm_nonneg (greenOperator (adjoint R₂) (adjointTerm b₂) g + κ • N (R₁ f))
  generalize ‖greenOperator R₁ b₁ f - κ • adjoint N' (adjoint R₂ g)‖ = t₁ at *
  generalize ‖greenOperator (adjoint R₂) (adjointTerm b₂) g + κ • N (R₁ f)‖ = t₂ at *
  generalize ‖greenOperator (adjoint R₂) (adjointTerm b₂) g‖ = t₃ at *
  generalize ‖greenOperator R₁ b₁ f‖ = t₄ at *
  generalize ‖R₁ f‖ = x at *
  generalize ‖adjoint R₂ g‖ = y at *
  have := mul_nonneg h4 n1
  have := mul_nonneg h4 n2
  have := mul_nonneg h4 n3
  have := mul_nonneg h4 n4
  have := mul_nonneg h5 n1
  have := mul_nonneg h5 n2
  have := mul_nonneg h5 n3
  have := mul_nonneg h5 n4
  have := mul_nonneg h6 n1
  have := mul_nonneg h6 n2
  have := mul_nonneg h6 n3
  have := mul_nonneg h6 n4
  linarith

end FurtherProofs.InstantonKnot
