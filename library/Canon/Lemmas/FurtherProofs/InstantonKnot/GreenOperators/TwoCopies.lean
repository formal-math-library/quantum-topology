/-
Two coupled operators over a line, beside each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointCouplings

/-!
# Two coupled operators beside each other

A path in the sum of two pairs of Hilbert spaces consists of four paths. We give the values of two
coupled operators, which stand beside each other, on these paths.

## Main definition

* `FurtherProofs.InstantonKnot.lpPairs H₁ H₂ H₃ H₄`: the four components of a path.

## Main results

* `FurtherProofs.InstantonKnot.lpPairs_greenSum`,
  `FurtherProofs.InstantonKnot.lpPairs_coupledOperator`: the values of the operators.
* `FurtherProofs.InstantonKnot.dense_lpPairs`: paths whose components are in dense sets.
-/

open ContinuousLinearMap FloerAnalysis MeasureTheory
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Paths

variable (H₁ H₂ H₃ H₄ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [NormedAddCommGroup H₃]
  [InnerProductSpace ℝ H₃] [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄]

/-- The four components of a path in the sum of two pairs of Hilbert spaces. -/
def lpPairs : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄))) ≃L[ℝ]
    (SquarePaths H₁ × SquarePaths H₂) × SquarePaths H₃ × SquarePaths H₄ :=
  (lpProd (WithLp 2 (H₁ × H₂)) (WithLp 2 (H₃ × H₄)) volume).trans
    ((lpProd H₁ H₂ volume).prodCongr (lpProd H₃ H₄ volume))

variable {H₁ H₂ H₃ H₄}

/-- Products of paths. -/
theorem inner_lpPairs (f g : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))) :
    ⟪f, g⟫ = ⟪(lpPairs H₁ H₂ H₃ H₄ f).1.1, (lpPairs H₁ H₂ H₃ H₄ g).1.1⟫ +
      ⟪(lpPairs H₁ H₂ H₃ H₄ f).1.2, (lpPairs H₁ H₂ H₃ H₄ g).1.2⟫ +
        (⟪(lpPairs H₁ H₂ H₃ H₄ f).2.1, (lpPairs H₁ H₂ H₃ H₄ g).2.1⟫ +
          ⟪(lpPairs H₁ H₂ H₃ H₄ f).2.2, (lpPairs H₁ H₂ H₃ H₄ g).2.2⟫) := by
  rw [inner_eq_add_inner_lpProd, inner_eq_add_inner_lpProd,
    inner_eq_add_inner_lpProd (H := H₃) (H' := H₄)]
  rfl

/-- The norm of a path. -/
theorem norm_sq_lpPairs (f : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))) :
    ‖f‖ ^ 2 = ‖(lpPairs H₁ H₂ H₃ H₄ f).1.1‖ ^ 2 + ‖(lpPairs H₁ H₂ H₃ H₄ f).1.2‖ ^ 2 +
      (‖(lpPairs H₁ H₂ H₃ H₄ f).2.1‖ ^ 2 + ‖(lpPairs H₁ H₂ H₃ H₄ f).2.2‖ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_lpPairs f f

/-- **Paths whose components are in dense sets** are dense. -/
theorem dense_lpPairs {D₁ : Set (SquarePaths H₁)} {D₂ : Set (SquarePaths H₂)}
    {D₃ : Set (SquarePaths H₃)} {D₄ : Set (SquarePaths H₄)} (h₁ : Dense D₁) (h₂ : Dense D₂)
    (h₃ : Dense D₃) (h₄ : Dense D₄) :
    Dense (lpPairs H₁ H₂ H₃ H₄ ⁻¹' ((D₁ ×ˢ D₂) ×ˢ D₃ ×ˢ D₄)) :=
  ((h₁.prod h₂).prod (h₃.prod h₄)).preimage (lpPairs H₁ H₂ H₃ H₄).toHomeomorph.isOpenMap

/-- The values of four operators beside each other. -/
theorem lpPairs_greenSum (R₁ : PathOperator H₁) (R₂ : PathOperator H₂) (R₃ : PathOperator H₃)
    (R₄ : PathOperator H₄)
    (f : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))) :
    lpPairs H₁ H₂ H₃ H₄ (greenSum (greenSum R₁ R₂) (greenSum R₃ R₄) f) =
      ((R₁ (lpPairs H₁ H₂ H₃ H₄ f).1.1, R₂ (lpPairs H₁ H₂ H₃ H₄ f).1.2),
        R₃ (lpPairs H₁ H₂ H₃ H₄ f).2.1, R₄ (lpPairs H₁ H₂ H₃ H₄ f).2.2) := by
  refine (congrArg ((lpProd H₁ H₂ volume).prodCongr (lpProd H₃ H₄ volume))
    (lpProd_greenSum (R := greenSum R₁ R₂) (R' := greenSum R₃ R₄) f)).trans ?_
  exact Prod.ext (lpProd_greenSum _) (lpProd_greenSum _)

end Paths

universe u v

variable {H₁ H₂ : Type u} {H₃ H₄ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃] [NormedAddCommGroup H₄]
  [InnerProductSpace ℝ H₄] [CompleteSpace H₄] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
  {R₃ : PathOperator H₃} {R₄ : PathOperator H₄} {N₁ N₁' : SquarePaths H₁ →L[ℝ] SquarePaths H₂}
  {N₃ N₃' : SquarePaths H₃ →L[ℝ] SquarePaths H₄} {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁} {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂}
  {b₃ : ℝ →ᵇ H₃ →L[ℝ] H₃} {b₄ : ℝ →ᵇ H₄ →L[ℝ] H₄} {κ : ℝ}

/-- **The values of two coupled operators** beside each other. -/
theorem lpPairs_coupledOperator
    (f : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))) :
    let p := lpPairs H₁ H₂ H₃ H₄ f
    lpPairs H₁ H₂ H₃ H₄ (greenSum (coupledOperator R₁ R₂ N₁ N₁' b₁ b₂ κ)
        (coupledOperator R₃ R₄ N₃ N₃' b₃ b₄ κ) f) =
      ((greenOperator R₁ b₁ p.1.1 - κ • adjoint N₁' (adjoint R₂ p.1.2),
          greenOperator (adjoint R₂) (adjointTerm b₂) p.1.2 + κ • N₁ (R₁ p.1.1)),
        greenOperator R₃ b₃ p.2.1 - κ • adjoint N₃' (adjoint R₄ p.2.2),
          greenOperator (adjoint R₄) (adjointTerm b₄) p.2.2 + κ • N₃ (R₃ p.2.1)) := by
  obtain ⟨f, rfl⟩ := (lpPairs H₁ H₂ H₃ H₄).symm.surjective f
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine (congrArg ((lpProd H₁ H₂ volume).prodCongr (lpProd H₃ H₄ volume))
    (lpProd_greenSum (R := coupledOperator R₁ R₂ N₁ N₁' b₁ b₂ κ)
      (R' := coupledOperator R₃ R₄ N₃ N₃' b₃ b₄ κ) _)).trans ?_
  have h1 : lpProd (WithLp 2 (H₁ × H₂)) (WithLp 2 (H₃ × H₄)) volume
      ((lpPairs H₁ H₂ H₃ H₄).symm f) =
        ((lpProd H₁ H₂ volume).symm (f.1.1, f.1.2), (lpProd H₃ H₄ volume).symm (f.2.1, f.2.2)) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  rw [h1]
  exact Prod.ext (lpProd_coupledOperator _ _) (lpProd_coupledOperator _ _)

end FurtherProofs.InstantonKnot
