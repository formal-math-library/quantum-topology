/-
Operators on paths of pairs, in isomorphic spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ValueMaps

/-!
# Pairs in isomorphic spaces

Two isomorphisms of Hilbert spaces act on pairs. They carry direct sums of Green operators and
operators on pairs along.

## Main definition

* `FurtherProofs.InstantonKnot.pairEquiv A B`: the isomorphisms `A` and `B` on pairs.

## Main results

* `FurtherProofs.InstantonKnot.operatorEquiv_greenSum`: direct sums of Green operators.
* `FurtherProofs.InstantonKnot.arrowCongr_blockTerm`: operators on pairs.
-/

open MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H₁ H₂ H₃ H₄ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [NormedAddCommGroup H₃]
  [InnerProductSpace ℝ H₃] [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄]

/-- Pairs in isomorphic spaces. -/
def pairEquiv (A : H₁ ≃L[ℝ] H₃) (B : H₂ ≃L[ℝ] H₄) : WithLp 2 (H₁ × H₂) ≃L[ℝ] WithLp 2 (H₃ × H₄) :=
  ((prodContinuousLinearEquiv 2 ℝ H₁ H₂).trans (A.prodCongr B)).trans
    (prodContinuousLinearEquiv 2 ℝ H₃ H₄).symm

private theorem lpProd_pairEquiv (A : H₁ ≃L[ℝ] H₃) (B : H₂ ≃L[ℝ] H₄)
    (f : SquarePaths (WithLp 2 (H₁ × H₂))) : lpProd H₃ H₄ volume (pathEquiv (pairEquiv A B) f) =
      (pathEquiv A).prodCongr (pathEquiv B) (lpProd H₁ H₂ volume f) := by
  have h1 : fstL 2 ℝ H₃ H₄ ∘L (pairEquiv A B).toContinuousLinearMap =
      A.toContinuousLinearMap ∘L fstL 2 ℝ H₁ H₂ := rfl
  have h2 : sndL 2 ℝ H₃ H₄ ∘L (pairEquiv A B).toContinuousLinearMap =
      B.toContinuousLinearMap ∘L sndL 2 ℝ H₁ H₂ := rfl
  refine Prod.ext ((compLpL_compLpL _ _ f).trans ?_) ((compLpL_compLpL _ _ f).trans ?_)
  · rw [h1, ← compLpL_compLpL]
    rfl
  · rw [h2, ← compLpL_compLpL]
    rfl

/-- **Direct sums of Green operators** are carried along. -/
theorem operatorEquiv_greenSum (A : H₁ ≃L[ℝ] H₃) (B : H₂ ≃L[ℝ] H₄) (R : PathOperator H₁)
    (R' : PathOperator H₂) : operatorEquiv (pairEquiv A B) (greenSum R R') =
      greenSum (operatorEquiv A R) (operatorEquiv B R') := by
  refine ContinuousLinearMap.ext fun f => (lpProd H₃ H₄ volume).injective ?_
  obtain ⟨f, rfl⟩ := (pathEquiv (pairEquiv A B)).surjective f
  rw [operatorEquiv_apply_pathEquiv, lpProd_pairEquiv, lpProd_greenSum, lpProd_greenSum,
    lpProd_pairEquiv]
  exact Prod.ext (operatorEquiv_apply_pathEquiv A _).symm (operatorEquiv_apply_pathEquiv B _).symm

/-- Direct sums of Green operators are continuous in their summands. -/
theorem continuous_greenSum {X : Type*} [TopologicalSpace X] {R : X → PathOperator H₁}
    {R' : X → PathOperator H₂} (h : Continuous R) (h' : Continuous R') :
    Continuous fun x => greenSum (R x) (R' x) :=
  continuous_const.clm_comp ((h.prod_mapL ℝ h').clm_comp continuous_const)

variable {H₅ H₆ H₇ H₈ : Type*} [NormedAddCommGroup H₅] [InnerProductSpace ℝ H₅]
  [NormedAddCommGroup H₆] [InnerProductSpace ℝ H₆] [NormedAddCommGroup H₇]
  [InnerProductSpace ℝ H₇] [NormedAddCommGroup H₈] [InnerProductSpace ℝ H₈]

/-- **Operators on pairs** are carried along. -/
theorem arrowCongr_blockTerm (A : H₁ ≃L[ℝ] H₃) (B : H₂ ≃L[ℝ] H₄) (A' : H₅ ≃L[ℝ] H₇)
    (B' : H₆ ≃L[ℝ] H₈) (a : H₁ →L[ℝ] H₅) (b : H₂ →L[ℝ] H₅) (c : H₁ →L[ℝ] H₆) (d : H₂ →L[ℝ] H₆) :
    (pairEquiv A B).arrowCongr (pairEquiv A' B') (blockTerm a b c d) =
      blockTerm (A.arrowCongr A' a) (B.arrowCongr A' b) (A.arrowCongr B' c) (B.arrowCongr B' d) :=
  ContinuousLinearMap.ext fun _ => ofLp_injective 2 (Prod.ext (map_add A' _ _) (map_add B' _ _))

end FurtherProofs.InstantonKnot
