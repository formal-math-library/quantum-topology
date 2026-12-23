/-
Green operators as inverses of densely defined operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticInverse

/-!
# Inverses of densely defined operators

The Green operators of static operators over a line are injective, and their ranges are dense.  The
same is true for direct sums and for adjoints.

## Main definition

* `FurtherProofs.InstantonKnot.IsInverse R`: the operator `R` is injective with a dense range.

## Main results

* `FurtherProofs.InstantonKnot.isInverse_timeGreen`: Green operators of static operators.
* `FurtherProofs.InstantonKnot.IsInverse.sum`, `FurtherProofs.InstantonKnot.IsInverse.adjoint`:
  direct sums and adjoints.
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace InnerProduct
open Set Filter MeasureTheory WithLp
open ContinuousLinearMap (adjoint)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The operator `R` is the inverse of a densely defined operator. -/
structure IsInverse (R : PathOperator H) : Prop where
  injective : Function.Injective R
  denseRange : DenseRange R

private theorem eq_zero_of_dense {S : Set (SquarePaths H)} (hS : Dense S) {f : SquarePaths H}
    (h : ∀ x ∈ S, ⟪f, x⟫ = 0) : f = 0 :=
  inner_self_eq_zero.1 (hS.induction (P := fun x => ⟪f, x⟫ = 0) h
    (isClosed_eq (by fun_prop) continuous_const) f)

/-- The static operators which are injective are so on paths. -/
private theorem eq_zero_of_compLpL {G : H →L[ℝ] H} (hi : Function.Injective G) {f : SquarePaths H}
    (hf : G.compLpL 2 volume f = 0) : f = 0 := by
  refine Lp.ext ?_
  have h2 := G.coeFn_compLpL (p := 2) f
  rw [hf] at h2
  filter_upwards [h2, Lp.coeFn_zero H 2 (volume : Measure ℝ)] with t h3 h4
  rw [h4] at h3 ⊢
  exact hi (h3.symm.trans (map_zero G).symm)

/-- The range of an operator is dense if only zero is orthogonal to it. -/
private theorem denseRange_of_orthogonal [CompleteSpace H] {R : PathOperator H}
    (h : ∀ f, (∀ y, ⟪f, R y⟫ = 0) → f = 0) : DenseRange R := by
  have h1 : R.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    exact fun f hf => h f fun y => (Submodule.mem_orthogonal' _ f).1 hf _ ⟨y, rfl⟩
  intro x
  have h2 : x ∈ R.range.topologicalClosure := h1 ▸ Submodule.mem_top
  exact h2

variable [CompleteSpace H]

/-- Paths with derivatives are dense. -/
private theorem dense_timeGraph : Dense {x : SquarePaths H | ∃ x', IsTimeDeriv x x'} := by
  refine (denseRange_staticMap (H := H) (G := 0) fun x y => by simp).mono ?_
  rintro _ ⟨p, rfl⟩
  have h1 : (0 : H →L[ℝ] H).compLpL 2 (volume : Measure ℝ) = 0 := by
    simpa using ContinuousLinearMap.add_compLpL (p := 2) (μ := (volume : Measure ℝ))
      (0 : H →L[ℝ] H) 0
  refine ⟨p.1.2, ?_⟩
  rw [staticMap_apply, h1, zero_apply, add_zero]
  exact p.2

/-- **Green operators of static operators.** -/
theorem isInverse_timeGreen {G : H →L[ℝ] H} (hG : G.toLinearMap.IsSymmetric)
    (hi : Function.Injective G) : IsInverse (timeGreen G) where
  injective := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    rw [timeGreen_apply hG] at hy
    refine eq_zero_of_dense dense_timeGraph fun z ⟨z', hz⟩ => ?_
    have h1 : ⟪y, z⟫ = ⟪staticInverse G y, z⟫ - ⟪staticInverse G y, G.compLpL 2 volume z'⟫ := by
      refine induction_staticMap hG (P := fun y => ⟪y, z⟫ = ⟪staticInverse G y, z⟫ -
        ⟪staticInverse G y, G.compLpL 2 volume z'⟫) (isClosed_eq (by fun_prop) (by fun_prop))
          (fun x x' hx => ?_) y
      have h2 := IsTimeDeriv.inner_add hx (hz.compLpL G)
      rw [hx.staticInverse_eq hG, inner_add_left, inner_compLpL hG]
      linarith
    rw [h1, eq_zero_of_compLpL hi hy, inner_zero_left, inner_zero_left, sub_zero]
  denseRange := denseRange_of_orthogonal fun f hf => eq_zero_of_compLpL hi <|
    eq_zero_of_dense dense_timeGraph fun z ⟨z', hz⟩ => by
      rw [inner_compLpL hG, ← (hz.compLpL G).timeGreen_eq hG (y := z) rfl]
      exact hf _

namespace IsInverse

variable {R : PathOperator H} (h : IsInverse R)

include h

/-- **Adjoints.** -/
theorem adjoint : IsInverse (adjoint R) where
  injective := (injective_iff_map_eq_zero _).2 fun f hf => by
    refine eq_zero_of_dense h.denseRange fun _ ⟨y, hy⟩ => ?_
    rw [← hy, ← ContinuousLinearMap.adjoint_inner_left, hf, inner_zero_left]
  denseRange := denseRange_of_orthogonal fun f hf => h.injective <| by
    rw [map_zero]
    exact inner_self_eq_zero.1 ((ContinuousLinearMap.adjoint_inner_right R f (R f)).symm.trans
      (hf (R f)))

omit [CompleteSpace H] in
/-- **Direct sums.** -/
theorem sum {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {R' : PathOperator H'}
    (h' : IsInverse R') : IsInverse (greenSum R R') where
  injective := (lpProd H H' volume).symm.injective.comp
    ((h.injective.prodMap h'.injective).comp (lpProd H H' volume).injective)
  denseRange := (lpProd H H' volume).symm.surjective.denseRange.comp
    ((h.denseRange.prodMap h'.denseRange).comp (lpProd H H' volume).surjective.denseRange
      (R.prodMap R').continuous) (lpProd H H' volume).symm.continuous

end IsInverse

end FurtherProofs.InstantonKnot
