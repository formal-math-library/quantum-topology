/-
Paths with exact velocities, in every dimension.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.CollapsedValue
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Path

/-!
# Paths with exact velocities

Also on a boundary of dimension zero, a finite set of points, every coefficient of `(ħ² Δ + Ω) ξ`
uses finitely many coefficients of `ξ`.  So a path of functionals whose velocities are values of
this operator changes by such a value.

## Main results

* `FurtherTheorems.BVBFVGluing.isFiniteLinear_masterOperator_of_all`
* `FurtherTheorems.BVBFVGluing.exists_primitive_of_hasDerivAt_of_all`
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N) (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The value after a collapse is finite linear in every dimension: a compact manifold of dimension
zero is finite. -/
theorem isFiniteLinear_collapsedValue_of_all (inA : Bool) (J : List ι) (q : ℕ)
    (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (rest : List (G.variables ι).Point) :
    IsFiniteLinear fun F => collapsedValue G oN inA J q σ F rest := by
  by_cases hn : n = 0
  swap
  · exact isFiniteLinear_collapsedValue G oN hn inA J q σ rest
  have := finite_of_dim_zero (N := N) hn
  have := Fintype.ofFinite N
  by_cases hJ : J ≠ []
  · by_cases hσ : σ ∈ sideForms n N (bif inA then G.aPart else G.aPartᶜ) q
    · simp only [collapsedValue, dif_pos hJ, dif_pos hσ]
      exact IsFiniteLinear.eval _
    · simp only [collapsedValue, dif_pos hJ, dif_neg hσ]
      exact IsFiniteLinear.zero
  · simp only [collapsedValue, dif_neg hJ, if_pos hn, finsum_eq_sum_of_fintype]
    exact IsFiniteLinear.sum _ fun y _ => (IsFiniteLinear.eval _).constMul _

variable [Fintype ι]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The operator of the master equation is finite linear** in every dimension. -/
theorem isFiniteLinear_masterOperator_of_all (l : List (G.variables ι).Point) :
    IsFiniteLinear fun F => masterOperator V G oN F l :=
  ((isFiniteLinear_residualLaplacian G l).constMul _).add
    ((isFiniteLinear_boundaryDeRhamOperator G l).add (IsFiniteLinear.mkSum (fun k => by
      unfold collapseTerm
      exact IsFiniteLinear.sum _ fun inA _ => IsFiniteLinear.sum _ fun A _ =>
        IsFiniteLinear.sum _ fun τ _ => IsFiniteLinear.sum _ fun P _ =>
          (isFiniteLinear_collapsedValue_of_all G oN _ _ _ _ _).constMul _)
      Finset.range fun K k => K - (k + 1)))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The side equations of a primitive are finite linear. -/
theorem isFiniteLinear_primitiveExpression_inr :
    ∀ o, IsFiniteLinear (primitiveExpression V G oN (.inr o))
  | .inl (_, _, ⟨_, _, _⟩) =>
      (IsFiniteLinear.eval _).sub ((IsFiniteLinear.eval _).add (IsFiniteLinear.eval _))
  | .inr (.inl (_, _, c, _)) => (IsFiniteLinear.eval _).sub ((IsFiniteLinear.eval _).realSMul c)
  | .inr (.inr (.inl (_, _, _, _))) => isFiniteLinear_eval_sub_constMul G _ _ _
  | .inr (.inr (.inr (.inl (_, _, (_, _, _, _), ⟨(_, _), _⟩)))) =>
      isFiniteLinear_eval_sub_constMul G _ _ _
  | .inr (.inr (.inr (.inr l))) => IsFiniteLinear.eval l.1

/-- **A path with exact velocities changes by an exact term** in every dimension, for the operator
of the master equation with a finite linear expression `R` added. -/
theorem exists_primitive_of_hasDerivAt_of_all
    {R : List (G.variables ι).Point → (List (G.variables ι).Point → StateRing) → StateRing}
    (hR : ∀ l, IsFiniteLinear (R l)) (w : List (G.variables ι).Point → ℕ → Finset ℤ)
    {ξ : ℝ → List (G.variables ι).Point → StateRing}
    (hξ : ∀ t, ξ t ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G (ξ t) ∧
      HasDegree (-1) (ξ t) ∧ HasWindow w (ξ t))
    {y : ℝ → List (G.variables ι).Point → StateRing}
    (hy : ∀ t l K e, HasDerivAt (fun s => seriesCoefficient K e (y s l))
      (seriesCoefficient K e (masterOperator V G oN (ξ t) l + R l (ξ t))) t) :
    ∃ ζ ∈ formalFunctionals (G.variables ι) StateRing,
      ∀ l, masterOperator V G oN ζ l + R l ζ = y 1 l - y 0 l := by
  let E : PrimitiveEquation (ι := ι) G → (List (G.variables ι).Point → StateRing) → StateRing :=
    Sum.elim (fun l F => masterOperator V G oN F l + R l F)
      fun o => primitiveExpression V G oN (.inr o)
  have hE : ∀ o, IsFiniteLinear (E o) := by
    rintro (l | o)
    exacts [(isFiniteLinear_masterOperator_of_all V G oN l).add (hR l),
      isFiniteLinear_primitiveExpression_inr V G oN o]
  obtain ⟨T, hT, hTx⟩ := exists_windowMap w hE
  let Y : ℝ → PrimitiveEquation (ι := ι) G × ℕ × ℤ → ℂ := fun t i =>
    seriesCoefficient i.2.1 i.2.2 (Sum.elim (y t) (fun _ => 0) i.1)
  obtain ⟨z, hz⟩ := sub_mem_range_of_hasDerivAt hT
    (x := fun t p => seriesCoefficient p.2.1 p.2.2 (ξ t p.1)) (y := Y) fun t i => by
      rw [hTx, ofWindow_seriesCoefficient (hξ t).2.2.2]
      rcases i with ⟨l | o, K, e⟩
      · exact hy t l K e
      · rw [show E (.inr o) (ξ t) = 0 from primitiveExpression_inr_eq_zero V G oN
          (hξ t).1 (hξ t).2.1 (hξ t).2.2.1 o]
        exact (hasDerivAt_const t _).congr_deriv (by simp [seriesCoefficient])
  have hζ : ∀ o, E o (ofWindow w z) =
      Sum.elim (y 1) (fun _ => 0) o - Sum.elim (y 0) (fun _ => 0) o :=
    fun o => ext_seriesCoefficient fun K e => by
      rw [← hTx z (o, K, e), hz, (isLinearMap_seriesCoefficient K e).map_sub]
      rfl
  obtain ⟨h₁, -⟩ := primitive_of_primitiveExpression_inr_eq_zero V G oN fun o => by
    simpa [E] using hζ (.inr o)
  exact ⟨ofWindow w z, h₁, fun l => hζ (.inl l)⟩

end FurtherTheorems.BVBFVGluing

end
