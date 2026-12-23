/-
Symmetric evolution operators over the cylinder of an orbifold which do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EvolutionFredholm
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.PathBound

/-!
# Symmetric evolution operators over the cylinder of an orbifold

Let `D` be an operator of Dirac type over a closed orbifold and `B` a bounded symmetric operator on
the square integrable sections.  The operator `d/dt + D + B` over the cylinder is an isomorphism if
`D + B` is bounded below.

## Main result

* `FurtherProofs.Orbifold.IsParallelSymbol.isInvertible_evolution_of_symmetric`
-/

open scoped BoundedContinuousFunction RealInnerProductSpace
open MeasureTheory UniformSpace Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (cylinderSymbol isDiracSymbol_cylinderSymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {β : Fin n → V →L[ℝ] V}

/-- The lower bound for a symmetric term which does not depend on the time. -/
private theorem mul_norm_jetValue_le_of_symmetric {D : End ℝ (SmoothSection F)}
    (hD' : D.IsSymmetric) {B : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫) {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ u : SmoothSection F,
      c * ‖u‖ ≤ ‖(D u : Completion (SmoothSection F)) + B u‖)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u)
    (hu : HasCompactSupport u) (hD : Continuous fun t => D (hJ.isSmooth.path t))
    {f : Lp V 2 T.cylinder.volume}
    (hf : F.sliceEquiv f =ᵐ[volume] fun t => ((hJ.isSmooth.cylinder_deriv_zero.path t +
      D (hJ.isSmooth.path t) : SmoothSection F) : Completion (SmoothSection F)) +
        B (hJ.isSmooth.path t)) : c * ‖F.cylinder.jetValue J‖ ≤ ‖f‖ := by
  have h1 := mul_integral_norm_sq_le_of_symmetric hD' hB hc h₀ hJ.isSmooth.hasDerivAt_path
    hJ.isSmooth.cylinder_deriv_zero.continuous_path hD (hJ.isSmooth.hasCompactSupport_path hu)
  have h2 := PropertyP.norm_sq_eq_integral (hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq)
  have h3 := PropertyP.norm_sq_eq_integral hf
  rw [F.sliceEquiv.norm_map] at h2 h3
  simp only [Completion.norm_coe] at h2
  refine (pow_le_pow_iff_left₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg f) two_ne_zero).1 ?_
  exact (mul_pow _ _ _).trans_le ((congrArg (c ^ 2 * ·) h2).trans_le (h1.trans_eq h3.symm))

/-- **Symmetric evolution operators which do not depend on the time** are isomorphisms if they are
bounded below. -/
theorem IsParallelSymbol.isInvertible_evolution_of_symmetric [Nonempty N]
    (h : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {B : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫) {c : ℝ} (hc : 0 < c) (h₀ : ∀ u : SmoothSection F,
      c * ‖u‖ ≤ ‖(h.operator u : Completion (SmoothSection F)) + B u‖) :
    (F.evolution β (.const ℝ B)).IsInvertible := by
  rw [evolution_eq]
  obtain ⟨K, hK⟩ := F.exists_isCurvatureBound_cylinder
  have hD := h.isSymmetric_operator hs
  have hB' : ContinuousLinearMap.adjoint B = B :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 hB).symm
  have h1 (J : F.cylinder.jets) (u : ℝ × N → V) (hJ : F.cylinder.IsJet J.1 u)
      (hu : HasCompactSupport u) : c * ‖F.cylinder.jetValue J‖ ≤
        ‖F.cylinder.diracOperator (cylinderSymbol β) (F.sliceTerm (.const ℝ B)) J‖ := by
    rw [MetricBundle.diracOperator_eq_add]
    exact mul_norm_jetValue_le_of_symmetric hD hB hc.le h₀ hJ hu
      (h.isSmooth_operator_path hJ.isSmooth).continuous_path
        (coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_diracOperator h hs hcl hJ))
  have h2 (J : F.cylinder.jets) (u : ℝ × N → V) (hJ : F.cylinder.IsJet J.1 u)
      (hu : HasCompactSupport u) : c * ‖F.cylinder.jetValue J‖ ≤
        ‖F.cylinder.formalAdjoint (cylinderSymbol β) (F.sliceTerm (.const ℝ B)) J‖ := by
    rw [← norm_neg (F.cylinder.formalAdjoint _ _ J), neg_formalAdjoint_eq]
    refine mul_norm_jetValue_le_of_symmetric (D := -h.operator)
      (B := -ContinuousLinearMap.adjoint B) (fun u v => ?_) (fun x y => ?_) hc.le (fun v => ?_) hJ
        hu (h.isSmooth_operator_path hJ.isSmooth).neg.continuous_path
          (coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_formalAdjoint h hs hJ))
    · rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hD]
    · rw [hB', neg_apply, neg_apply, inner_neg_left, inner_neg_right, hB]
    · rw [hB', LinearMap.neg_apply, neg_apply, Completion.coe_neg, ← neg_add, norm_neg]
      exact h₀ v
  exact MetricBundle.isInvertible_diracOperator (h.cylinder.isFredholm
    (isDiracSymbol_cylinderSymbol hs hcl) hK (isExhaustion_sqrt T) hK isLayered_sliceTerm (R := 0)
    (fun J u hJ hu _ => (le_inv_mul_iff₀ hc).2 (h1 J u hJ hu)) fun J u hJ hu _ =>
      (le_inv_mul_iff₀ hc).2 (h2 J u hJ hu)) hc h1 h2

end FurtherProofs.Orbifold
