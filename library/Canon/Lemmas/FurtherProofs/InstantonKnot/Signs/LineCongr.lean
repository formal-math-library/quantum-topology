/-
Operators over a cylinder read through parallel maps.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Evolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOperators

/-!
# Operators over a cylinder and parallel maps

The bundle of an operator over a cylinder may be identified with the one which comes from the slice
by a parallel map.  Then the operator is an evolution operator.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_evolution_eq`: the evolution operator.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {β : Fin n → V →L[ℝ] V} {ρ : V' ≃L[ℝ] V} {σ : W ≃L[ℝ] V}

/-- **Operators over a cylinder** read through parallel maps. -/
theorem MetricBundle.exists_evolution_eq
    (hρ : IsParallel F' F.cylinder ρ.toContinuousLinearMap)
    (hρ' : IsParallel F.cylinder F' ρ.symm.toContinuousLinearMap)
    (h : ∀ i p, σ (γ i p) = cylinderSymbol β i (ρ p)) :
    ∃ Φ : F'.jets ≃L[ℝ] F.cylinder.jets,
      (∀ K u, F'.IsJet K.1 u → F.cylinder.IsJet (Φ K).1 fun p => ρ (u p)) ∧
      (∀ K, F.cylinder.jetValue (Φ K) = ρ.compLpL Ψ.frame.cylinder.volume 2 (F'.jetValue K)) ∧
      ∀ b K, F.evolution β b (Φ K) =
        σ.compLpL Ψ.frame.cylinder.volume 2 (F.lineOperator F' γ ρ σ.symm b K) := by
  have h0 := MetricBundle.IsJetField.exists_jetEquiv (F := F') (F' := F.cylinder)
    (Y := fun _ => ρ.toContinuousLinearMap) (Z := fun _ => ρ.symm.toContinuousLinearMap)
    (IsParallel.isJetField hρ) (IsParallel.isJetField hρ')
    (fun _ => ρ.symm_apply_apply) fun _ => ρ.apply_symm_apply
  obtain ⟨Φ, -, -, h1, -, h2⟩ := h0
  have h3 (K : F'.jets) : F.cylinder.jetValue (Φ K) =
      ρ.compLpL Ψ.frame.cylinder.volume 2 (F'.jetValue K) :=
    Lp.ext ((h2 K).trans (ρ.coeFn_compLpL _ _ _).symm)
  refine ⟨Φ, h1, h3, fun b K => ?_⟩
  have h4 : F.lineOperator F' γ ρ σ.symm b K = F'.diracOperator γ 0 K +
      σ.symm.compLpL Ψ.frame.cylinder.volume 2
        (F.sliceTerm b (ρ.compLpL Ψ.frame.cylinder.volume 2 (F'.jetValue K))) :=
    MetricBundle.diracOperator_eq_add K
  have h5 := IsParallel.compLpL_diracOperator (T := Ψ.frame.cylinder) (F := F')
    (F' := F.cylinder) (ρ := ρ.toContinuousLinearMap) (σ := σ.toContinuousLinearMap)
    (γ := γ) (γ' := cylinderSymbol β)
    (Φ := Φ.toContinuousLinearMap) hρ h h1 K
  have h6 (f : Lp V 2 Ψ.frame.cylinder.volume) :
      σ.compLpL Ψ.frame.cylinder.volume 2 (σ.symm.compLpL Ψ.frame.cylinder.volume 2 f) = f :=
    (σ.compLpL Ψ.frame.cylinder.volume 2).apply_symm_apply f
  refine Eq.symm ((congrArg _ h4).trans ((map_add (σ.compLpL Ψ.frame.cylinder.volume 2) _ _).trans
    (congrArg₂ (· + ·) h5 ((h6 _).trans (congrArg (F.sliceTerm b) (h3 K).symm)))))

end FurtherProofs.InstantonKnot
