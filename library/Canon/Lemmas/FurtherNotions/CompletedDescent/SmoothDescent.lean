/-
Quantum observables satisfy descent for Weiss covers in differentiable cochain complexes.
-/
import Canon.Lemmas.FurtherNotions.CompletedDescent.DifferentiableValues
import Canon.Lemmas.FurtherNotions.CompletedDescent.FamilyDescent
import Canon.Lemmas.FurtherNotions.CompletedDescent.FormsAndFiltration
import Canon.Lemmas.FurtherNotions.CompletedDescent.SmoothFamilies

/-!
# Descent for quantum observables in differentiable complexes

The quantum observables satisfy descent for Weiss covers on the smooth maps from every manifold:
for the maps with support in a compact set this is descent for families, and a partition of unity
gives it for all.

## Main results

* `FurtherNotions.PrefactorizationAlgebra.satisfiesDifferentiableWeissDescent_quantumObservables`:
  descent in differentiable cochain complexes.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace BVTheory BVTheory.QuantisationOf FurtherTheory.QuantumObservables

noncomputable section

universe u

namespace FurtherNotions.PrefactorizationAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle}
  {I : QuantisationOf G S₀}
  {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G}

/-- **The quantum observables satisfy descent for Weiss covers in differentiable cochain
complexes.** -/
theorem satisfiesDifferentiableWeissDescent_quantumObservables
    (hF : F.IsAlgebraOfElements e (fun (U : Opens M) p => {O | I.IsObservable U p O.family})
      (QuantumSeries.one G) mul d)
    (hd : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
      I.IsObservableDifferential O.family (d O).family)
    (hI : T.IsClassicalInteraction S₀)
    (hmul : ∀ U U' : Opens M, Disjoint U U' → ∀ p q (O : QuantumSeries G),
      I.IsObservable U p O.family → ∀ O' : QuantumSeries G, I.IsObservable U' q O'.family →
        I.IsObservableProduct O.family O'.family (mul O O').family)
    (hP : HasDifferentiableValues F fun U p =>
      {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)}) :
    SatisfiesDifferentiableWeissDescent F
      (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0})
      fun U p => {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)} := by
  have hS := isCompleteFiltration_quantumObservables hF hd hmul
  refine ⟨⟨hP, isDifferentiableFiltration_of_forms hS
    (isConvenientOn_step_quantumObservables hF hd hmul hI) fun U p φ hφ =>
      exists_forall_eq_zero_quantumObservables hF U p hφ⟩, fun d N _ _ _ _ _ U ι V hV k => ?_⟩
  let (U : Opens M) (p : ℤ) : Module ℝ ((F.obj U).X p) :=
    Module.compHom ((F.obj U).X p) (algebraMap ℝ (PowerSeries ℝ))
  have (U : Opens M) (p : ℤ) : IsScalarTower ℝ (PowerSeries ℝ) ((F.obj U).X p) :=
    .of_algebraMap_smul fun _ _ => rfl
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) N
  exact isQuasiIsoOn_smooth (fun _ => hP.map_smul) hS hP.eq_zero hV.1 k fun K hK =>
    isQuasiIsoOn_families_quantumObservables hF hd hI hmul (FamilyClass.isStable_smooth hK) hV k

end FurtherNotions.PrefactorizationAlgebra
