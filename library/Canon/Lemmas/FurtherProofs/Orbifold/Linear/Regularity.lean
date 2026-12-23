/-
Regularity of weak solutions of systems of Dirac type over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Regularity
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Descent

/-!
# Regularity of weak solutions over orbifolds

A weak solution `f` of a system `∑ i, γ i (∇ i f) = h` of Dirac type with a parallel symbol, where
`f` and `h` are square integrable on compact sets, is of class `L²_1` on compact sets, since it is
so on the manifold.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsWeakSolution.exists_jet_smul`: the products with smooth
  functions with compact support.
-/

open scoped Manifold ContDiff ENNReal
open Set MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol ConvergesLocally)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]

/-- Square integrable sections are integrable on compact sets. -/
theorem MetricFrame.memLp_one_restrict {f : X → V}
    (hf : ∀ K : Set X, IsCompact K → MemLp f 2 (T.volume.restrict K)) (K : Set X)
    (hK : IsCompact K) : MemLp f 1 (T.volume.restrict K) :=
  (ConvergesLocally.of_two (F := fun _ => f) (fun L hL => .const (hf L hL)) K hK).2.1

/-- Sections which are square integrable on compact sets are measurable. -/
theorem MetricFrame.aestronglyMeasurable_of_isCompact {f : X → V}
    (hf : ∀ K : Set X, IsCompact K → MemLp f 2 (T.volume.restrict K)) :
    AEStronglyMeasurable f T.volume := by
  have : SecondCountableTopology X := secondCountableTopology_quotient I X
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  exact (locallyIntegrable_iff.2 fun K hK =>
    memLp_one_iff_integrable.1 (memLp_one_restrict hf K hK)).aestronglyMeasurable

variable [T2Space X] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V}
  {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {f : X → V} {h : X → W} {θ : X → ℝ}

/-- **Weak solutions of systems of Dirac type are of class `L²_1`** on compact sets. -/
theorem MetricBundle.IsWeakSolution.exists_jet_smul (hw : F'.IsWeakSolution γ f h)
    (hP : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    (hf : ∀ K : Set X, IsCompact K → MemLp f 2 (T.volume.restrict K))
    (hh : ∀ K : Set X, IsCompact K → MemLp h 2 (T.volume.restrict K))
    (hθ : IsSmoothFunction I θ) (hc : HasCompactSupport θ) :
    ∃ J : F.jets, F.jetValue J =ᵐ[T.volume] fun x => θ x • f x :=
  exists_jet_smul_of_cover (MetricFrame.aestronglyMeasurable_of_isCompact hf) (fun _ =>
    (hw.comp_proj (MetricFrame.memLp_one_restrict hf)
      (MetricFrame.memLp_one_restrict hh)).exists_jet_smul hP hγ
        (MetricFrame.memLp_comp_proj_of_isCompact one_le_two hf)
        (MetricFrame.memLp_comp_proj_of_isCompact one_le_two hh)) hθ hc

end FurtherProofs.Orbifold
