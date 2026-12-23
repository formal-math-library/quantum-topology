/-
Regular instantons stay regular for small changes of the perturbation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.FiniteFamily

/-!
# Regular instantons stay regular

Let all instantons of a perturbation of the Chern-Simons function whose energy is at most a given
number be regular.  Then this is also true after small multiples of directions are added to the
perturbation.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsRegular.eventually_isRegularWith_empty`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [IsNearlyDouble I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  [ConnectedSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}

/-- **Regular instantons stay regular**, up to a given energy, for small multiples of directions. -/
theorem IsRegular.eventually_isRegularWith_empty (hE : finrank ℝ E = 3) (hS : S.IsRegular)
    {ι : Type*} [Fintype ι] {R : ι → SliceTerm F} (hR : ∀ j, S.IsDirection (R j)) {e : ℝ}
    (h : ∀ A, S.IsInstanton A → ∫ t, F.sliceEnergy A t ≤ e → S.IsRegularWith ∅ A) :
    ∀ᶠ c in 𝓝 (0 : ι → ℝ), ∀ A, (S + combination R c).IsInstanton A →
      ∫ t, F.sliceEnergy A t ≤ e → (S + combination R c).IsRegularWith ∅ A :=
  hS.eventually_forall_isRegularWith hE finite_empty (fun _ => False.elim) hR
    (fun A hA he => h A hA he.le) h

end FurtherProofs.Orbifold.SliceTerm
