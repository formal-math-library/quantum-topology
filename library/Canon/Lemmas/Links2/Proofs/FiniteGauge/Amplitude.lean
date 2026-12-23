/-
The amplitudes and the Dijkgraaf–Witten invariants of the proofs in dimension three are those of
the official definitions.
-/
import Canon.Lemmas.FiniteGauge.AmplitudeExists
import Canon.Lemmas.GroupCohomology.Cocycle

/-!
# Amplitudes in Dijkgraaf–Witten theory: the two versions agree

The official notions `FiniteGauge.IsAmplitude` and `FiniteGauge.IsDijkgraafWittenInvariant` hold
in every dimension and take a cocycle as a function of tuples of group elements.  The proofs in
dimension three take a function `α` of three group elements, with notions of their own.  For
every such `3`-cocycle `α` the two versions agree, with `α` read as a function of triples.

## Main results

* `Published2.Links.FiniteGauge.stateEquiv`: the state spaces are the same.
* `Published2.Links.FiniteGauge.isAmplitude₃_iff`: the amplitudes are the same.
* `Published2.Links.FiniteGauge.isAmplitude_iff_eq_amplitude`: the amplitude chosen in the proofs
  is the one linear map that is an amplitude in the official sense.
* `Published2.Links.FiniteGauge.isDijkgraafWittenInvariant₃_iff`: the Dijkgraaf–Witten
  invariants are the same.
-/

open AlgebraicTopology BordismB FiniteGauge groupCohomology
open scoped Manifold

noncomputable section

namespace Published2.Links.FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {S S' : ClosedOrientedManifold 2}

/-- The states of a closed oriented surface in the official sense, for a `3`-cocycle `α` read as
a function of triples, are the states of the proofs for `α` itself. -/
def stateEquiv [Finite G] (hα : IsMulCocycle₃B α) (S : ClosedOrientedManifold 2) :
    StateSpace (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf S ≃ₗ[ℂ]
      StateSpace₃ α hα S :=
  StateSpace.equivThree hα.isMulCocycleOf S

/-- The identification of the two state spaces changes no value of a state. -/
@[simp]
theorem stateEquiv_apply [Finite G] (hα : IsMulCocycle₃B α)
    (f : StateSpace (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf S)
    (τ : PathTransport S.carrier G) (y : singularChain S.carrier 2) :
    stateEquiv hα S f τ y = f τ y :=
  rfl

/-- **The amplitudes agree.**  For every `3`-cocycle `α` of a finite group, a linear map between
the state spaces of two surfaces is the amplitude of a bordism in the sense of the proofs exactly
when it is its amplitude in the official sense, with the state spaces identified. -/
theorem isAmplitude₃_iff [Finite G] (hα : IsMulCocycle₃B α) (W : BordismB S S')
    (Ψ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S') :
    IsAmplitude₃ α hα W Ψ ↔
      IsAmplitude (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf W
        ((stateEquiv hα S').symm.toLinearMap ∘ₗ Ψ ∘ₗ (stateEquiv hα S).toLinearMap) :=
  isAmplitude_three_iff_symm (hα := hα.isMulCocycleOf) W Ψ

/-- **The chosen amplitude is the official one.**  For every `3`-cocycle `α` of a finite group, a
linear map between the official state spaces of two surfaces is the amplitude of a bordism
exactly when it is the map `FiniteGauge.amplitude` of the proofs, with the state spaces
identified. -/
theorem isAmplitude_iff_eq_amplitude [Finite G] (hα : IsMulCocycle₃B α) (W : BordismB S S')
    (Φ : StateSpace (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf S →ₗ[ℂ]
      StateSpace (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf S') :
    IsAmplitude (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf W Φ ↔
      Φ = (stateEquiv hα S').symm.toLinearMap ∘ₗ amplitude α hα W ∘ₗ
        (stateEquiv hα S).toLinearMap := by
  constructor
  · intro h
    have h' : (stateEquiv hα S').toLinearMap ∘ₗ Φ ∘ₗ (stateEquiv hα S).symm.toLinearMap =
        amplitude α hα W :=
      IsAmplitude₃.eq_amplitude ((isAmplitude_iff_isAmplitude_three W Φ).1 h)
    rw [← h']
    refine LinearMap.ext fun f => ?_
    simp
  · rintro rfl
    exact (isAmplitude₃_iff hα W _).1 (isAmplitude_amplitude W)

/-- **The Dijkgraaf–Witten invariants agree.**  For every group `G` and every `3`-cocycle `α`, a
number is the invariant of a closed oriented `3`-manifold in the sense of the proofs exactly when
it is its invariant in the official sense, with `α` read as a function of triples. -/
theorem isDijkgraafWittenInvariant₃_iff (hα : IsMulCocycle₃B α) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (o : Manifold.Orientation I M) (z : ℂ) :
    IsDijkgraafWittenInvariant₃ α hα o z ↔
      IsDijkgraafWittenInvariant (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf
        o z :=
  (isDijkgraafWittenInvariant_iff_three (hα := hα.isMulCocycleOf) o z).symm

end Published2.Links.FiniteGauge
