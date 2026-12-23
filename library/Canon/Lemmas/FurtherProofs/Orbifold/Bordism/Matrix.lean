/-
The numbers of solutions on a bordism over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Datum
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Numbers
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SlicedFamily

/-!
# Matrices of bordisms over orbifolds

The solutions on a four-orbifold with given generators as limits are counted with coherent signs.
For regular data on a bordism these numbers are its matrix.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.limits x y`: generators as limits at the ends.
* `FurtherProofs.Orbifold.Bordism.entries`: the numbers of solutions for all limits.
* `FurtherProofs.Orbifold.Bordism.IsCoherent r r' P o`: coherent signs.
* `FurtherProofs.Orbifold.Bordism.IsCount X r r' c`: the entries of `c` are the numbers of
  solutions on the bordism `X`.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- The generators `x` and `y` as limits at the ends. -/
def limits (x : ∀ i, (N i).Generator) (y : ∀ k, (N' k).Generator) :
    ∀ e, (slice N N' e).CriticalClass
  | .inl i => x i
  | .inr k => y k

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (slice N N') (endSign ι κ)} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

/-- The numbers of the solutions with parameters in `U`, for all limits. -/
def entries {P : Family F Λ} (o : ∀ x, P.Signs (W.withLimits x)) (Q : Problem F.theory Λ Φ)
    (U : Set Λ) : Entries N N' := fun x y =>
  Q.number {z | z.2 ∈ W.withLimits (limits x y) ∧ z.1 ∈ U} (o (limits x y)).sgn

/-- The signs of the linearised equations on a bordism are coherent with those on the cylinders of
the ends.  The incoming ends have the order `r`, the outgoing ones the order `r'`. -/
def IsCoherent (r : ι → ℕ) (r' : κ → ℕ) (P : Family F Λ) (o : ∀ x, P.Signs (W.withLimits x)) :
    Prop :=
  W.IsCoherent (Sum.elim r r') (fun e => (Sum.elim N N' e).degree)
    (fun e => (Sum.elim N N' e).signs) P o

/-- The entries of `c` are the numbers of solutions on the bordism `X` for regular data. -/
def IsCount (X : Bordism N N') (r : ι → ℕ) (r' : κ → ℕ) (c : Entries N N') : Prop :=
  Injective r ∧ Injective r' ∧ ∃ (m : X.Model) (P : Family m.bundle Unit)
    (o : ∀ x, P.Signs (m.ends.withLimits x)), P.metric () = 1 ∧
      (∃ R > 0, P.IsSlicedAfter m.ends 0 R) ∧ P.IsRegularOver m.ends (fun _ _ => ()) univ 0 ∧
        IsCoherent r r' P o ∧ c = entries o (P.problem fun _ _ => ()) univ

end FurtherProofs.Orbifold.Bordism
