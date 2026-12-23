/-
Parities of the linearised equations over a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Fields

/-!
# Parities over orbifolds

An operator becomes invertible after further unknowns and equations are added.  How many there are
modulo two depends on the limits only.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasParity W P e`: the parity is `e`.
-/

open scoped Manifold ContDiff
open MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm corner)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- An invertible operator which extends the linearised equation at a connection with the limits
`x` has `e x` further unknowns and equations, modulo two. -/
def QuaternionBundle.Ends.HasParity [I.Boundaryless] [J.Boundaryless] (W : F.Ends N ε)
    (P : Family F Λ) (e : (∀ k, (N k).CriticalClass) → ZMod 2) : Prop :=
  ∀ ⦃x : ∀ k, (N k).CriticalClass⦄ ⦃z : Λ × (M → FormSpace)⦄, z.2 ∈ W.withLimits x →
    ∀ ⦃p q : ℕ⦄ ⦃S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)⦄,
      corner S = (P.problem fun _ _ => ()).fieldOperator z → S.IsInvertible →
        ((p + q : ℕ) : ZMod 2) = e x

end FurtherProofs.Orbifold
