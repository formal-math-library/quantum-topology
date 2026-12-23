/-
Discs closed up by the capping operators of the source.
-/
import Canon.Lemmas.KnotContact.SourceCapping
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Star

/-!
# Discs closed up by the capping operators of the source

The source orients a rigid disc by closing it up with its own capping operators at the negative
punctures.  Full turns that the boundary condition lacks are split off as complex lines at inner
points of these operators.

## Main definition

* `KnotContact.ConeDisc.HasSourceSign`: the sign of a rigid disc for the capping operators of the
  source.
-/

noncomputable section

namespace KnotContact

open Supplements

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- The operator of a problem, with its equations. -/
def EndProblem.toEndOperator (E : EndProblem) : EndOperator :=
  endOperator E.frame E.potential E.form

/-- The sign of a rigid disc for the capping operators `S` of the source, as in
`ConeDisc.HasSign`: these are inserted at the negative punctures, with their unknowns and their
equations, and a positive capping operator `C` closes the disc up. -/
def ConeDisc.HasSourceSign (D : ConeDisc K J)
    (S : ∀ c : ReebChord K, SourceCapping (c.cappingEnds J)) (σ : ℤˣ) : Prop :=
  (∃ Q, D.IsSymmetryFraming Q) ∧ (∃ C, IsPositiveCapping J D.positive C) ∧
  ∀ Q : Fin 3 → (ℂ → Vec) → ℝ, D.IsSymmetryFraming Q →
  ∀ C, IsPositiveCapping J D.positive C → ∃ τ : ℤˣ,
    let A := (S D.positive).completed
    HasCanonicalSign J D.positive C A.toEndOperator A.image τ ∧
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let E := ((knotTarget K J).problem D.puncture D.toFun (radialVector J D.positive)).filled
        A.toEndOperator Q (fun i => (S (D.negative i)).completed) ε
      HasCanonicalSign J D.positive C E.toEndOperator E.image (τ * σ)

end KnotContact

end
