/-
Cauchy-Riemann problems on the half plane with one end, and their signs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Problem

/-!
# Problems with one end

A disc with operators glued in at its punctures is a Cauchy-Riemann problem on the half plane whose
one end is at infinity, with finitely many added unknowns and equations.  When it is framed, it has a
sign against an operator that is equal to it far out: the boundary conditions are identified by a
change of frame, and the terms of order zero are joined by a segment.

## Main definitions

* `KnotContact.EndProblem`: problems with one end.
* `KnotContact.EndProblem.IsFramed`, `KnotContact.EndProblem.HasSign`: framings and signs.
* `KnotContact.DiscProblem.capped`: a problem with operators glued in at its punctures.

## Main results

* `KnotContact.DiscProblem.hasSign_iff`: the sign of a disc is that of the problem with operators
  glued in at any small scale.
-/

open scoped ContDiff

noncomputable section

namespace KnotContact

open SingularInstanton

/-- A Cauchy-Riemann problem on the half plane with its end at infinity, with finitely many added
unknowns and equations. -/
structure EndProblem where
  /-- The frame of the boundary condition. -/
  frame : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec
  /-- The term of order zero. -/
  potential : ℂ → Vec →L[ℝ] Vec
  /-- The number of added unknowns. -/
  unknowns : ℕ
  /-- The images of the added unknowns. -/
  image : Fin unknowns → ℂ → Vec
  /-- The number of added equations. -/
  equations : ℕ
  /-- The added equations. -/
  form : Fin equations → (ℂ → Vec) → ℝ

/-- An operator with one end is a problem without added unknowns. -/
def EndOperator.toProblem (C : EndOperator) : EndProblem :=
  ⟨C.frame, C.potential, 0, Fin.elim0, C.index, C.forms⟩

namespace EndProblem

variable (E : EndProblem) (top : EndOperator) (r : Vec)

/-- The added unknowns and equations. -/
def border : Border (ℂ → Vec) (ℂ → Vec) :=
  ⟨E.unknowns, E.equations, E.image, fun ξ i => E.form i ξ, 0⟩

/-- With the added unknowns and equations the problem has exactly one solution, among the sections
that tend to real multiples of `r` at infinity. -/
def IsFramed : Prop :=
  E.border.IsFraming (dbarOperator (Fin.elim0 : Fin 0 → ℝ) E.potential)
    (discSections (Fin.elim0 : Fin 0 → ℝ) E.frame r) (discTargets (Fin.elim0 : Fin 0 → ℝ))
    (discForms (Fin.elim0 : Fin 0 → ℝ))

/-- The boundary condition is smooth and totally real, the term of order zero is smooth, and far out
both are those of the operator `top`. -/
structure IsOver : Prop where
  contDiff_frame : ContDiff ℝ ∞ E.frame
  totallyReal : ∀ s, LinearIndependent ℂ fun i => E.frame s (Pi.single i 1)
  contDiffOn_potential : ContDiffOn ℝ ∞ E.potential upperHalf
  eq_top : ∃ R : ℝ, (∀ s : ℝ, R ≤ |s| → E.frame s = top.frame s) ∧
    ∀ z ∈ upperHalf, R ≤ ‖z‖ → E.potential z = top.potential z

/-- A change of frame that is the identity far out and carries the boundary condition of `top` to
that of the problem. -/
def IsGauge (Φ : ℂ → Vec →L[ℂ] Vec) : Prop :=
  ContDiffOn ℝ ∞ Φ upperHalf ∧ (∀ z ∈ upperHalf, Function.Bijective (Φ z)) ∧
    IsIdFarOut Φ ∧ ∀ (s : ℝ) v, E.frame s v = Φ s (top.frame s v)

/-- The added equations are carried to those of `top` with the sign `σ`, for every change of
frame. -/
def HasSign (σ : ℤˣ) : Prop :=
  (∃ Φ, E.IsGauge top Φ) ∧ ∀ Φ : ℂ → Vec →L[ℂ] Vec, E.IsGauge top Φ →
    TransportSign
      (fun t => dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z =>
        (1 - t) • gaugePotential Φ E.potential z + t • top.potential z)
      (discSections (Fin.elim0 : Fin 0 → ℝ) top.frame r) (discTargets (Fin.elim0 : Fin 0 → ℝ))
      (discForms (Fin.elim0 : Fin 0 → ℝ))
      ⟨E.unknowns, E.equations, fun j z => (Φ z).inverse (E.image j z),
        fun ξ i => E.form i fun z => Φ z (ξ z), 0⟩
      ⟨0, top.index, Fin.elim0, fun ξ i => top.forms i ξ, 0⟩
      (σ : ℤ)

end EndProblem

namespace DiscProblem

variable (P : DiscProblem) (top : EndOperator) (C : Fin P.arity → EndOperator)

/-- The problem with the operators `C i` glued in at its punctures at the scale `ε`, with the end of
`top`, and with the forms `Q` followed by those of the operators. -/
def capped {n : ℕ} (Q : Fin n → (ℂ → Vec) → ℝ) (ε : ℝ) : EndProblem where
  frame := P.cappedFrame top C ε
  potential := P.cappedPotential top C ε
  unknowns := P.unknowns
  image := P.image
  equations := (P.cappedForms C Q ε).length
  form := (P.cappedForms C Q ε).get

theorem hasSign_iff {n : ℕ} (Q : Fin n → (ℂ → Vec) → ℝ) (σ : ℤˣ) : P.HasSign top C Q σ ↔
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, (P.capped top C Q ε).HasSign top P.radial σ :=
  Iff.rfl

end DiscProblem

end KnotContact

end
