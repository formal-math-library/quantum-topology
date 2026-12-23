/-
Signs of Cauchy-Riemann problems on the closed disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignCalculus

/-!
# Problems on the closed disc

The half plane with its point at infinity is the closed disc.  A Cauchy-Riemann problem on it, with
real boundary values, has a sign against the trivial one, whose solutions are the real constants:
the term of order zero is joined to zero by a segment.  A boundary condition is made real by a
trivialisation over the closed disc.

## Main definitions

* `KnotContact.closedPotentials`: the terms of order zero.
* `KnotContact.HasClosedSign`: the sign of a border.
* `KnotContact.EndProblem.IsClosedGauge`, `KnotContact.EndProblem.HasClosedSign`: the sign of a
  problem that extends to the point at infinity.

## Main results

* `KnotContact.areCoherent_iff`: coherence of two operators is the sign of the operator glued from
  them.
-/

open scoped ContDiff

noncomputable section

namespace KnotContact

open SingularInstanton

/-- The terms of order zero that are smooth over the closed disc, as forms of type `(0, 1)`. -/
def closedPotentials : Set (ℂ → Vec →L[ℝ] Vec) :=
  {B | ContDiffOn ℝ ∞ B upperHalf ∧
    ∃ g, ContDiffOn ℝ ∞ g upperHalf ∧ ∀ z ∈ upperHalf, z ≠ 0 → g z = invertForm B z}

/-- On the closed disc the border `b` of the operator with the term of order zero `B` is carried
with the sign `s` to the orientation of the real constants, the solutions of the equation without
such a term. -/
def HasClosedSign (B : ℂ → Vec →L[ℝ] Vec) (b : Border (ℂ → Vec) (ℂ → Vec)) (s : ℤ) : Prop :=
  TransportSign (fun t => dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z => (1 - t) • B z)
    closedSections closedTargets (discForms (Fin.elim0 : Fin 0 → ℝ)) b
    ⟨0, 3, Fin.elim0, fun ξ i => standardForms i ξ, 0⟩ s

namespace EndProblem

variable (E : EndProblem)

/-- A trivialisation over the closed disc of the boundary condition. -/
def IsClosedGauge (Φ : ℂ → Vec →L[ℂ] Vec) : Prop :=
  ContDiffOn ℝ ∞ Φ upperHalf ∧ (∀ z ∈ upperHalf, Function.Bijective (Φ z)) ∧
    (∃ Ψ : ℂ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ Ψ upperHalf ∧ Function.Bijective (Ψ 0) ∧
      ∀ z ∈ upperHalf, z ≠ 0 → Ψ z = Φ (invert z)) ∧
    ∀ (s : ℝ) (v : Fin 3 → ℝ), E.frame s v = Φ s fun i => (v i : ℂ)

/-- On the closed disc the added equations are carried to the orientation of the real constants with
the sign `σ`, for every trivialisation. -/
def HasClosedSign (σ : ℤˣ) : Prop :=
  (∃ Φ, E.IsClosedGauge Φ) ∧ ∀ Φ, E.IsClosedGauge Φ →
    KnotContact.HasClosedSign (gaugePotential Φ E.potential) (E.gaugedBorder Φ) σ

end EndProblem

/-- Two operators at a chord are coherent when the operator glued from them has the sign one on the
closed disc. -/
theorem areCoherent_iff {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    {c : LinkChord K p} {C C' : EndOperator} : AreCoherent J c C C' ↔
      (∃ R, C'.IsStaticBeyond J (c.cylinder true) (linkCondition K p J c.finish)
        (linkCondition K p J c.start) R) ∧
      ∀ R, C'.IsStaticBeyond J (c.cylinder true) (linkCondition K p J c.finish)
          (linkCondition K p J c.start) R →
        ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, (∃ Φ, IsClosedGauge C C' ε Φ) ∧
          ∀ Φ : ℂ → Vec →L[ℂ] Vec, IsClosedGauge C C' ε Φ →
            HasClosedSign (gaugePotential Φ (closedPotential C C' ε))
              ⟨1, C.index + C'.index, fun _ z => (Φ z).inverse
                  (invertForm (C'.operator (neckVariation (c.radial J) R)) z),
                pairForms C C' ε Φ,
                Matrix.of fun i _ => Fin.append (fun _ : Fin C.index => (0 : ℝ))
                  (fun i => C'.forms i (neckVariation (c.radial J) R)) i⟩ 1 :=
  Iff.rfl

end KnotContact

end
