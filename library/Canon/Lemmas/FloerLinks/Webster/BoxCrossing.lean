/-
A crossing of the two ends of a cup against the reversed cup.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.Curl

/-!
# Crossing the ends of a cup

A positive crossing of the two ends of a cup gives the cup of the exchanged labels, shifted by
the twist of the colour (Webster, Proposition 7.11): internal degrees go up by `⟨μ, μ + 2ρ⟩` and
the value sits in cohomological degree `-2ρ^∨(μ)`. In the notation of `HasReversedCups` the two
shifts are `a μ = -cupTwist μ` and `t μ = 2ρ^∨(μ)`.

## Main definitions

* `FloerLinks.Webster.cupTwist`: the number `D ⟨μ, μ + 2ρ⟩`.
* `FloerLinks.Webster.HasOrientedReversedFirstCups`,
  `FloerLinks.Webster.HasReversedFirstCups`: a crossed cup at the left end of a row is the
  reversed cup, shifted.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- The number `D ⟨μ, μ + 2ρ⟩` of a dominant weight `μ`. -/
def cupTwist (C : CartanDatum I) (w : List I) (D : ℕ) [NeZero D] (μ : I → ℕ) : ℤ :=
  (D : ℤ) * twoRho C w μ + redPair C D (fun _ : Fin 1 => μ) 0 0

variable (C : CartanDatum I) (k : Type v) [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] (w : List I) (D : ℕ) [NeZero D]

/-- A positive crossing of the ends of a cup at the left end of a row gives the reversed cup,
shifted by `(a x)[t x]` for the left end `x`, a colour with an orientation. -/
abbrev HasOrientedReversedFirstCups (a t : (I → ℕ) × Bool → ℤ) : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (i : Fin (n + 2 - 1)) (j : Fin (n + 1))
    (_hi : (i : ℕ) = 0) (_hj : (j : ℕ) = 0) (h h')
    (e : r ∘ gapSkip j = (r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j) Φ Φ',
    IsDiagramFunctor C D Q w (.cup r j h (.positive r i (.nil _))) Φ →
      IsDiagramFunctor C D Q w (.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _)) Φ' →
        Nonempty (Φ ≅ castFunctor (congrArg (labels C w) e) ⋙ Φ' ⋙
          shiftAll C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) (a (r j.castSucc))
            (t (r j.castSucc)))

/-- A positive crossing of the ends of a cup at the left end of a row gives the reversed cup,
shifted by `(a c)[t c]` for the colour `c`, whatever its orientation. -/
abbrev HasReversedFirstCups (a t : (I → ℕ) → ℤ) : Prop :=
  HasOrientedReversedFirstCups C k Q w D (fun x => a x.1) fun x => t x.1

end FloerLinks.Webster

end
