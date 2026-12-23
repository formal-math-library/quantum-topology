/-
The quotient of a tensor product algebra by the diagrams with a black strand after the first red.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.ExtOrthogonal
import Canon.Lemmas.FloerLinks.Webster.TorAcyclic
import Canon.Other.Proofs.DiagramAlgebra.Stendhal
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Dropping the first red strand

The quotient of `T^λ` by the idempotents in which a black strand follows the first red strand is
`T^λ'`, for `λ'` the labels after the first. The inflation of modules along it ought to keep
extensions: the higher `Tor` of the quotient with itself vanishes and its projective dimensions are
finite.

## Main definitions

* `FloerLinks.Webster.firstRedIdeal`: the ideal of these idempotents.
* `FloerLinks.Webster.IsFirstRedInflation`: the properties of such a quotient map.
* `FloerLinks.Webster.HasFirstRedInflations`: every block with two red strands or more has one.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k) {ℓ : ℕ}
  (lam : Fin (ℓ + 1) → I → ℕ) (ν : I →₀ ℕ)

/-- The ideal of the triples in which a black strand follows the first red one. -/
def firstRedIdeal : Ideal (TensorProductAlgebra P lam ν) :=
  (TwoSidedIdeal.span {z | ∃ (w : Triple ν (ℓ + 1)) (i : I) (l : List (Option I)),
    w.1 = none :: some i :: l ∧ TensorProductAlgebra.e P lam w = z}).asIdeal

variable {P lam ν}

/-- `π` divides `T^λ` by the first-red ideal, forgets the first strand, and along it the higher
`Tor` of the quotient with itself vanishes and the projective dimensions are finite. -/
structure IsFirstRedInflation (π : TensorProductAlgebra P lam ν →ₐ[k]
    TensorProductAlgebra P (lam ∘ Fin.succ) ν) : Prop where
  /-- It is onto. -/
  surjective : Function.Surjective π
  /-- The kernel. -/
  map_eq_zero_iff : ∀ y, π y = 0 ↔ y ∈ firstRedIdeal P lam ν
  /-- The idempotents lose their first strand. -/
  map_e : ∀ (w : Triple ν (ℓ + 1)) (w' : Triple ν ℓ), w.1 = none :: w'.1 →
    π (TensorProductAlgebra.e P lam w) = TensorProductAlgebra.e P (lam ∘ Fin.succ) w'
  /-- The dots move one place. -/
  map_x : ∀ a, π (ofStendhal P lam ν (StendhalAlgebra.x P lam ν (a + 1))) =
    ofStendhal P (lam ∘ Fin.succ) ν (StendhalAlgebra.x P (lam ∘ Fin.succ) ν a)
  /-- The crossings move one place. -/
  map_tau : ∀ a, π (ofStendhal P lam ν (StendhalAlgebra.tau P lam ν (a + 1))) =
    ofStendhal P (lam ∘ Fin.succ) ν (StendhalAlgebra.tau P (lam ∘ Fin.succ) ν a)
  /-- No higher `Tor` of the quotient with itself. -/
  isTorAcyclic :
    letI := Module.compHom (TensorProductAlgebra P (lam ∘ Fin.succ) ν) π.toRingHom
    letI := Module.compHom (TensorProductAlgebra P (lam ∘ Fin.succ) ν) π.toRingHom.op
    IsTorAcyclic (TensorProductAlgebra P lam ν) (TensorProductAlgebra P (lam ∘ Fin.succ) ν)
      (TensorProductAlgebra P (lam ∘ Fin.succ) ν)
  /-- Finite projective dimension on the left. -/
  left_dimension :
    letI := Module.compHom (TensorProductAlgebra P (lam ∘ Fin.succ) ν) π.toRingHom
    ∃ d, HasProjectiveDimensionLT
      (ModuleCat.of (TensorProductAlgebra P lam ν) (TensorProductAlgebra P (lam ∘ Fin.succ) ν)) d
  /-- Finite projective dimension on the right. -/
  right_dimension :
    letI := Module.compHom (TensorProductAlgebra P (lam ∘ Fin.succ) ν) π.toRingHom.op
    ∃ d, HasProjectiveDimensionLT
      (ModuleCat.of (TensorProductAlgebra P lam ν)ᵐᵒᵖ
        (TensorProductAlgebra P (lam ∘ Fin.succ) ν)) d

variable (P)

/-- Every block with two red strands or more has a first-red inflation. -/
def HasFirstRedInflations : Prop :=
  ∀ {ℓ : ℕ} (lam : Fin (ℓ + 2) → I → ℕ) (ν : I →₀ ℕ),
    ∃ π : TensorProductAlgebra P lam ν →ₐ[k] TensorProductAlgebra P (lam ∘ Fin.succ) ν,
      IsFirstRedInflation π

end FloerLinks.Webster

end
