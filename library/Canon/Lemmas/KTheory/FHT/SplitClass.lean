/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Mathlib.Analysis.Complex.Circle

/-!
# Classes of representations for a splitting of the twisting

A unitary representation that moves a frame as the group does splits a twisting of a point.  For a
splitting a representation has a class over the point, and along a trivialised tube a push-forward
from the identity element of the group.  Where the group has no non-trivial continuous characters
neither depends on the choices.

## Main definitions

* `KTheory.CompactOperatorBundle.IsSplitRepresentationClass`: a class of a representation.
* `KTheory.ConjugationTwisting.IsPushforwardOfSplitClass`: a push-forward of a representation.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section point

variable {G Y H Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace Q] [MulAction G Q]

/-- The class of an idempotent matrix `e` of compact operators is a class of the representation `V`
for a splitting `π` of the twisting of a point, a strongly continuous unitary representation that
moves a frame as the group does, when the image of `e` with the action `ρ ⊗ π` is isomorphic to
`V`. -/
def CompactOperatorBundle.IsSplitRepresentationClass [Unique Y]
    (σ : CompactOperatorBundle G Y H Q) {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ)
    (c : equivariantK0 σ.action) : Prop :=
  ∃ (p : Q) (π : G →* unitary (H →L[ℂ] H)) (e : EquivariantIdempotent σ.action)
    (T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H)),
    (∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) ∧
    (∀ g, g • p = σ.act p (π g)) ∧
    (∀ i j, (e.matrix i j).fst = 0) ∧
    c = equivariantK0.of e ∧
    Function.Injective T ∧
    Set.range T = Set.range (fun (x : Fin e.rank → H) i => ∑ j, (e.matrix i j).snd.1 p (x j)) ∧
    ∀ g w i, T ((V g).mulVec w) i = ∑ j, e.rep g i j • (π g : H →L[ℂ] H) (T w j)

end point

namespace ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}
  {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G (Conjugation G) H P)

/-- The class `x` is a push-forward of a class of the representation `V` at the identity element,
for some splitting of the twisting there and some trivialisation along a tube
`(A, t) ↦ (exp (f(A) • A), t)`; the group has no non-trivial continuous characters. -/
def IsPushforwardOfSplitClass [CompactSpace G] (S : SpinOrientation G d) {k : ℕ}
    (V : G →* Matrix (Fin k) (Fin k) ℂ) (x : τ.TwistedKDegree d) : Prop :=
  (∀ χ : G →* Circle, Continuous χ → χ = 1) ∧
  ∃ (j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d))
    (hj : IsOpenEmbedding j.1) (c : equivariantK0 (fibreTwisting τ).action),
    (∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧ (j.1 y).2 = y.2.2 ∧
      toMatrix G (j.1 y).1.out = NormedSpace.exp (f y.2.1 • y.2.1.out.out)) ∧
    (fibreTwisting τ).IsSplitRepresentationClass V c ∧
    ∃ κ, τ.IsTubularPushforward
      (EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G))
      j hj κ S.lie c x.val

end ConjugationTwisting

end KTheory
