/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DerivedGeometry.PerfectArtinStack
import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.IndPerfect

/-!
# Perfect Artin stacks and Ind-completions of perfect complexes

Ben-Zvi, Francis and Nadler call a stack `Y` perfect when its diagonal is affine and `QC(Y)` is the
Ind-category of the perfect complexes.  The library takes their criterion by compact and dualisable
objects as the definition of perfect Artin stacks.  The two agree on every Artin stack over a
`ℚ`-algebra, with sheaves of dg modules on both sides.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Definition 3.2
and Proposition 3.9.

## Main results

* `FurtherTheory.PerfectArtinStack.isPerfectArtinStack_iff_exists`: an Artin stack is perfect
  exactly when `Ind(Perf(Y)) ⟶ QC(Y)` is an equivalence.
-/

universe u

open CategoryTheory SSet DerivedGeometry DerivedGeometry.Prestack FurtherNotions.PerfectStack

namespace FurtherTheory.PerfectArtinStack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- An Artin stack is perfect as one exactly when it is a perfect stack. -/
theorem isPerfectArtinStack_iff_isPerfectStack (hY : IsArtinStack Y) :
    IsPerfectArtinStack Y ↔ IsPerfectStack Y :=
  ⟨fun h => ⟨hY.2.1, h.2.1, h.2.2, fun _ => isDualisable_iff_isPerfectObject⟩,
    fun h => ⟨hY, h.2.1, h.2.2.1⟩⟩

/-- **Perfect Artin stacks are those with `QC(Y) = Ind(Perf(Y))`**: an Artin stack is perfect exactly
when its diagonal is affine, its perfect complexes are essentially small, and the canonical functor
`Ind(Perf(Y)) ⟶ QC(Y)` is an equivalence. -/
theorem isPerfectArtinStack_iff_exists (hY : IsArtinStack Y) :
    IsPerfectArtinStack Y ↔ HasAffineDiagonal Y.proj ∧
      ∃ (A : SSet.{u + 1}) (φ : A ⟶ (perf Y : SSet.{u + 1}))
        (F : (ind A : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})),
          IsIndPerfFunctor φ F ∧ InfinityCat.IsEquivalence F :=
  (isPerfectArtinStack_iff_isPerfectStack hY).trans (isPerfectStack_iff_exists Y)

end FurtherTheory.PerfectArtinStack
