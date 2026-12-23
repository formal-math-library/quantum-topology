/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InfinityCat.PrLTensor
import Canon.Lemmas.InfinityCat.PartlyMarked.Basic

/-!
# The members of a family over the partly marked sets

Let `p` be a coCartesian fibration over the finite sets with a base point and some marked points.
The maps that forget all points but one give functors from its fibres to those over the sets with
one point, the members.  A map to a set with one point is an operation: a functor of the members
that it does not forget, which preserves small colimits in each of them.

## Main definitions

* `InfinityCat.PartlyMarked.IsMembers`
* `InfinityCat.PartlyMarked.IsOperation`
-/

universe w u

open CategoryTheory SSet Simplicial

noncomputable section

namespace InfinityCat.PartlyMarked

variable {ι : Type} {E : SSet.{u}} (p : E ⟶ nerve (PartlyMarked.{u} ι)) {d : PartlyMarked.{u} ι}

/-- The infinity-category of the members of a family at a point, which is ordinary or marked. -/
abbrev member (c : Option ι) : SSet.{u} :=
  fibre p (nerveEquiv.symm (one.{u} c))

variable (G : ∀ z : d.Pos, (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ member p (color z))

/-- The functors at the maps that forget all points but one. -/
def IsMembers : Prop :=
  ∀ z : d.Pos, IsAssociatedFunctor p
    (nerve.edgeMk (single z) : Edge (nerveEquiv.symm d) (nerveEquiv.symm (one.{u} (color z)))) (G z)

open Classical in
/-- The functor `H` at the map `h` is one of the members that `h` does not forget, and preserves
small colimits in each of them. -/
def IsOperation {c : Option ι} (h : d ⟶ one.{u} c)
    (H : (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ member p c) : Prop :=
  ∃ μ : piSSet (fun z : {z : d.Pos // Hom.pos h z ≠ none} => member p (color z.1)) ⟶ member p c,
    PreservesColimitsSeparately.{w} μ ∧ AreNaturallyEquivalent H
      (piSSetLift (X := fun z : {z : d.Pos // Hom.pos h z ≠ none} => member p (color z.1))
        (fun z => G z.1) ≫ μ)

end InfinityCat.PartlyMarked
