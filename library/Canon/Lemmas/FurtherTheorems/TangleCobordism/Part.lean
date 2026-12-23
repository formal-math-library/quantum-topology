/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.Cobordism
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Carrier

/-!
# Parts of closed tangle cobordisms

What a surface shows in the box of a tangle `T₀` between two times, closed by the mirror image of
`T₀` outside the box, is a link cobordism.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsClosedPart T₀ A r t E`: the cobordism `E` is this part of the
  surface `A`, closed.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

open TangleB (proj toDiagramSpace)

variable {k₀ l₀ m m' : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}

/-- The link cobordism `E` is what the surface `A` shows in the box from the time `r` to the time
`t`, closed by the mirror image of the tangle `T₀`. -/
def IsClosedPart (T₀ : TangleB k₀ l₀) (A : Set ((ℝ × ℝ × ℝ) × ℝ)) (r t : ℝ)
    (E : Knot.LinkCobordism L L') : Prop :=
  ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, (toDiagramSpace x, u) ∈ E.carrier ↔
    ((x, r + (t - r) * u) ∈ A ∧ x ∈ closure (TangleB.openBox T₀.width T₀.height)) ∨ x ∈ exterior T₀

end FurtherTheorems.TangleCobordism
