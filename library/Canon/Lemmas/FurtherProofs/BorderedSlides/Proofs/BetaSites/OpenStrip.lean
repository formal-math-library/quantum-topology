/-
Strips of squares between two circles with open ends.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Tracked

/-!
# Strips with open ends

A first strip of tracked faces between two beta circles has two open ends: alpha edges from one
circle to the other with faces beyond them that are neither tracked nor marked.  The strip is
lengthened along the first circle by fingers of the second one, until marked faces are beyond both
ends.

## Main definitions

* `FurtherProofs.BorderedSlides.IsStrip`: a strip with two ends.
* `FurtherProofs.BorderedSlides.IsOpenStrip`: a strip of two faces or more.
* `FurtherProofs.BorderedSlides.IsStripClass`: classes of maps in which strips are lengthened.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice
open FurtherProofs.BorderedNice

namespace FurtherProofs.BorderedSlides

open Tracking (pokeSide)

/-- **A strip** between two beta circles of a map, each of them seen from one side.  The alpha edges
of `u` and `v` are its two ends. -/
structure IsStrip (M : SquareMap) (inside onI onJ : M.Dart → Prop) (u v : M.Dart) : Prop where
  /-- The side of the first circle goes on along its edges. -/
  onI_sB : ∀ x, onI (M.sB x) ↔ onI x
  /-- The side of the first circle goes on at its crossings. -/
  onI_fA : ∀ x, onI (M.fA x) ↔ onI x
  /-- The side of the second circle goes on along its edges. -/
  onJ_sB : ∀ x, onJ (M.sB x) ↔ onJ x
  /-- The side of the second circle goes on at its crossings. -/
  onJ_fA : ∀ x, onJ (M.fA x) ↔ onJ x
  /-- The other side of the first circle belongs to neither side. -/
  not_onI_fB : ∀ x, onI x → ¬ onI (M.fB x) ∧ ¬ onJ (M.fB x)
  /-- The other side of the second circle belongs to neither side. -/
  not_onJ_fB : ∀ x, onJ x → ¬ onI (M.fB x) ∧ ¬ onJ (M.fB x)
  /-- The two circles are different. -/
  not_onJ : ∀ x, onI x → ¬ onJ x
  /-- Whole faces are in the strip. -/
  inside_sA : ∀ x, inside (M.sA x) ↔ inside x
  /-- Whole faces are in the strip. -/
  inside_sB : ∀ x, inside (M.sB x) ↔ inside x
  /-- The faces of the strip are unmarked. -/
  not_marked : ∀ x, inside x → ¬ M.marked x
  /-- Their beta edges belong to the two sides. -/
  onI_or_onJ : ∀ x, inside x → onI x ∨ onJ x
  /-- Each of them has an edge of the first circle on the side of the first end. -/
  exists_side : ∀ x, inside x → ∃ y ∈ M.side u, M.SameFace x y
  /-- Beyond the alpha edges are faces of the strip, except at the ends. -/
  beyond : ∀ x, inside x → inside (M.fA x) ∨ x = u ∨ x = M.sA u ∨ x = v ∨ x = M.sA v
  /-- The first end is in the strip. -/
  inside_fst : inside u
  /-- It begins at the first circle. -/
  onI_fst : onI u
  /-- It ends at the second circle. -/
  onJ_fst : onJ (M.sA u)
  /-- Both ends are on one side of the first circle. -/
  mem_side : v ∈ M.side u
  /-- The second end is in the strip. -/
  inside_snd : inside v
  /-- It begins at the first circle. -/
  onI_snd : onI v
  /-- It ends at the second circle. -/
  onJ_snd : onJ (M.sA v)

/-- **A strip with open ends** of at least two faces. -/
structure IsOpenStrip (M : SquareMap) (inside onI onJ : M.Dart → Prop) (u v : M.Dart) : Prop
    extends IsStrip M inside onI onJ u v where
  /-- Two of the faces lie side by side. -/
  exists_core : ∃ x, inside x ∧ inside (M.fA x) ∧ onI x ∧ onJ (M.sA x)

/-- A class of maps with a strip and its two sides in which strips are lengthened: it is closed
under fingers of free edges, and a finger of the second circle along the first one, beyond an end
of the strip, cuts off a further face of it. -/
structure IsStripClass (P : ∀ L : LineMap, (L.toMap.Dart → Prop) → (L.toMap.Dart → Prop) →
    (L.toMap.Dart → Prop) → Prop) : Prop where
  /-- Faces are reached from marked ones across alpha edges. -/
  isCovered_swap : ∀ {L inside onI onJ}, P L inside onI onJ → (swapMap L.toMap).IsCovered
  /-- The two circles are free. -/
  free : ∀ {L inside onI onJ}, P L inside onI onJ → ∀ x, onI x ∨ onJ x → ¬ L.fixedB x
  /-- Fingers of free edges. -/
  poke : ∀ {L inside onI onJ u v}, P L inside onI onJ → IsStrip L.toMap inside onI onJ u v →
    ∀ {t a : L.toMap.Dart} (h : L.toMap.CanPush t fun _ : Fin 1 => a), L.toMap.SameFace t a →
      ¬ L.fixedB t → (inside (L.toMap.fA a) → inside t) →
        P (L.poke h) (pokeInside h inside) (pokeSide h onI) (pokeSide h onJ)
  /-- A further face at an end. -/
  lengthen : ∀ {L inside onI onJ u v}, P L inside onI onJ →
    IsStrip L.toMap inside onI onJ u v → ∀ {x : L.toMap.Dart}
      (h : L.toMap.CanPush (L.toMap.sA x) fun _ : Fin 1 => L.toMap.sA (L.toMap.sB x)),
      inside (L.toMap.fA x) → ¬ inside x → ¬ inside (L.toMap.fA (L.toMap.sB x)) → onI x →
        onJ (L.toMap.sA x) →
          P (L.poke h) (fun y => pokeInside h inside y ∨ (poked h).SameFace (.inl x) y)
            (pokeSide h onI) (pokeSide h onJ)

end FurtherProofs.BorderedSlides
