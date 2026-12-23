import Canon.Other.Proofs.Lemmas.Braid.Closure.Colouring
import Canon.Published3.Braid.HurwitzAction

/-!
# Colours of the strands of a braid and the Hurwitz action

The colours that travel down a braid word, `Canon.BraidWord.colourThrough`, are moved by the
published Hurwitz action of the braid group.  The colouring lets the strand that passes under be
conjugated by the one over it, from the other side than the Hurwitz move, so the action is taken on
the inverses of the colours; and the word is read from the top, so its inverse acts.

## Main results

* `Published3.Links.HurwitzColours.inv_letterColour_true`,
  `Published3.Links.HurwitzColours.inv_letterColour_false`: one crossing.
* `Published3.Links.HurwitzColours.inv_colourThrough`: a word.
-/

namespace Published3.Links.HurwitzColours

open Canon.BraidGroup (left right)
open Canon.BraidWord Quandle
open scoped Quandles

variable {n : ℕ} {G : Type*} [Group G]

/-- A negative crossing moves the inverses of the colours by the Hurwitz move. -/
theorem inv_letterColour_false (i : Fin (n - 1)) (x : Fin n → G) :
    (letterColour (i, false) x)⁻¹ = hurwitzMove (Conj G) i x⁻¹ := by
  funext p
  show (if p = left i then (x (left i))⁻¹ * x (right i) * x (left i)
    else if p = right i then x (left i) else x p)⁻¹ =
    if p.val = i.val then (x (left i))⁻¹ * (x (right i))⁻¹ * (x (left i))⁻¹⁻¹
    else if p.val = i.val + 1 then (x (left i))⁻¹ else (x p)⁻¹
  simp only [Fin.ext_iff, left, right]
  split_ifs <;> group

/-- A positive crossing moves the inverses of the colours by the inverse of the Hurwitz move. -/
theorem inv_letterColour_true (i : Fin (n - 1)) (x : Fin n → G) :
    (letterColour (i, true) x)⁻¹ = (hurwitzMove (Conj G) i)⁻¹ x⁻¹ := by
  funext p
  show (if p = left i then x (right i)
    else if p = right i then x (right i) * x (left i) * (x (right i))⁻¹ else x p)⁻¹ =
    if p.val = i.val then (x (right i))⁻¹
    else if p.val = i.val + 1 then (x (right i))⁻¹⁻¹ * (x (left i))⁻¹ * (x (right i))⁻¹
    else (x p)⁻¹
  simp only [Fin.ext_iff, left, right]
  split_ifs <;> group

/-- A letter moves the inverses of the colours by the inverse of its braid in the Hurwitz action. -/
theorem inv_letterColour : ∀ (l : Fin (n - 1) × Bool) (x : Fin n → G),
    (letterColour l x)⁻¹ =
      (hurwitzAction n (Conj G) (Braid.BraidGroup.mk n (FreeGroup.mk [l])))⁻¹ x⁻¹
  | (i, true), x => by
    rw [inv_letterColour_true, ← Braid.BraidGroup.lift_σ (hurwitzMove (Conj G))
      (hurwitzMove_comm _) (hurwitzMove_braid _)]
    rfl
  | (i, false), x => by
    rw [inv_letterColour_false, show Braid.BraidGroup.mk n (FreeGroup.mk [(i, false)]) =
      (Braid.BraidGroup.σ i)⁻¹ from rfl, map_inv (hurwitzAction n (Conj G)), inv_inv, hurwitzAction,
      Braid.BraidGroup.lift_σ]

/-- A braid word moves the inverses of the colours by the inverse of its braid in the Hurwitz
action. -/
theorem inv_colourThrough : ∀ (w : Canon.BraidWord n) (x : Fin n → G),
    (colourThrough w x)⁻¹ =
      (hurwitzAction n (Conj G) (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ x⁻¹
  | [], x => by
    rw [show Braid.BraidGroup.mk n (FreeGroup.mk []) = 1 from map_one _, map_one, inv_one]
    rfl
  | l :: w, x => by
    rw [colourThrough, inv_colourThrough w, inv_letterColour,
      show FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w from rfl,
      map_mul, map_mul, mul_inv_rev]
    rfl

end Published3.Links.HurwitzColours
