/-
Bracketed words of at most two signs.
-/
import Canon.StandardForms.AssociatorIndependence

/-!
# Words of at most two letters

A word of at most two signs can be bracketed in one way only, so tangles with at most two end
points on a line need no brackets there.

## Main results

* `FurtherTheory.eq_of_signList_eq`: the signs determine a bracketed word of at most two letters.
-/

namespace FurtherTheory

open Kontsevich (Level)
open StandardForms.AssociatorIndependence (length_signList)

/-- **A word of at most two letters has one bracketing.** -/
theorem eq_of_signList_eq {u v : NonAssocWord Bool} (hu : u.length ≤ 2)
    (h : Level.signList u = Level.signList v) : u = v := by
  have hlen : v.length = u.length := by rw [← length_signList, ← length_signList, h]
  have one : ∀ t : FreeMagma Bool, t.length = 1 → ∃ a, t = .of a := fun t ht => by
    cases t with
    | of a => exact ⟨a, rfl⟩
    | mul x y =>
      have hx := x.length_pos
      have hy := y.length_pos
      change x.length + y.length = 1 at ht
      omega
  have two : ∀ t : FreeMagma Bool, t.length = 2 → ∃ a b, t = .of a * .of b := fun t ht => by
    cases t with
    | of a => exact absurd (show 1 = 2 from ht) (by decide)
    | mul x y =>
      have hx := x.length_pos
      have hy := y.length_pos
      change x.length + y.length = 2 at ht
      obtain ⟨a, rfl⟩ := one x (by omega)
      obtain ⟨b, rfl⟩ := one y (by omega)
      exact ⟨a, b, rfl⟩
  have zero : ∀ w : NonAssocWord Bool, w.length = 0 → w = 1 := fun w hw => by
    induction w using WithOne.recOneCoe with
    | one => rfl
    | coe t => exact absurd hw t.length_pos.ne'
  induction u using WithOne.recOneCoe with
  | one => exact (zero _ hlen).symm
  | coe t =>
    induction v using WithOne.recOneCoe with
    | one => exact zero _ hlen.symm
    | coe s =>
      have ht := t.length_pos
      change s.length = t.length at hlen
      change t.length ≤ 2 at hu
      rcases (show t.length = 1 ∨ t.length = 2 by omega) with h1 | h2
      · obtain ⟨a, rfl⟩ := one t h1
        obtain ⟨b, rfl⟩ := one s (hlen.trans h1)
        exact congrArg _ (congrArg _ (List.singleton_injective h))
      · obtain ⟨a, b, rfl⟩ := two t h2
        obtain ⟨a', b', rfl⟩ := two s (hlen.trans h2)
        obtain ⟨h3, h4⟩ := List.cons_eq_cons.1 (show [a, b] = [a', b'] from h)
        rw [h3, List.singleton_injective h4]

end FurtherTheory
