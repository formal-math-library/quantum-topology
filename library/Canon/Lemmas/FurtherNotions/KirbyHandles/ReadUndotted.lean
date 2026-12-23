/-
The class of Kirby tangles of an undotted tangle is read from the framed tangles it draws.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Draws
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnUndotted

/-!
# Undotted tangles as classes of Kirby tangles

A framed tangle that an undotted tangle draws is read as the class of Kirby tangles of this undotted
tangle.

## Main results

* `FurtherNotions.KirbyHandles.Undotted.Draws.isReadAs`
-/

open CategoryTheory
open CategoryTheory.PROB (Word)
open Kirby StatementNotions.KirbyReading

namespace FurtherNotions.KirbyHandles.Undotted

variable {A B : Undotted} {T : A ⟶ B} {a c : ℕ} {S : FramedTangleB a c}

/-- Diagrams of undotted tangles have no dots. -/
theorem eraseDots_diagram {a b : ℕ} (f : Word Turn a b) : eraseDots (diagram f) = diagram f := by
  induction f with
  | op g => cases g <;> rfl
  | id a => rfl
  | comp f g hf hg => exact congrArg₂ KirbyDiagram.comp hf hg
  | tensor f g hf hg => exact congrArg₂ KirbyDiagram.tensor hf hg
  | braid a b => rfl
  | braidInv a b => rfl

/-- **A framed tangle is read as the class of the undotted tangle which draws it.** -/
theorem Draws.isReadAs (h : Draws T S) : IsReadAs S (toKirby.map T) := by
  obtain ⟨v, w, F, ⟨r, rfl, hr⟩, hS⟩ := h
  obtain ⟨f, rfl, hv, hw, hx⟩ := exists_reading_eraseDots hr
  rw [eraseDots_diagram] at hx
  exact ⟨v, w, f, hv, hw, hS, hx⟩

end FurtherNotions.KirbyHandles.Undotted
