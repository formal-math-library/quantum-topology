/-
There are countably many classes of Lagrangian cobordisms.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.WordFields

/-!
# There are countably many Lagrangian cobordisms

Every class of Lagrangian cobordisms is presented by a word in crossings, cups and caps, and the
word determines the class.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.countable_lagrangianClass`.
-/

open FiniteTypeFoundations TangleB
open Autonomous.WordCat (Slab Gen)

namespace FurtherTheorems.FiniteTypeHomologySphere

/-- There are countably many letters. -/
instance countable_slab : Countable (Slab RibbonCat.sig) := by
  let e : Gen RibbonCat.sig → (Bool × Bool × Bool) ⊕ Bool ⊕ Bool
    | .box b => .inl b
    | .cup x => .inr (.inl x)
    | .cap x => .inr (.inr x)
  have he : Function.Injective e := by
    rintro (a | a | a) (b | b | b) h <;> simp_all [e]
  refine Function.Injective.countable
    (f := fun s : Slab RibbonCat.sig => ((s.left, e s.gen, s.right) :
      List Bool × ((Bool × Bool × Bool) ⊕ Bool ⊕ Bool) × List Bool)) ?_
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h, rfl⟩ := h
  rw [he h]

/-- **There are countably many classes of Lagrangian cobordisms.** -/
instance countable_lagrangianClass (g f : ℕ) : Countable (LagrangianClass g f) := by
  choose W hW using fun x : LagrangianClass g f => exists_presentsWord x
  refine Function.Injective.countable (f := W) fun x y h => Subtype.ext ?_
  have hy := hW y
  rw [← h] at hy
  exact (hW x).eq_of_ofWord_eq hy fun _ _ => rfl

end FurtherTheorems.FiniteTypeHomologySphere
