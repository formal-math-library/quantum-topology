/-
The values on the two short rows of a birth on the right adjoint.
-/
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# One value on the right adjoint of a birth

At a birth the long box is the identity of the right adjoint, read by the unitors in the composites
of the outer rows with identities. So values which are natural at the long box and are pastings on
those composites agree on the two short rows of the right adjoint: both critical boxes are read
with the same short values.

## Main results

* `FusionFieldTheory.Extension.shortValue_eq`: **one value on the right adjoint**.
-/

universe w v t

open CategoryTheory
open scoped Bicategory

namespace FusionFieldTheory.Extension

variable {B : Type t} [Bicategory.{w, v} B] {d a b : B} {g : b ⟶ a} {F : d ⟶ b} {F' : d ⟶ a}

/-- **One value on the right adjoint.** If the values on two composites with identities are the
pastings of `V` resp. `V'` with idle values, and a cell between them which the unitors make the
identity carries the one to the other, then `V` is `V'`. -/
theorem shortValue_eq (V V' : F ≫ g ⟶ F') {k k' : b ⟶ a} (C : k ⟶ k') (l : k ≅ g ≫ 𝟙 a)
    (m : k' ≅ 𝟙 b ≫ g) (hC : l.hom ≫ (ρ_ g).hom ≫ (λ_ g).inv = C ≫ m.hom)
    {X : F ≫ k ⟶ F'} {X' : F ≫ k' ⟶ F'}
    (hX : X = F ◁ l.hom ≫ (α_ F g (𝟙 a)).inv ≫ V ▷ 𝟙 a ≫ (ρ_ F').hom)
    (hX' : X' = F ◁ m.hom ≫ (α_ F (𝟙 b) g).inv ≫ (ρ_ F).hom ▷ g ≫ V')
    (h : X = F ◁ C ≫ X') : V = V' := by
  have hC' : C ≫ m.hom ≫ (λ_ g).hom = l.hom ≫ (ρ_ g).hom := by simp [← reassoc_of% hC]
  have e : X = F ◁ (l.hom ≫ (ρ_ g).hom) ≫ V := by simp [hX]
  have e' : X' = F ◁ (m.hom ≫ (λ_ g).hom) ≫ V' := by simp [hX']
  rw [e, e', ← Bicategory.whiskerLeft_comp_assoc, hC'] at h
  exact (cancel_epi (F ◁ (l.hom ≫ (ρ_ g).hom))).1 h

end FusionFieldTheory.Extension
