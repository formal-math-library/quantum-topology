import Canon.Bicategory.Shifted
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Grading shifts and representable functors

In the category of shifted 1-morphisms of a graded bicategory the shift of `X` by `s` represents
the functors of `X` with their degrees moved by `s`, and so it is determined by them up to
isomorphism.

* `FurtherNotions.ShiftLemma.translationEquivalence`: translations by opposite integers are inverse.
* `FurtherNotions.ShiftLemma.tfae`: the three descriptions of a shift.
-/

namespace FurtherNotions.ShiftLemma

open CategoryTheory Bicategory Bicategory.Shifted Grading Opposite

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : Shifted B}

/-- The identity of a 1-morphism, as an isomorphism between two equal shifts of it. -/
def isoOfShiftEq (f : a.as ⟶ b.as) {s t : ℤ} (h : s = t) : Hom.mk f s ≅ Hom.mk f t where
  hom := ⟨𝟙 f, mem_of_eq (sub_eq_zero.2 h).symm (id_mem f)⟩
  inv := ⟨𝟙 f, mem_of_eq (sub_eq_zero.2 h.symm).symm (id_mem f)⟩
  hom_inv_id := Subtype.ext (Category.id_comp _)
  inv_hom_id := Subtype.ext (Category.id_comp _)

/-- The translations of the shifts by `s` and by `-s` are inverse to each other. -/
def translationEquivalence (a b : Shifted B) (s : ℤ) : Hom a b ≌ Hom a b where
  functor := translation a b s
  inverse := translation a b (-s)
  unitIso := NatIso.ofComponents (fun X => isoOfShiftEq X.1 (add_neg_cancel_right X.2 s).symm)
    fun _ => Subtype.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun X => isoOfShiftEq X.1 (neg_add_cancel_right X.2 s))
    fun _ => Subtype.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := Subtype.ext (Category.id_comp _)

/-- A shifted 1-morphism `Y` is the shift of `X` by `s` exactly when its covariant functor is that
of `X` with the degrees lowered by `s`, and exactly when its contravariant functor is that of `X`
with the degrees raised by `s`. -/
theorem tfae (s : ℤ) (X Y : Hom a b) :
    List.TFAE [
      Nonempty (Y ≅ (translation a b s).obj X),
      Nonempty (coyoneda.obj (op Y) ≅ translation a b (-s) ⋙ coyoneda.obj (op X)),
      Nonempty (yoneda.obj Y ≅ (translation a b (-s)).op ⋙ yoneda.obj X)] := by
  have h1 := (translationEquivalence a b s).toAdjunction.corepresentableBy X
  have h2 := (translationEquivalence a b s).symm.toAdjunction.representableBy X
  tfae_have 1 → 2 := fun ⟨e⟩ => ⟨coyoneda.mapIso e.symm.op ≪≫ h1.toIso⟩
  tfae_have 2 → 1 := fun ⟨e⟩ => ⟨(Functor.corepresentableByEquiv.symm e).uniqueUpToIso h1⟩
  tfae_have 1 → 3 := fun ⟨e⟩ => ⟨yoneda.mapIso e ≪≫ h2.toIso⟩
  tfae_have 3 → 1 := fun ⟨e⟩ => ⟨(Functor.representableByEquiv.symm e).uniqueUpToIso h2⟩
  tfae_finish

end FurtherNotions.ShiftLemma
