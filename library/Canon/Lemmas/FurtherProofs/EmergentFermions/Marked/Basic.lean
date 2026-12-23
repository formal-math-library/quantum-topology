/-
The objects marked by cells over an involution of a half-braided object.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Passing

/-!
# Marked objects

Let `s` be an endomorphism of a half-braided object `X` with `s ≫ s` isomorphic to the identity. A
mark of an object `y` is an involutive cell over `s` at `y`. The marked objects, with the
1-morphisms that commute with the marks, form a monoidal bicategory.

* `FurtherProofs.EmergentFermions.Restriction.only`: restrictions with fewer marks.
* `FurtherProofs.EmergentFermions.marked`: the marked objects.
-/

universe x w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D}

/-- A restriction with the marks of a class that contains that of the unit and is closed under
tensor products. -/
def Restriction.only (R : Restriction.{x} MD) (p : ∀ a : D, R.Mark a → Prop)
    (hu : p _ R.unitMark) (ht : ∀ {a b : D} {s : R.Mark a} {t : R.Mark b}, p a s → p b t →
      p _ (R.tensorMark s t)) : Restriction.{x} MD where
  Mark a := {s : R.Mark a // p a s}
  Mem s t := R.Mem s.1 t.1
  id_mem s := R.id_mem s.1
  comp_mem hf hg := R.comp_mem hf hg
  tensorMark s t := ⟨R.tensorMark s.1 t.1, ht s.2 t.2⟩
  tensor_mem hf hg := R.tensor_mem hf hg
  assoc_mem s t r := R.assoc_mem s.1 t.1 r.1
  assocInv_mem s t r := R.assocInv_mem s.1 t.1 r.1
  unitMark := ⟨R.unitMark, hu⟩
  left_mem s := R.left_mem s.1
  leftInv_mem s := R.leftInv_mem s.1
  right_mem s := R.right_mem s.1
  rightInv_mem s := R.rightInv_mem s.1

variable {X : HalfBraided MD} {s : X.obj ⟶ X.obj} (μ : s ≫ s ≅ 𝟙 X.obj)

/-- The cell at the unit is involutive. -/
theorem isInvolutive_unitMark : IsInvolutive μ (passing X X s).unitMark :=
  isInvolutive_unitCellAt μ (exists_cellsPaste _ _ _ _).choose_spec
    ((exists_unitCellAt X X s).choose_spec.1 (exists_cellsPaste _ _ _ _).choose_spec)

/-- **The marked objects.** -/
def marked : Restriction MD :=
  (passing X X s).only (fun _ => IsInvolutive μ) (isInvolutive_unitMark μ) fun hγ hδ =>
    hγ.paste hδ (exists_cellsPaste _ _ _ _).choose_spec

end FurtherProofs.EmergentFermions

end
