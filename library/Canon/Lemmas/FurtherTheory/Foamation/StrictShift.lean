/-
Strict grading shifts and functors that commute with them.
-/
import Canon.Bicategory.ShiftedIdempotentCompletion
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Strict shifts

The shifts of formal sums of shifted 1-morphisms translate the summands: the isomorphisms for the
zero shift and for sums of shifts are identifications of equal sums. A functor that commutes with
such shifts on the nose commutes with them coherently.

* `FurtherTheory.Foamation.IsStrictShift`: the isomorphisms of the shifts are identifications.
* `FurtherTheory.Foamation.commShiftOfEq`: equalities that commute with a functor and with
  strict shifts make it commute with the shifts.
* `FurtherTheory.Foamation.isStrictShift_formalSums`: the shifts of formal sums are strict.
-/

open CategoryTheory CategoryTheory.Bicategory

noncomputable section

namespace FurtherTheory.Foamation

attribute [local instance] Shifted.formalSumsHomShift

/-! ### Strict shifts -/

/-- The shifts of a category are strict: the isomorphisms for zero and for sums are
identifications of equal objects. -/
structure IsStrictShift (C : Type*) [Category C] [HasShift C ℤ] : Prop where
  /-- Shifting by zero does nothing. -/
  zero : ∀ X : C, ∃ h, (shiftFunctorZero C ℤ).hom.app X = eqToHom h
  /-- Shifting by a sum is shifting twice. -/
  add : ∀ (s t : ℤ) (X : C), ∃ h, (shiftFunctorAdd C s t).hom.app X = eqToHom h

variable {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ]

omit [HasShift C ℤ] [HasShift D ℤ] in
/-- The inverse of an identification is an identification. -/
theorem inv_app_of_hom_app {F G : C ⥤ D} (e : F ≅ G) (X : C) {h : F.obj X = G.obj X}
    (he : e.hom.app X = eqToHom h) : e.inv.app X = eqToHom h.symm := by
  rw [← cancel_epi (e.hom.app X), Iso.hom_inv_id_app, he]
  simp

/-- A functor between categories with strict shifts that commutes with each shift on objects and
on morphisms commutes with the shifts. -/
@[instance_reducible]
def commShiftOfEq (F : C ⥤ D) (hC : IsStrictShift C) (hD : IsStrictShift D)
    (e : ∀ (t : ℤ) (X : C), F.obj (X⟦t⟧) = (F.obj X)⟦t⟧)
    (nat : ∀ (t : ℤ) {X Y : C} (f : X ⟶ Y),
      F.map ((shiftFunctor C t).map f) ≫ eqToHom (e t Y) =
        eqToHom (e t X) ≫ ((shiftFunctor _ t).map (F.map f))) :
    F.CommShift ℤ where
  commShiftIso t := NatIso.ofComponents (fun X => eqToIso (e t X)) fun f => nat t f
  commShiftIso_zero := by
    ext X
    obtain ⟨h₁, e₁⟩ := hC.zero X
    obtain ⟨h₂, e₂⟩ := hD.zero (F.obj X)
    have e₂' := inv_app_of_hom_app (shiftFunctorZero D ℤ) (F.obj X) e₂
    simp only [Functor.CommShift.isoZero_hom_app, e₁, eqToHom_map]
    erw [e₂', eqToHom_trans]
    rfl
  commShiftIso_add s t := by
    ext X
    obtain ⟨h₁, e₁⟩ := hC.add s t X
    obtain ⟨h₂, e₂⟩ := hD.add s t (F.obj X)
    have e₂' := inv_app_of_hom_app (shiftFunctorAdd D s t) (F.obj X) e₂
    simp only [Functor.CommShift.isoAdd_hom_app, e₁, eqToHom_map]
    show eqToHom (e (s + t) X) = eqToHom _ ≫ eqToHom (e t (X⟦s⟧)) ≫
      (shiftFunctor D t).map (eqToHom (e s X)) ≫ _
    erw [e₂', eqToHom_map, eqToHom_trans, eqToHom_trans, eqToHom_trans]

/-! ### The shifts of formal sums -/

section FormalSums

universe w v u'

variable {B : Type u'} [Bicategory.{w, v} B] [∀ x y : B, Preadditive (x ⟶ y)] [Grading B]

/-- The shifts of formal sums of shifted 1-morphisms are strict. -/
theorem isStrictShift_formalSums (a b : FormalSums (Shifted B)) : IsStrictShift (a ⟶ b) := by
  let _ := Shifted.homShift a.as b.as
  have : ∀ s : ℤ, (shiftFunctor (a.as ⟶ b.as) s).Additive :=
    Shifted.shiftFunctor_additive a.as b.as
  refine ⟨fun M => ?_, fun s t M => ?_⟩
  · have h : ∀ i, ((M.X i)⟦(0 : ℤ)⟧ : a.as ⟶ b.as) = M.X i := fun i =>
      Shifted.translate_zero (M.X i)
    refine ⟨Mat_.mk_congr h, ?_⟩
    refine Eq.trans ?_ (Mat_.eqToHom_eq_diag h).symm
    rfl
  · have h : ∀ i, ((M.X i)⟦s + t⟧ : a.as ⟶ b.as) = ((M.X i)⟦s⟧)⟦t⟧ := fun i =>
      (Shifted.translate_translate (M.X i) s t).symm
    refine ⟨Mat_.mk_congr h, ?_⟩
    refine Eq.trans ?_ (Mat_.eqToHom_eq_diag h).symm
    rfl

/-- Translating a matrix keeps its entries. -/
theorem shift_map_val {a b : FormalSums (Shifted B)} {M N : a ⟶ b} (A : M ⟶ N) (t : ℤ)
    (i : M.ι) (j : N.ι) : ((A⟦t⟧' : M⟦t⟧ ⟶ N⟦t⟧) i j).1 = (A i j).1 := rfl

end FormalSums

end FurtherTheory.Foamation
