/-
Zero objects of presented 2-categories and of their additive closures.
-/
import Canon.Bicategory.Presented
import Canon.Bicategory.Shifted
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.FurtherTheory.FoamCategories.ZeroSums

/-!
# Absorbing objects of presented 2-categories

An object of a presented 2-category that absorbs every letter, and whose empty diagram is a
relation, is a zero object: every 1-morphism to or from it is zero. With finite formal sums of
1-morphisms adjoined there is, up to a unique isomorphism, one 1-morphism between it and any object,
in either direction. The same holds for formal sums of shifted 1-morphisms.

* `FurtherTheory.isZero_of_absorbing`: the 1-morphisms to and from it are zero.
* `FurtherTheory.exists_zero_presented`: the zero object of a presented 2-category.
* `FurtherTheory.exists_zero_formalSums`: the zero object after adjoining shifts and formal sums.
* `FurtherTheory.nonempty_formalSums_equiv_iff`: which objects are zero objects there.
-/

namespace FurtherTheory

open CategoryTheory Limits PresentedBicategory

variable {X L G k : Type*} [CommRing k] {act : L → X → X} {reg : G → X}
  {dom cod : G → List L} {R : X → List L → List L → Set (PreCell k L G)} {z : X}

/-- A 1-morphism to or from an absorbing object whose empty diagram is a relation is zero. -/
theorem isZero_of_absorbing (hz : ∀ l, act l z = z) (hR : 1 ∈ R z [] [])
    {a b : PresentedBicategory k act reg dom cod R} (h : a = mk z ∨ b = mk z) (f : a ⟶ b) :
    IsZero f := by
  replace h : a.as = z ∨ b.as = z := h.imp (congrArg _) (congrArg _)
  have hw (w : List L) : wordAct act w z = z := by
    induction w with
    | nil => rfl
    | cons l w ih => rw [wordAct_cons, ih, hz]
  have hb : wordAct act f.1 a.as = z := h.elim (fun h => (congrArg _ h).trans (hw f.1)) f.2.trans
  rw [IsZero.iff_id_eq_zero, id_eq_cell, cell_eq_zero_iff]
  simpa using whisk_mem_ideal (k := k) (act := act) (reg := reg) (dom := dom) (cod := cod) (R := R)
    (a := a.as) [] f.1 (x := []) (y := [])
    (mem_ideal_of_mem (by rwa [hb]) (one_mem_cells _ _))

/-- An absorbing object whose empty diagram is a relation is a zero object. -/
theorem exists_zero_presented (hz : ∀ l, act l z = z) (hR : 1 ∈ R z [] []) :
    ∃ o : PresentedBicategory k act reg dom cod R, Bicategory.IsZeroObject o ∧
      ∀ a : PresentedBicategory k act reg dom cod R,
        Nonempty (Mat_ (a ⟶ o) ≌ Discrete PUnit.{1}) ∧
          Nonempty (Mat_ (o ⟶ a) ≌ Discrete PUnit.{1}) := by
  refine ⟨mk z, (equiv_punit_iff_unique _).2 ⟨⟨𝟙 _⟩, fun f g => ?_⟩, fun a =>
    ⟨nonempty_mat_equiv fun f => isZero_of_absorbing hz hR (.inr rfl) f,
      nonempty_mat_equiv fun f => isZero_of_absorbing hz hR (.inl rfl) f⟩⟩
  exact (isZero_of_absorbing hz hR (.inl rfl) f).unique_to g

/-- If the formal sums of the objects of a preadditive category form a trivial category, its objects
are zero. -/
theorem isZero_of_nonempty_mat_equiv {D : Type*} [Category* D] [Preadditive D]
    (h : Nonempty (Mat_ D ≌ Discrete PUnit.{1})) (X : D) : IsZero X := by
  let F : Mat_ D := ⟨PUnit, fun _ => X⟩
  obtain ⟨u⟩ := ((equiv_punit_iff_unique _).1 h).2 F F
  have h1 := congrFun (congrFun (u.instSubsingleton.elim (𝟙 F) fun _ _ => 0) ⟨⟩) ⟨⟩
  exact (IsZero.iff_id_eq_zero _).2 ((Mat_.id_apply_self F _).symm.trans h1)

/-- A zero object of a graded bicategory stays one when shifts and formal sums are adjoined. -/
theorem exists_zero_formalSums {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Bicategory.Grading B] (h : ∃ z : B, Bicategory.IsZeroObject z ∧ ∀ a : B,
      Nonempty (Mat_ (a ⟶ z) ≌ Discrete PUnit.{1}) ∧
        Nonempty (Mat_ (z ⟶ a) ≌ Discrete PUnit.{1})) :
    ∃ z : Bicategory.FormalSums (Bicategory.Shifted B),
      ∀ a : Bicategory.FormalSums (Bicategory.Shifted B),
        Nonempty ((a ⟶ z) ≌ Discrete PUnit.{1}) ∧ Nonempty ((z ⟶ a) ≌ Discrete PUnit.{1}) := by
  obtain ⟨o, -, h⟩ := h
  have key {a b : Bicategory.Shifted B} (hab : ∀ f : a.as ⟶ b.as, IsZero f)
      (f : Bicategory.Shifted.Hom a b) : IsZero f :=
    (IsZero.iff_id_eq_zero _).2 (Subtype.ext ((hab f.hom).eq_of_src _ _))
  exact ⟨(⟨o⟩ : Bicategory.Shifted B), fun a =>
    ⟨nonempty_mat_equiv (key (isZero_of_nonempty_mat_equiv (h _).1)),
      nonempty_mat_equiv (key (isZero_of_nonempty_mat_equiv (h _).2))⟩⟩

/-- An object is a zero object of the bicategory of formal sums of shifted 1-morphisms exactly if
the identity of its identity 1-morphism is zero. -/
theorem nonempty_formalSums_equiv_iff {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Bicategory.Grading B] (o : B) :
    let a : Bicategory.FormalSums (Bicategory.Shifted B) := (⟨o⟩ : Bicategory.Shifted B)
    Nonempty ((a ⟶ a) ≌ Discrete PUnit.{1}) ↔ 𝟙 (𝟙 o) = 0 := by
  intro a
  refine ⟨fun h => ?_, fun h => nonempty_mat_equiv
    fun f : Bicategory.Shifted.Hom (B := B) ⟨o⟩ ⟨o⟩ =>
      (IsZero.iff_id_eq_zero _).2 (Subtype.ext ?_)⟩
  · let f : Bicategory.Shifted.Hom (B := B) ⟨o⟩ ⟨o⟩ := Bicategory.Shifted.shift (𝟙 o) 0
    exact congrArg Subtype.val ((IsZero.iff_id_eq_zero f).1 (isZero_of_nonempty_mat_equiv h f))
  · let g : o ⟶ o := f.hom
    have h1 : 𝟙 (g ≫ 𝟙 o) = 0 := by
      rw [← Bicategory.whiskerLeft_id, h, Bicategory.whiskerLeft_zero]
    exact (((IsZero.iff_id_eq_zero _).2 h1).of_iso (Bicategory.rightUnitor g).symm).eq_of_src _ _

end FurtherTheory
