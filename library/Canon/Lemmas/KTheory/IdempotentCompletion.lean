/-
The split Grothendieck group of the idempotent completion of an additive category.
-/
import Canon.Lemmas.CategoryTheory.KrullSchmidt.Summand
import Canon.Lemmas.KTheory.SplitK0
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# The split Grothendieck group of an idempotent completion

An additive category `C` embeds in its idempotent completion `Karoubi C`, and so does its split
Grothendieck group: two objects of `C` that become isomorphic after adding a summand cut out by
an idempotent become isomorphic after adding the whole object.

* `Supplements.splitK0_toKaroubi_injective`: the homomorphism of groups is injective.
* `Supplements.splitK0_toKaroubi_bijective`: it is bijective if idempotents split in `C`.
* `Supplements.exists_splitK0_karoubi_sub`: every element of the group of the completion is the
  class of a summand minus the class of an object of `C`.
* `Supplements.mem_range_splitK0_toKaroubi_iff`: the class of a summand comes from `C` exactly
  when the sum of the summand and some object of `C` is an object of `C`.
* `Supplements.isIdempotentComplete_of_isLocalRing`: idempotents split if every object is a
  finite sum of objects with local endomorphism rings.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents KTheory

namespace Supplements

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- In the split Grothendieck group of the idempotent completion a summand and its complement add
up to the whole object. -/
theorem splitK0_karoubi_add_complement (P : Karoubi C) :
    SplitK0.of P + SplitK0.of P.complement = SplitK0.of ((toKaroubi C).obj P.X) := by
  rw [← SplitK0.of_biprod]
  exact SplitK0.of_iso P.decomposition

/-- The split Grothendieck group of an additive category embeds in that of its idempotent
completion. -/
theorem splitK0_toKaroubi_injective : Function.Injective (SplitK0.map (toKaroubi C)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨X, Y, rfl⟩ := SplitK0.exists_of_sub_of x
  rw [map_sub, SplitK0.map_of, SplitK0.map_of, sub_eq_zero, SplitK0.of_eq_of_iff] at hx
  obtain ⟨P, ⟨e⟩⟩ := hx
  rw [sub_eq_zero, SplitK0.of_eq_of_iff]
  have := preservesBinaryBiproducts_of_preservesBiproducts (toKaroubi C)
  let f (Z : C) : (toKaroubi C).obj (Z ⊞ P.X) ≅ ((toKaroubi C).obj Z ⊞ P) ⊞ P.complement :=
    (toKaroubi C).mapBiprod Z P.X ≪≫ biprod.mapIso (Iso.refl _) P.decomposition.symm ≪≫
      (biprod.associator _ _ _).symm
  exact ⟨P.X, ⟨(toKaroubi C).preimageIso (f X ≪≫ biprod.mapIso e (Iso.refl _) ≪≫ (f Y).symm)⟩⟩

/-- If idempotents split in an additive category, its split Grothendieck group is that of its
idempotent completion. -/
theorem splitK0_toKaroubi_bijective [IsIdempotentComplete C] :
    Function.Bijective (SplitK0.map (toKaroubi C)) := by
  refine ⟨splitK0_toKaroubi_injective, fun x => ?_⟩
  obtain ⟨P, Q, rfl⟩ := SplitK0.exists_of_sub_of x
  refine ⟨SplitK0.of ((toKaroubi C).objPreimage P) - SplitK0.of ((toKaroubi C).objPreimage Q), ?_⟩
  rw [map_sub, SplitK0.map_of, SplitK0.map_of, SplitK0.of_iso ((toKaroubi C).objObjPreimageIso P),
    SplitK0.of_iso ((toKaroubi C).objObjPreimageIso Q)]

/-- Every element of the split Grothendieck group of the idempotent completion is the class of a
summand minus the class of an object of the category. -/
theorem exists_splitK0_karoubi_sub (x : SplitK0 (Karoubi C)) :
    ∃ (P : Karoubi C) (X : C), x = SplitK0.of P - SplitK0.map (toKaroubi C) (SplitK0.of X) := by
  obtain ⟨P, Q, rfl⟩ := SplitK0.exists_of_sub_of x
  refine ⟨P ⊞ Q.complement, Q.X, ?_⟩
  rw [SplitK0.map_of, ← splitK0_karoubi_add_complement, SplitK0.of_biprod]
  abel

/-- The class of a summand comes from the category exactly when the sum of the summand and some
object of the category is isomorphic to an object of the category. -/
theorem mem_range_splitK0_toKaroubi_iff (P : Karoubi C) :
    SplitK0.of P ∈ Set.range (SplitK0.map (toKaroubi C)) ↔
      ∃ X Y : C, Nonempty (P ⊞ (toKaroubi C).obj X ≅ (toKaroubi C).obj Y) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (toKaroubi C)
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨Y, X, rfl⟩ := SplitK0.exists_of_sub_of x
    rw [map_sub, SplitK0.map_of, SplitK0.map_of, sub_eq_iff_eq_add, ← SplitK0.of_biprod,
      SplitK0.of_eq_of_iff] at hx
    obtain ⟨Q, ⟨e⟩⟩ := hx
    refine ⟨X ⊞ Q.X, Y ⊞ Q.X, ⟨?_⟩⟩
    exact biprod.mapIso (Iso.refl _) ((toKaroubi C).mapBiprod X Q.X ≪≫
        biprod.mapIso (Iso.refl _) Q.decomposition.symm ≪≫ (biprod.associator _ _ _).symm) ≪≫
      (biprod.associator _ _ _).symm ≪≫
      biprod.mapIso ((biprod.associator _ _ _).symm ≪≫ e.symm) (Iso.refl _) ≪≫
      biprod.associator _ _ _ ≪≫ biprod.mapIso (Iso.refl _) Q.decomposition ≪≫
      ((toKaroubi C).mapBiprod Y Q.X).symm
  · rintro ⟨X, Y, ⟨e⟩⟩
    refine ⟨SplitK0.of Y - SplitK0.of X, ?_⟩
    rw [map_sub, SplitK0.map_of, SplitK0.map_of, ← SplitK0.of_iso e, SplitK0.of_biprod,
      add_sub_cancel_right]

/-- If every object of an additive category is a finite direct sum of objects with local
endomorphism rings, its idempotents split. -/
theorem isIdempotentComplete_of_isLocalRing
    (h : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S)) : IsIdempotentComplete C := by
  refine ⟨fun X p hp => ?_⟩
  let P : Karoubi C := ⟨X, p, hp⟩
  obtain ⟨n, S, hS, ⟨e⟩⟩ := h X
  let F := toKaroubi C
  obtain ⟨J, _, f, ⟨e'⟩⟩ := exists_iso_biproduct_of_isIdempotentComplete (fun i => F.obj (S i))
    (fun i => (F.isLocalRing_end_obj_iff _).2 (hS i))
    (P.decomposition ≪≫ F.mapIso e ≪≫ F.mapBiproduct S)
  let φ : P ≅ F.obj (⨁ fun j => S (f j)) := e' ≪≫ (F.mapBiproduct fun j => S (f j)).symm
  exact ⟨_, φ.inv.f, φ.hom.f, congrArg Karoubi.Hom.f φ.inv_hom_id,
    congrArg Karoubi.Hom.f φ.hom_inv_id⟩

end Supplements
