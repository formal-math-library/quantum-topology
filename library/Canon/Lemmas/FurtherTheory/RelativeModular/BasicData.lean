/-
The existence of basic data.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.FamilyIso
import Canon.RelativeModular.Spherical.BasicData

/-!
# The existence of basic data

A family of simple objects of a pivotal category that is closed under duals, with no non-zero
morphism between two different ones, has basic data as soon as every object of the family that is
isomorphic to its dual has an isomorphism with it that is its own mate.

## Main results

* `FurtherTheory.BasicData.index_eq_of_iso`: isomorphic objects have the same index.
* `FurtherTheory.BasicData.star_eq_iff`: `i*` is the index of the dual.
* `FurtherTheory.nonempty_basicData_iff`: when basic data exist.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace FurtherTheory

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- In a family of simple objects with no non-zero morphism between two different ones, isomorphic
objects have the same index. -/
theorem BasicData.index_eq_of_iso [Nontrivial k] {I : Type*} {V : I → C}
    (hs : ∀ i, ModifiedTrace.IsSimple k (V i))
    (h0 : ∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0) {i j : I} (e : V i ≅ V j) : i = j :=
  by_contra fun hne => zero_ne_one ((hs i).1 (a₁ := (0 : k)) (a₂ := 1) (by
    simp only [zero_smul, one_smul]
    rw [← e.hom_inv_id, h0 i j hne e.hom, Limits.zero_comp]))

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- Basic data pair `i` with the index of the dual. -/
theorem BasicData.star_eq_iff [Nontrivial k] {I : Type*} {V : I → C} (D : BasicData k V) {i j : I} :
    D.star i = j ↔ Nonempty (V i ≅ ((V j)ᘁ : C)) := by
  refine ⟨fun h => ⟨D.iso i j h⟩, fun ⟨e⟩ => ?_⟩
  obtain ⟨w, -⟩ := existsUnique_familyIso e
  exact BasicData.index_eq_of_iso D.isSimple D.hom_eq_zero (D.iso _ i (D.star_star i) ≪≫ w.symm)

/-- A family of simple objects that is closed under duals, with no non-zero morphism between two
different ones, has basic data exactly when every object isomorphic to its dual has an isomorphism
with it for which the two pairings agree. -/
theorem nonempty_basicData_iff [Nontrivial k] {I : Type*} {V : I → C}
    (hs : ∀ i, ModifiedTrace.IsSimple k (V i))
    (h0 : ∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0) (hd : ∀ i, ∃ j, Nonempty (V i ≅ ((V j)ᘁ : C))) :
    Nonempty (BasicData k V) ↔ ∀ i, Nonempty (V i ≅ ((V i)ᘁ : C)) → ∃ u : V i ≅ ((V i)ᘁ : C),
      u.hom ▷ V i ≫ ε_ (V i) ((V i)ᘁ : C) = V i ◁ u.hom ≫
        (PivotalCategoryB.pivotalIso (V i)).hom ▷ ((V i)ᘁ : C) ≫
          ε_ ((V i)ᘁ : C) (((V i)ᘁ : C)ᘁ : C) := by
  constructor
  · rintro ⟨D⟩ i hi
    have h := D.star_eq_iff.2 hi
    exact ⟨D.iso i i h, D.pairing_eq i i h h⟩
  · intro hself
    choose star hstar using hd
    have hinv : ∀ i, star (star i) = i := fun i => by
      obtain ⟨w, -⟩ := existsUnique_familyIso (hstar (star i)).some
      exact BasicData.index_eq_of_iso hs h0 (w ≪≫ (hstar i).some.symm)
    obtain ⟨f, hf⟩ := exists_symmetric_choice (r := fun i j => star i = j)
      (T := fun i j => V i ≅ ((V j)ᘁ : C)) (fun i j w w' => w'.hom ▷ V i ≫ ε_ (V i) ((V i)ᘁ : C) =
        V j ◁ w.hom ≫ (PivotalCategoryB.pivotalIso (V j)).hom ▷ ((V j)ᘁ : C) ≫
          ε_ ((V j)ᘁ : C) (((V j)ᘁ : C)ᘁ : C)) (fun _ _ _ _ => familyIso_symm)
      fun i j h => by
        subst h
        obtain ⟨w, hw, -⟩ := existsUnique_familyIso (hstar i).some
        exact ⟨(hstar i).some, w, hw⟩
    exact ⟨⟨star, hinv, hs, h0, f, fun i j h h' => hf i j h h' fun hij => by
      subst hij
      exact hself i ⟨f i i h⟩⟩⟩

end FurtherTheory
