import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Products of maps in a class stable under base change

A class of maps stable under composition and base change is stable under finite products, as the
product of two maps is a base change of the first followed by one of the second.

## Main results

* `LanglandsSatake.prop_prod_map`, `LanglandsSatake.prop_pi_map`
-/

universe v u

open CategoryTheory Limits

namespace LanglandsSatake

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] (W : MorphismProperty C)
  [W.IsStableUnderBaseChange] [W.IsMultiplicative]

/-- The product of two maps of the class is in the class. -/
theorem prop_prod_map {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'} (hf : W f) (hg : W g) :
    W (prod.map f g) := by
  have hf' : W (prod.map f (𝟙 A')) :=
    W.of_isPullback (IsPullback.of_prod_fst_with_id f A') hf
  have hg' : W (prod.map g (𝟙 B)) :=
    W.of_isPullback (IsPullback.of_prod_fst_with_id g B) hg
  have e : prod.map (𝟙 B) g =
      (prod.braiding B A').hom ≫ prod.map g (𝟙 B) ≫ (prod.braiding B' B).hom := by
    ext <;> simp [prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc]
  have hg'' : W (prod.map (𝟙 B) g) := by
    rw [e]
    exact W.comp_mem _ _ (W.of_isIso _) (W.comp_mem _ _ hg' (W.of_isIso _))
  have := W.comp_mem _ _ hf' hg''
  rwa [prod.map_map, Category.comp_id, Category.id_comp] at this

/-- The product of finitely many maps of the class is in the class. -/
theorem prop_pi_map {J : Type} [Finite J] {X Y : J → C} (f : ∀ j, X j ⟶ Y j)
    (hf : ∀ j, W (f j)) : W (Limits.Pi.map f) := by
  refine Finite.induction_empty_option (P := fun J => ∀ [Finite J] (X Y : J → C)
    (f : ∀ j, X j ⟶ Y j), (∀ j, W (f j)) → W (Limits.Pi.map f)) ?_ ?_ ?_ J X Y f hf
  · intro J J' e ih _ X Y f hf
    have := Finite.of_equiv J' e.symm
    have h := ih (fun j => X (e j)) (fun j => Y (e j)) (fun j => f (e j)) fun j => hf (e j)
    let eX := Pi.whiskerEquiv (f := fun j => X (e j)) (g := X) e fun _ => Iso.refl _
    let eY := Pi.whiskerEquiv (f := fun j => Y (e j)) (g := Y) e fun _ => Iso.refl _
    refine (W.arrow_mk_iso_iff (Arrow.isoMk eX eY ?_)).1 h
    refine Pi.hom_ext _ _ fun j => ?_
    obtain ⟨i, rfl⟩ := e.surjective j
    simp [eX, eY]
  · intro _ X Y f _
    have : IsIso (Limits.Pi.map f) :=
      ⟨⟨Pi.lift fun j => j.elim, Pi.hom_ext _ _ fun j => j.elim, Pi.hom_ext _ _ fun j => j.elim⟩⟩
    exact W.of_isIso _
  · intro J _ ih _ X Y f hf
    have h := prop_prod_map W (hf none) (ih _ _ (fun j => f (some j)) fun j => hf (some j))
    let e (Z : Option J → C) : ∏ᶜ Z ≅ Z none ⨯ ∏ᶜ fun j => Z (some j) :=
      { hom := prod.lift (Pi.π Z none) (Pi.lift fun j => Pi.π Z (some j))
        inv := Pi.lift fun o =>
          match o with
          | none => prod.fst
          | some j => prod.snd ≫ Pi.π (fun j => Z (some j)) j
        hom_inv_id := Pi.hom_ext _ _ fun o => by
          cases o <;> simp [prod.lift_fst, prod.lift_snd_assoc]
        inv_hom_id := by
          ext <;> simp [prod.lift_fst, prod.lift_snd] }
    refine (W.arrow_mk_iso_iff (Arrow.isoMk (e X) (e Y) ?_)).2 h
    change (e X).hom ≫ prod.map _ _ = Limits.Pi.map f ≫ (e Y).hom
    ext <;> simp [e, prod.lift_fst, prod.lift_snd]

end LanglandsSatake
