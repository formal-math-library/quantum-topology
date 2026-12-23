import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Monoidal categories with further objects

A monoidal category `C` is equivalent to one with further objects that stand for given objects of
`C`. A monoidal functor out of it can have given values at the further objects.

## Main definitions

* `FurtherNotions.MugerFibre.Letters e`: the category with the further objects.
* `FurtherNotions.MugerFibre.letters e`: the equivalence with `C`.
* `FurtherNotions.MugerFibre.liftLetters F i`: a functor with given values.

## Main results

* `FurtherNotions.MugerFibre.ofLettersIso_app`: functors that agree on `C` and on the isomorphisms with
  the further objects are equal.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory TensorCat

namespace FurtherNotions.MugerFibre

variable {C : Type u} [Category.{v} C] {E : Type u} (e : E → C)

/-- The equivalence of a category with the one in which each element of `E` is a further object,
another name for its image under `e`. -/
def lettersEquivalence : C ≌ InducedCategory C (Sum.elim id e) where
  functor :=
    { obj := fun c => (Sum.inl c : C ⊕ E)
      map := fun f => InducedCategory.homMk f }
  inverse := inducedFunctor _
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents (fun x => InducedCategory.isoMk (Iso.refl (Sum.elim id e x)))
    fun f => InducedCategory.hom_ext ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)
  functor_unitIso_comp c := InducedCategory.hom_ext (Category.id_comp (𝟙 c))

/-- The category in which each element of `E` is a further object, monoidal if `C` is. -/
abbrev Letters : Type u := Monoidal.Transported (lettersEquivalence e)

/-- The category with further objects is equivalent to the category. -/
abbrev letters : C ≌ Letters e := Monoidal.equivalenceTransported (lettersEquivalence e)

/-- The object `x` stands for `e x`. -/
def letterIso (x : E) : (letters e).functor.obj (e x) ≅ (Sum.inr x : C ⊕ E) :=
  (letters e).counitIso.app (Sum.inr x : C ⊕ E)

section Linear

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

instance : Preadditive (Letters e) :=
  inferInstanceAs (Preadditive (InducedCategory C (Sum.elim id e)))

instance : Linear k (Letters e) :=
  inferInstanceAs (Linear k (InducedCategory C (Sum.elim id e)))

instance : (letters e).functor.Additive where

instance : (letters e).functor.Linear k where

instance [MonoidalCategory C] [IsMultifusion k C] : IsMultifusion k (Letters e) :=
  IsMultifusion.of_equivalence k (letters e)

end Linear

/-! ### Functors with given values -/

section Lift

variable {e} {D : Type u₁} [Category.{v₁} D] (F : C ⥤ D) {obj : E → D}
  (i : ∀ x, F.obj (e x) ≅ obj x)

/-- A functor out of the category with further objects, with given values at them. -/
def liftLetters : Letters e ⥤ D :=
  ((letters e).inverse ⋙ F).copyObj (Sum.elim F.obj obj) fun
    | Sum.inl _ => Iso.refl _
    | Sum.inr x => i x

/-- The functor with given values, up to isomorphism. -/
def liftLettersIso : (letters e).inverse ⋙ F ≅ liftLetters F i := Functor.isoCopyObj _ _ _

instance [F.IsEquivalence] : (liftLetters F i).IsEquivalence :=
  Functor.isEquivalence_of_iso (liftLettersIso F i)

instance [Preadditive C] [Preadditive D] [F.Additive] : (liftLetters F i).Additive :=
  Functor.additive_of_iso (liftLettersIso F i)

instance (k : Type w) [Field k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
    [F.Additive] [F.Linear k] : (liftLetters F i).Linear k :=
  Functor.linear_of_iso k (liftLettersIso F i)

/-- The isomorphism of `x` with the object for which it stands has the given value. -/
theorem liftLetters_map_letterIso (x : E) :
    (liftLetters F i).map (letterIso e x).hom = (i x).hom := by
  change 𝟙 _ ≫ F.map (𝟙 (e x)) ≫ (i x).hom = _
  simp

/-- The functor with given values extends the functor. -/
def lettersLiftIso : (letters e).functor ⋙ liftLetters F i ≅ F :=
  Functor.isoWhiskerLeft (letters e).functor (liftLettersIso F i).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (letters e).unitIso.symm F ≪≫
      F.leftUnitor

theorem lettersLiftIso_app (c : C) : (lettersLiftIso F i).hom.app c = 𝟙 (F.obj c) := by
  change 𝟙 _ ≫ 𝟙 _ ≫ F.map (𝟙 c) ≫ 𝟙 _ = _
  simp

variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal]

noncomputable instance : (liftLetters F i).Monoidal :=
  Functor.Monoidal.transport (liftLettersIso F i)

instance : NatTrans.IsMonoidal (liftLettersIso F i).hom :=
  Functor.Monoidal.natTransIsMonoidal_of_transport _

instance : NatTrans.IsMonoidal (lettersLiftIso F i).hom := by
  have : NatTrans.IsMonoidal (liftLettersIso F i).inv := inferInstance
  have : NatTrans.IsMonoidal (letters e).unitIso.inv := inferInstance
  simp only [lettersLiftIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

end Lift

/-! ### Isomorphisms -/

section Iso

variable {e} {D : Type u₁} [Category.{v₁} D] {P Q : Letters e ⥤ D}
  (θ : (letters e).functor ⋙ P ≅ (letters e).functor ⋙ Q)

/-- An isomorphism on `C` extends to the further objects. -/
def ofLettersIso : P ≅ Q :=
  P.leftUnitor.symm ≪≫ Functor.isoWhiskerRight (letters e).counitIso.symm P ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (letters e).inverse θ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (letters e).counitIso Q ≪≫
        Q.leftUnitor

instance [MonoidalCategory C] [MonoidalCategory D] [P.Monoidal] [Q.Monoidal]
    [NatTrans.IsMonoidal θ.hom] : NatTrans.IsMonoidal (ofLettersIso θ).hom := by
  have : NatTrans.IsMonoidal (letters e).counitIso.hom := inferInstance
  have : NatTrans.IsMonoidal (letters e).counitIso.inv := inferInstance
  simp only [ofLettersIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

/-- If two functors agree on `C` and on the isomorphisms of the further objects with those for which
they stand, then they agree on all objects. -/
theorem ofLettersIso_app (hθ : ∀ c, ∃ p, θ.hom.app c = eqToHom p)
    (h : ∀ x, ∃ p q, P.map (letterIso e x).hom =
      eqToHom p ≫ Q.map (letterIso e x).hom ≫ eqToHom q) (l : Letters e) :
    ∃ p, (ofLettersIso θ).hom.app l = eqToHom p := by
  have key : (ofLettersIso θ).hom.app l = P.map ((letters e).counitIso.inv.app l) ≫
      θ.hom.app ((letters e).inverse.obj l) ≫ Q.map ((letters e).counitIso.hom.app l) := by
    simp [ofLettersIso]
  obtain ⟨r, hr⟩ := hθ ((letters e).inverse.obj l)
  rw [key, hr]
  match l with
  | Sum.inl c =>
    refine ⟨r, (congrArg₂ (· ≫ ·) (P.map_id (Sum.inl c : C ⊕ E))
      (congrArg (eqToHom r ≫ ·) (Q.map_id (Sum.inl c : C ⊕ E)))).trans ?_⟩
    exact (Category.id_comp _).trans (Category.comp_id _)
  | Sum.inr x =>
    obtain ⟨p, q, h⟩ := h x
    refine ⟨q.symm, (cancel_epi (P.mapIso (letterIso e x)).hom).1 ?_⟩
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (P.mapIso (letterIso e x)).hom_inv_id)).trans ((Category.id_comp _).trans ?_)
    refine Eq.trans ?_ (congrArg (· ≫ eqToHom q.symm) h).symm
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl

end Iso

end FurtherNotions.MugerFibre
