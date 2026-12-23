import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.StrictCentre
import Canon.Lemmas.ShortProofs.WittVertices.WordFunctors

/-!
# Words with values in the Drinfeld centre

A monoidal functor `J` from a multifusion category `C` to the Drinfeld centre of the endomorphisms of
an object of a strict linear 2-category extends to the words of `C`, strictly.

## Main definitions

* `FurtherNotions.MugerFibre.centralWord J`: the values of words.
* `FurtherNotions.MugerFibre.centralFun J`: the values of positive words as a strict 2-functor.

## Main results

* `FurtherNotions.MugerFibre.forget_map_braiding_inv`: the values of the braidings of words are their
  half-braidings when `J` is braided.
-/

universe w u

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion
  HigherFusion.LinearTwoCat TensorCat ShortProofs.HigherFusion.WittVertices

noncomputable section

namespace FurtherNotions.MugerFibre

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [MonoidalCategory C]
  [RightRigidCategory C] {B : LinearTwoCat.{w, u} k} {y : B}
  (J : C ⥤ DrinfeldCenter (y ⟶ y)) [J.Monoidal]

/-- A functor to the centre, as a functor to the endomorphisms of an object. -/
def toLoop : C ⥤ (MonoidalSingleObj.star (DrinfeldCenter (y ⟶ y)) ⟶
    MonoidalSingleObj.star (DrinfeldCenter (y ⟶ y))) := J

instance : (toLoop J).Monoidal := inferInstanceAs J.Monoidal

/-- The values of words in the centre. -/
def centralWord : SignedWord C ⥤ DrinfeldCenter (y ⟶ y) := eval (toLoop J)

instance : (centralWord J).Monoidal := inferInstanceAs (eval (toLoop J)).Monoidal

/-- Words have the value of their tensor product. -/
def centralWordIso : SignedWord.forget C ⋙ J ≅ centralWord J := evalIso (toLoop J)

instance : NatTrans.IsMonoidal (centralWordIso J).hom :=
  inferInstanceAs (NatTrans.IsMonoidal (evalIso (toLoop J)).hom)

/-- The value of a word of letters in a row. -/
theorem centralWord_tensor (v w : SignedWord C) :
    (centralWord J).obj (v ⊗ w) = (centralWord J).obj v ⊗ (centralWord J).obj w :=
  evalObj_append (toLoop J) v.letters w.letters

/-- The values of words carry left whiskering to left whiskering. -/
theorem centralWord_whiskerLeft (w : SignedWord C) {v v' : SignedWord C} (h : v ⟶ v') :
    (centralWord J).map (w ◁ h) = eqToHom (centralWord_tensor J w v) ≫
      (centralWord J).obj w ◁ (centralWord J).map h ≫ eqToHom (centralWord_tensor J w v').symm :=
  eval_whiskerLeft (toLoop J) w h

/-- The values of words carry right whiskering to right whiskering. -/
theorem centralWord_whiskerRight {v v' : SignedWord C} (h : v ⟶ v') (w : SignedWord C) :
    (centralWord J).map (h ▷ w) = eqToHom (centralWord_tensor J v w) ≫
      (centralWord J).map h ▷ (centralWord J).obj w ≫ eqToHom (centralWord_tensor J v' w).symm :=
  eval_whiskerRight (toLoop J) h w

/-- The values of positive words in the centre, as a 2-functor. -/
def centralFun [Preadditive C] [Linear k C] [TensorCat.IsMultifusion k C]
    [(J ⋙ DrinfeldCenter.forget (y ⟶ y)).Additive]
    [(J ⋙ DrinfeldCenter.forget (y ⟶ y)).Linear k] :
    LinearTwoFun (positiveTwoCat C k) B (fun _ => y) where
  map _ _ := (positive C).ι ⋙ centralWord J ⋙ DrinfeldCenter.forget (y ⟶ y)
  linear _ _ := by
    let i : SignedWord.forget C ⋙ (J ⋙ DrinfeldCenter.forget (y ⟶ y)) ≅
        centralWord J ⋙ DrinfeldCenter.forget (y ⟶ y) :=
      Functor.isoWhiskerRight (centralWordIso J) (DrinfeldCenter.forget (y ⟶ y))
    have h := Functor.additive_of_iso i
    have h' := Functor.linear_of_iso k i
    exact ⟨inferInstanceAs ((positive C).ι ⋙ _).Additive,
      inferInstanceAs (((positive C).ι ⋙ _).Linear k)⟩
  map_id _ := rfl
  map_comp p q := congrArg (DrinfeldCenter.forget (y ⟶ y)).obj (centralWord_tensor J p.obj q.obj)
  map_whiskerLeft p _ _ θ := by
    change (DrinfeldCenter.forget (y ⟶ y)).map ((centralWord J).map (p.obj ◁ θ.hom)) = _
    rw [centralWord_whiskerLeft, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    rfl
  map_whiskerRight η q := by
    change (DrinfeldCenter.forget (y ⟶ y)).map ((centralWord J).map (η.hom ▷ q.obj)) = _
    rw [centralWord_whiskerRight, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    rfl

section Braided

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] {B : LinearTwoCat.{w, u} k} {y : B}
  (J : C ⥤ DrinfeldCenter (y ⟶ y))

/-- The values of words of a braided functor to the centre are braided. -/
theorem centralWord_map_braiding [J.Braided] (v w : SignedWord C) :
    (centralWord J).map (β_ v w).hom = eqToHom (centralWord_tensor J v w) ≫
      (β_ ((centralWord J).obj v) ((centralWord J).obj w)).hom ≫
        eqToHom (centralWord_tensor J w v).symm :=
  letI : BraidedCategory (MonoidalSingleObj.star (DrinfeldCenter (y ⟶ y)) ⟶
    MonoidalSingleObj.star (DrinfeldCenter (y ⟶ y))) :=
      inferInstanceAs (BraidedCategory (DrinfeldCenter (y ⟶ y)))
  letI : (toLoop J).Braided := inferInstanceAs J.Braided
  eval_map_braiding (toLoop J) v w

/-- The values of words of a functor to the centre that reverses the braiding. -/
theorem centralWord_map_braiding_inv [J.Monoidal] (hJ : ∀ a b : C,
    Functor.LaxMonoidal.μ J a b ≫ J.map (β_ b a).inv =
      (β_ (J.obj a) (J.obj b)).hom ≫ Functor.LaxMonoidal.μ J b a) (v w : SignedWord C) :
    (centralWord J).map (β_ v w).inv = eqToHom (centralWord_tensor J w v) ≫
      (β_ ((centralWord J).obj w) ((centralWord J).obj v)).hom ≫
        eqToHom (centralWord_tensor J v w).symm := by
  let _ : BraidedCategory (MonoidalSingleObj.star (DrinfeldCenter (y ⟶ y)) ⟶
    MonoidalSingleObj.star (DrinfeldCenter (y ⟶ y))) := reverseBraiding (DrinfeldCenter (y ⟶ y))
  let _ : (toLoop J).Braided :=
    { (inferInstance : (toLoop J).Monoidal) with
      braided := fun a b => by
        change Functor.LaxMonoidal.μ J a b ≫ J.map (β_ a b).hom =
          (β_ (J.obj b) (J.obj a)).inv ≫ Functor.LaxMonoidal.μ J b a
        rw [Iso.eq_inv_comp, ← reassoc_of% (hJ b a), ← Functor.map_comp, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.comp_id] }
  have e : (centralWord J).mapIso (β_ v w) = eqToIso (centralWord_tensor J v w) ≪≫
      (β_ ((centralWord J).obj w) ((centralWord J).obj v)).symm ≪≫
        eqToIso (centralWord_tensor J w v).symm := Iso.ext (eval_map_braiding (toLoop J) v w)
  exact (congrArg Iso.inv e).trans (by simp)

/-- The inverse half-braidings of words are the values of the inverse braidings. -/
theorem forget_map_braiding_inv [J.Braided] (v w : SignedWord C) :
    HEq ((DrinfeldCenter.forget (y ⟶ y)).map ((centralWord J).map (β_ v w).inv))
      (DrinfeldCenter.halfBraiding ((centralWord J).obj v)
        ((DrinfeldCenter.forget (y ⟶ y)).obj ((centralWord J).obj w))).inv := by
  refine heq_iso_inv (B := B)
    ((DrinfeldCenter.forget (y ⟶ y)).mapIso ((centralWord J).mapIso (β_ v w)))
    (DrinfeldCenter.halfBraiding ((centralWord J).obj v)
      ((DrinfeldCenter.forget (y ⟶ y)).obj ((centralWord J).obj w))) rfl rfl
    (heq_of_eq (congrArg (DrinfeldCenter.forget (y ⟶ y)).obj (centralWord_tensor J v w)))
    (heq_of_eq (congrArg (DrinfeldCenter.forget (y ⟶ y)).obj (centralWord_tensor J w v))) ?_
  change HEq ((DrinfeldCenter.forget (y ⟶ y)).map ((centralWord J).map (β_ v w).hom)) _
  rw [centralWord_map_braiding, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The half-braidings of words are the values of the inverse braidings for a functor that reverses
the braiding. -/
theorem forget_map_braiding_inv_rev [J.Monoidal] (hJ : ∀ a b : C,
    Functor.LaxMonoidal.μ J a b ≫ J.map (β_ b a).inv =
      (β_ (J.obj a) (J.obj b)).hom ≫ Functor.LaxMonoidal.μ J b a) (v w : SignedWord C) :
    HEq ((DrinfeldCenter.forget (y ⟶ y)).map ((centralWord J).map (β_ v w).inv))
      (DrinfeldCenter.halfBraiding ((centralWord J).obj w)
        ((DrinfeldCenter.forget (y ⟶ y)).obj ((centralWord J).obj v))).hom := by
  rw [centralWord_map_braiding_inv J hJ, Functor.map_comp, Functor.map_comp, eqToHom_map,
    eqToHom_map]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

end Braided

end FurtherNotions.MugerFibre
