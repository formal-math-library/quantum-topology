import Canon.Lemmas.HigherFusion.FusionTwo.MovedIdentity
import Canon.Lemmas.HigherFusion.FusionTwo.SignedWords
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Tensor

/-!
# Copies of objects of a braided fusion category

The objects of a braided fusion category `A` with Müger centre `sVect` can be given other names,
with several names for each.  If the names are pairs of an object and a word, maps of words act on
the category by equivalences that are isomorphic to the identity, and an involution of the identity
functor lets signed words act.

## Main definitions

* `HigherFusion.SVectNondegenerate.renamed`: the category with other names for the objects.
* `HigherFusion.SVectNondegenerate.wordFunctor`: the action of the maps of signed words.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat Monoidal

namespace HigherFusion.SVectNondegenerate

variable {k : Type u} [Field k] {A : Type v} [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] [IsFusion k A]

section Names

variable {N : Type u} (r : N → A) [(inducedFunctor r).EssSurj]

instance : (inducedFunctor r).IsEquivalence where

/-- The category with names `N` for its objects. -/
abbrev Renamed : Type u := Transported (inducedFunctor r).asEquivalence.symm

/-- The addition of morphisms. -/
abbrev preadditiveRenamed : Preadditive (Renamed r) :=
  inferInstanceAs (Preadditive (InducedCategory A r))

attribute [local instance] preadditiveRenamed

variable (k) in
/-- The multiplication of morphisms by scalars. -/
abbrev linearRenamed : Linear k (Renamed r) := inferInstanceAs (Linear k (InducedCategory A r))

attribute [local instance] linearRenamed

/-- The choice of a name for each object. -/
noncomputable abbrev rename : A ≌ Renamed r :=
  equivalenceTransported (inducedFunctor r).asEquivalence.symm

instance : (rename r).functor.Additive :=
  have : (inducedFunctor r).asEquivalence.functor.Additive :=
    inferInstanceAs (inducedFunctor r).Additive
  inferInstanceAs (inducedFunctor r).asEquivalence.inverse.Additive

instance : (rename r).functor.Linear k :=
  have : (inducedFunctor r).asEquivalence.functor.Linear k :=
    inferInstanceAs ((inducedFunctor r).Linear k)
  inferInstanceAs ((inducedFunctor r).asEquivalence.inverse.Linear k)

variable (e : (SuperVec k).1 ⥤ A) [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  (he : e.essImage = mugerCenter A)

/-- A braided fusion category with Müger centre `sVect`, with names `N` for its objects. -/
noncomputable def renamed : SVectNondegenerate k where
  carrier := Renamed r
  isFusion := IsFusion.of_equivalence k (rename r)
  embedding := e ⋙ (rename r).functor
  embedding_linear := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  essImage_embedding := by
    ext X
    constructor
    · rintro ⟨V, ⟨i⟩⟩
      exact (mugerCenter _).prop_of_iso i
        (mugerCenter_map_of_essSurj (rename r).functor (he ▸ e.obj_mem_essImage V))
    · intro hX
      obtain ⟨V, ⟨i⟩⟩ : e.essImage ((rename r).inverse.obj X) :=
        he ▸ mugerCenter_map_of_essSurj (rename r).inverse hX
      exact ⟨V, ⟨(rename r).functor.mapIso i ≪≫ (rename r).counitIso.app X⟩⟩

end Names

section Words

variable {D : Type u} {G : D → A} [(inducedFunctor fun X : D × List Bool => G X.1).EssSurj]
  {e : (SuperVec k).1 ⥤ A} [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  {he : e.essImage = mugerCenter A}

variable (G e he) in
/-- The category with a copy of each object for every word. -/
noncomputable abbrev copies : SVectNondegenerate k :=
  renamed (fun X : D × List Bool => G X.1) e he

/-- The copy of an object for another word. -/
def copy (X : (copies G e he).carrier) (w : List Bool) : (copies G e he).carrier := (X.1, w)

/-- The copies of an object are isomorphic. -/
def copyIso (X : (copies G e he).carrier) (w : List Bool) : X ≅ copy X w :=
  InducedCategory.isoMk (F := fun X : D × List Bool => G X.1) (X := X) (Y := (X.1, w))
    (Iso.refl (G X.1))

theorem copyIso_comp (X : (copies G e he).carrier) (w w' : List Bool) :
    (copyIso X w).hom ≫ (copyIso (copy X w) w').hom = (copyIso X w').hom :=
  InducedCategory.hom_ext (Category.id_comp _)

/-- A sign, in the universe of the category. -/
abbrev sign (z : Parity.{w}) : Parity.{u} := ⟨z.down⟩

/-- A map of words with signs, as isomorphisms of copies. -/
noncomputable def wordIso (θ : IdInvolution (copies G e he).carrier)
    (m : List Bool → List Bool × Parity.{w}) (X : (copies G e he).carrier) :
    X ≅ copy X (m X.2).1 where
  hom := θ.pow (sign (m X.2).2) X ≫ (copyIso X (m X.2).1).hom
  inv := (copyIso X (m X.2).1).inv ≫ θ.pow (sign (m X.2).2) X
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, θ.pow_comp_pow, Parity.mul_self, θ.pow_one]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (θ.pow _ X), θ.pow_comp_pow, Parity.mul_self,
      θ.pow_one, Category.id_comp, Iso.inv_hom_id]

/-- The action of the maps of words with signs. -/
noncomputable def wordFunctor (θ : IdInvolution (copies G e he).carrier) :
    SignedWords.{w} ⥤ SVectNondegenerate k where
  obj _ := copies G e he
  map m := move (wordIso θ m)
  map_id _ := by
    refine Eq.trans (congrArg (move (f := fun X => X)) (funext fun X => Iso.ext ?_)) move_refl
    exact (congrArg (· ≫ _) (θ.pow_one X)).trans (Category.id_comp _)
  map_comp m n := by
    refine Eq.trans ?_ (move_comp _ _).symm
    refine congrArg (move (f := fun X => copy (copy X (m X.2).1) (n (m X.2).1).1))
      (funext fun X => Iso.ext ?_)
    have h := θ.pow_naturality (sign (n (m X.2).1).2) (copyIso X (m X.2).1).hom
    change θ.pow (sign (m X.2).2 * sign (n (m X.2).1).2) X ≫ (copyIso X (n (m X.2).1).1).hom =
      (θ.pow (sign (m X.2).2) X ≫ (copyIso X (m X.2).1).hom) ≫
        θ.pow (sign (n (m X.2).1).2) _ ≫ (copyIso _ (n (m X.2).1).1).hom
    rw [← θ.pow_comp_pow, Category.assoc, Category.assoc, reassoc_of% h, copyIso_comp]
    rfl

/-- The change of all signs acts as the parity if the involution extends that of `sVect`. -/
theorem wordFunctor_map_signs (θ : MonoidalInvolution (copies G e he).carrier)
    (hθ : ∀ V, θ.toIdInvolution.app ((copies G e he).embedding.obj V) =
      (copies G e he).embedding.map ((parity k).toIdInvolution.app V)) (X : SignedWords.{w}) :
    (wordFunctor θ.toIdInvolution).map (SignedWords.signs.app X) =
      parityAction.app (copies G e he) := by
  refine Eq.trans (congrArg (move (f := fun X => X)) (funext fun X => Iso.ext ?_))
    (move_natIso θ hθ)
  exact (Category.comp_id _).trans (θ.toIdInvolution.pow_odd X)

end Words

end HigherFusion.SVectNondegenerate
