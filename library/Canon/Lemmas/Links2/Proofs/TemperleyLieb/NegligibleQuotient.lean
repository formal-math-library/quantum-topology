import Canon.Lemmas.CategoryTheory.KaroubiMonoidal
import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Monoidal
import Canon.Lemmas.TemperleyLieb.EnvelopeFusion
import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.NegligibleQuotient
import Canon.TemperleyLieb.FusionCategory
import Canon.TemperleyLieb.Negligible

/-!
# The Temperley–Lieb category modulo negligible morphisms

The quotient of the Temperley–Lieb category by its negligible morphisms that the proofs use is
isomorphic to the official one, over every commutative ring and for every loop value. The official
Temperley–Lieb fusion category, over the complex numbers, has more objects: the quotient of the
proofs is the full monoidal subcategory on the numbers of points, and every object is a direct
summand of a finite direct sum of such.

## Main results

* `quotientToOfficial`: the linear equivalence with the official quotient.
* `toFusionCat`, `toFusionCatMonoidal`: the full monoidal embedding in the official fusion category.
* `exists_retract_toFusionCat`: the objects of the fusion category.
-/

noncomputable section

namespace Published2.Links.TemperleyLieb

open CategoryTheory MonoidalCategory Canon

universe u

section Quotient

variable {R : Type u} [CommRing R] (δ : R)

/-- Two morphisms of the Temperley–Lieb category of the proofs are congruent modulo negligible ones
exactly when their images in the official category are. -/
theorem negligibleRel_iff {X Y : TLCat δ} (f g : X ⟶ Y) :
    TL.negligibleRel δ f g ↔
      TemperleyLiebB.negligibleRel R δ ((toOfficial δ).map f) ((toOfficial δ).map g) := by
  refine (isNegligible_iff (f - g)).trans ?_
  rw [Functor.map_sub]
  rfl

/-- The functor from the quotient of the Temperley–Lieb category of the proofs by its negligible
morphisms to the official quotient that keeps the number of points and the arcs. -/
def quotientToOfficial :
    TL.NegligibleQuotient δ ⥤ CategoryTheory.Quotient (TemperleyLiebB.negligibleRel R δ) :=
  CategoryTheory.Quotient.lift _ (toOfficial δ ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ f g h => CategoryTheory.Quotient.sound _ ((negligibleRel_iff δ f g).1 h)

/-- The projections onto the two quotients commute with the isomorphism of the two Temperley–Lieb
categories. -/
theorem negligibleFunctor_comp_quotientToOfficial :
    TL.negligibleFunctor δ ⋙ quotientToOfficial δ =
      toOfficial δ ⋙ CategoryTheory.Quotient.functor _ :=
  CategoryTheory.Quotient.lift_spec _ _ _

instance : (quotientToOfficial δ).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := (TL.negligibleFunctor δ).map_surjective (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := (TL.negligibleFunctor δ).map_surjective (X := X.as) (Y := Y.as) g
    exact (toOfficial δ ⋙ CategoryTheory.Quotient.functor
      (TemperleyLiebB.negligibleRel R δ)).map_add (f := f) (g := g)

instance : (quotientToOfficial δ).Linear R where
  map_smul {X Y} f r := by
    obtain ⟨f, rfl⟩ := (TL.negligibleFunctor δ).map_surjective (X := X.as) (Y := Y.as) f
    exact congrArg (CategoryTheory.Quotient.functor (TemperleyLiebB.negligibleRel R δ)).map
      ((toOfficial δ).map_smul r f)

instance : (quotientToOfficial δ).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨f, rfl⟩ := (TL.negligibleFunctor δ).map_surjective (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := (TL.negligibleFunctor δ).map_surjective (X := X.as) (Y := Y.as) g
    exact CategoryTheory.Quotient.sound _ ((negligibleRel_iff δ f g).2
      ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h))

instance : (quotientToOfficial δ).Full where
  map_surjective {X Y} f := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    obtain ⟨f, rfl⟩ := (toOfficial δ).map_surjective (X := X.as) (Y := Y.as) f
    exact ⟨(TL.negligibleFunctor δ).map f, rfl⟩

/-- The functor from the quotient of the proofs to the official one is bijective on objects. -/
theorem quotientToOfficial_obj_bijective : Function.Bijective (quotientToOfficial δ).obj := by
  refine ⟨fun X Y h => ?_, fun Y => ?_⟩
  · exact congrArg CategoryTheory.Quotient.mk
      ((toOfficial_obj_bijective δ).1 (congrArg CategoryTheory.Quotient.as h))
  · obtain ⟨X, hX⟩ := (toOfficial_obj_bijective δ).2 Y.as
    exact ⟨(TL.negligibleFunctor δ).obj X, congrArg CategoryTheory.Quotient.mk hX⟩

/-- The quotient of the Temperley–Lieb category of the proofs by its negligible morphisms is
equivalent to the official one, by a linear functor that is bijective on objects. -/
instance : (quotientToOfficial δ).IsEquivalence where
  essSurj := ⟨fun Y => (quotientToOfficial_obj_bijective δ).2 Y |>.imp fun _ h => ⟨eqToIso h⟩⟩

end Quotient

section FusionCategory

open TemperleyLiebB (fusionCat)

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon CategoryTheory.Mat_.embeddingFunctorMonoidal

variable (A : ℂ)

/-- The functor from the Temperley–Lieb category of the proofs to the official fusion category that
sends a number of points to its class. -/
def toFusionCatAux : TLCat (fusionCat.loopValue A) ⥤ fusionCat A :=
  toOfficial _ ⋙ Idempotents.toKaroubi _ ⋙
    TemperleyLiebB.envelopeFunctor (fusionCat.negligible ℂ (fusionCat.loopValue A))

instance : (toFusionCatAux A).Monoidal :=
  inferInstanceAs (toOfficial _ ⋙ Idempotents.toKaroubi _ ⋙ Mat_.embedding _ ⋙
    (fusionCat.negligible ℂ (fusionCat.loopValue A)).quotientFunctor).Monoidal

instance : (toFusionCatAux A).Full :=
  inferInstanceAs (toOfficial _ ⋙ Idempotents.toKaroubi _ ⋙
    TemperleyLiebB.envelopeFunctor (fusionCat.negligible ℂ (fusionCat.loopValue A))).Full

/-- Two morphisms of the Temperley–Lieb category of the proofs have the same class in the official
fusion category exactly when they are congruent modulo negligible morphisms. -/
theorem toFusionCatAux_map_eq_iff {X Y : TLCat (fusionCat.loopValue A)} (f g : X ⟶ Y) :
    (toFusionCatAux A).map f = (toFusionCatAux A).map g ↔ TL.negligibleRel _ f g :=
  (TemperleyLiebB.envelopeFunctor_map_eq_iff (fusionCat.negligible ℂ (fusionCat.loopValue A))
    (fun F => TemperleyLiebB.forall_sum_markovTrace_comp_eq_zero_iff F) _ _).trans
    (negligibleRel_iff _ f g).symm

/-- The functor from the quotient of the Temperley–Lieb category of the proofs by its negligible
morphisms to the official fusion category with the same loop value. -/
def toFusionCat : TL.NegligibleQuotient (fusionCat.loopValue A) ⥤ fusionCat A :=
  CategoryTheory.Quotient.lift _ (toFusionCatAux A) fun _ _ f g h =>
    (toFusionCatAux_map_eq_iff A f g).2 h

/-- The functor to the official fusion category is monoidal. -/
instance toFusionCatMonoidal : (toFusionCat A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso (toFusionCatAux A)
      μIso := fun X Y => Functor.Monoidal.μIso (toFusionCatAux A) X.as Y.as
      μIso_hom_natural_left := by
        rintro X Y ⟨f⟩ X'
        exact Functor.LaxMonoidal.μ_natural_left (F := toFusionCatAux A) f X'.as
      μIso_hom_natural_right := by
        rintro X Y X' ⟨f⟩
        exact Functor.LaxMonoidal.μ_natural_right (F := toFusionCatAux A) X'.as f
      associativity := fun X Y Z =>
        Functor.LaxMonoidal.associativity (F := toFusionCatAux A) X.as Y.as Z.as
      left_unitality := fun X => Functor.LaxMonoidal.left_unitality (F := toFusionCatAux A) X.as
      right_unitality := fun X => Functor.LaxMonoidal.right_unitality (F := toFusionCatAux A) X.as }

instance : (toFusionCat A).Full where
  map_surjective {X Y} f := by
    obtain ⟨f, rfl⟩ := (toFusionCatAux A).map_surjective (X := X.as) (Y := Y.as) f
    exact ⟨(TL.negligibleFunctor _).map f, rfl⟩

instance : (toFusionCat A).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨f, rfl⟩ := (TL.negligibleFunctor _).map_surjective (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := (TL.negligibleFunctor _).map_surjective (X := X.as) (Y := Y.as) g
    exact CategoryTheory.Quotient.sound _ ((toFusionCatAux_map_eq_iff A f g).1 h)

instance : (toFusionCat A).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := (TL.negligibleFunctor _).map_surjective (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := (TL.negligibleFunctor _).map_surjective (X := X.as) (Y := Y.as) g
    exact (toOfficial _ ⋙ Idempotents.toKaroubi _ ⋙ TemperleyLiebB.envelopeFunctor
      (fusionCat.negligible ℂ (fusionCat.loopValue A))).map_add (f := f) (g := g)

instance : (toFusionCat A).Linear ℂ where
  map_smul {X Y} f r := by
    obtain ⟨f, rfl⟩ := (TL.negligibleFunctor _).map_surjective (X := X.as) (Y := Y.as) f
    refine Eq.trans ?_ (TemperleyLiebB.envelopeFunctor_map_smul
      (fusionCat.negligible ℂ (fusionCat.loopValue A)) r
      ((Idempotents.toKaroubi _).map ((toOfficial _).map f)))
    exact congrArg (fun h => (TemperleyLiebB.envelopeFunctor
      (fusionCat.negligible ℂ (fusionCat.loopValue A))).map ((Idempotents.toKaroubi _).map h))
      ((toOfficial _).map_smul r f)

/-- Every object of the official fusion category is a direct summand of a finite direct sum of
objects in the image of the quotient of the proofs: its identity is a finite sum of maps through
such objects. -/
theorem exists_retract_toFusionCat (Y : fusionCat A) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → TL.NegligibleQuotient (fusionCat.loopValue A))
      (p : ∀ i, Y ⟶ (toFusionCat A).obj (X i)) (q : ∀ i, (toFusionCat A).obj (X i) ⟶ Y),
      ∑ i, p i ≫ q i = 𝟙 Y := by
  let I := fusionCat.negligible ℂ (fusionCat.loopValue A)
  let M : Mat_ (Idempotents.Karoubi (TemperleyLiebB.TLCat ℂ (fusionCat.loopValue A))) := Y.as
  refine ⟨M.ι, inferInstance, fun i => (TL.negligibleFunctor _).obj (TLCat.of _ (M.X i).X),
    fun i => TemperleyLiebB.quotientProj I M i ≫
      (TemperleyLiebB.envelopeFunctor I).map (M.X i).decompId_i,
    fun i => (TemperleyLiebB.envelopeFunctor I).map (M.X i).decompId_p ≫
      TemperleyLiebB.quotientIncl I M i, ?_⟩
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (TemperleyLiebB.sum_quotientProj_quotientIncl I M)
  have h : (TemperleyLiebB.envelopeFunctor I).map (M.X i).decompId_i ≫
      (TemperleyLiebB.envelopeFunctor I).map (M.X i).decompId_p = 𝟙 _ := by
    rw [← Functor.map_comp, ← Idempotents.Karoubi.decompId, CategoryTheory.Functor.map_id]
  exact (Category.assoc _ _ _).trans (congrArg (TemperleyLiebB.quotientProj I M i ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))))

end FusionCategory

end Published2.Links.TemperleyLieb
