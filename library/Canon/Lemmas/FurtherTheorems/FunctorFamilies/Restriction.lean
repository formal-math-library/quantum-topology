import Canon.Lemmas.FurtherNotions.ModuleTensor.InvertingSections

/-!
# Restriction of families of functors
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (pre curry uncurry)

noncomputable section

namespace FurtherTheorems.FunctorFamilies

open SatakeTheory SatakeTheory.SectionFamily FurtherNotions.SectionsAlong FurtherNotions.InvertingSections

variable {S T T' E K : SSet.{u}} {t : T ⟶ S} {t' : T' ⟶ S} {u : T' ⟶ T}

/-- The restricted functors, on the fibre product. -/
def restrictPairs (hu : u ≫ t = t') (E : SSet.{u}) :
    (matchedPairs (proj t (snd E T)) t' : SSet.{u}) ⟶ E ⊗ T' :=
  CartesianMonoidalCategory.lift
    (valueMap ((matchedPairs (proj t (snd E T)) t').ι ≫ fst _ _)
        ((matchedPairs (proj t (snd E T)) t').ι ≫ snd _ _ ≫ u) (by
          rw [Category.assoc, Category.assoc, Category.assoc, hu]
          exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2) ≫ fst E T)
    ((matchedPairs (proj t (snd E T)) t').ι ≫ snd _ _)

/-- Restriction of the functors from the fibres along a map over the base. -/
def restrict (hu : u ≫ t = t') (E : SSet.{u}) :
    sectionFamily t (snd E T) ⟶ sectionFamily t' (snd E T') :=
  SectionFamily.lift (restrictPairs hu E) (lift_snd _ _)

/-- Restriction lies over the base. -/
theorem restrict_proj (hu : u ≫ t = t') :
    restrict hu E ≫ proj t' (snd E T') = proj t (snd E T) :=
  rfl

/-- The values of a restricted functor. -/
theorem eval_restrict (hu : u ≫ t = t') {n : SimplexCategoryᵒᵖ}
    (x : (sectionFamily t (snd E T)).obj n) (y : T'.obj n) (h) (h') :
    eval ((restrict hu E).app n x) y h = ((eval x (u.app n y) h').1, y) :=
  eval_lift (restrictPairs hu E) (lift_snd _ _) x y h h.symm

/-- Restriction along a map that keeps Cartesian edges keeps coCartesian edges. -/
theorem isCoCartesianEdge_restrict [Quasicategory S] [Quasicategory T] [Quasicategory T']
    [Quasicategory E] (hu : u ≫ t = t') (ht : InfinityCat.IsCartesianFibration t)
    (ht' : InfinityCat.IsCartesianFibration t')
    (hc : ∀ y : T' _⦋1⦌, IsCoCartesianEdge (opFunctor.map t') (opObjEquiv.symm y) →
      IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm (u.app _ y)))
    {e : (sectionFamily t (snd E T)) _⦋1⦌} (he : IsCoCartesianEdge (proj t (snd E T)) e) :
    IsCoCartesianEdge (proj t' (snd E T')) ((restrict hu E).app _ e) :=
  IsTransport.isCoCartesianEdge (isCoCartesianFibration_op_of_isCartesianFibration ht')
    (isCoCartesianFibration_snd E T').1 fun y h hy => by
      have h' : t.app _ (u.app _ y) = (proj t (snd E T)).app _ e :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app hu _) y).trans h
      rw [eval_restrict hu e y h h']
      have h₁ := isInvertibleEdge_fst_of_isCoCartesianEdge
        (isTransport_of_isCoCartesianEdge ht (isCoCartesianFibration_snd E T) he _ h' (hc y hy))
      exact isCoCartesianEdge_snd_of_invertible h₁

end FurtherTheorems.FunctorFamilies
