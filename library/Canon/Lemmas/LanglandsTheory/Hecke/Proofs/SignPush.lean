import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.SheafSigns
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsOperators

/-!
# Push-forwards keep the sign of an involution of the points

Let a map of prestacks commute with actions of a monoid on dg points, and let an arrow from a tuple
of sheaves to the pullback of a sheaf be universal, so that the sheaf is the push-forward of the
product of the tuple.  If the loops of an element of square one negate one member of the tuple and
the element fixes the others, its loops negate the push-forward.

## Main results

* `LanglandsTheory.Hecke.isNegationEdge_of_isUniversalOver`: **push-forwards keep the sign**.
* `LanglandsTheory.Hecke.sectionsCentre_app_eq_id`: what is pulled back from fixed points is fixed.
-/

universe w u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry LanglandsSpectral
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry.Prestack (qcohMonoidal)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.Hecke

section Fixed

variable {M : Type w} [Monoid M] {B E K K' : SSet.{w}} (p : E ⟶ B ⊗ NFin.{w}) (a : K ⟶ B)
  (a' : K' ⟶ B) (G' : K' ⊗ nerve (SingleObj M) ⟶ K')
  (hG' : CartesianMonoidalCategory.lift (𝟙 K') (SSet.const (MonoidAction.basePoint M)) ≫ G' = 𝟙 K')
  (hGa' : G' ≫ a' = fst _ _ ≫ a')

/-- A monoid that does not move the points fixes the sections. -/
theorem sectionsCentre_fst (m : M) (s : SectionsHo p a) :
    (sectionsCentre p a (fst K (nerve (SingleObj M))) (lift_fst _ _) rfl m).app s = 𝟙 s := by
  obtain ⟨(s : (sectionsOn p a) _⦋0⦌), rfl⟩ := HomotopyCategory.mk_surjective s
  have h : sectionsAction p a (fst K (nerve (SingleObj M))) (lift_fst _ _) rfl = fst _ _ := by
    rw [← cancel_mono (coCartesianSections p (a ▷ NFin.{w})).ι, sectionsAction,
      SSet.Subcomplex.lift_ι]
    refine (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [lift_fst, Category.assoc]
      refine MonoidalClosed.uncurry_injective ?_
      rw [sectionsActionFamily, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left]
      have e : movePoint p a (fst K (nerve (SingleObj M))) = K ◁ fst _ _ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [movePoint]
      rw [e]
      simp only [MonoidalClosed.uncurry_natural_left]
    · rw [lift_snd, Category.assoc]
  have key : ∀ (W : sectionsOn p a ⊗ nerve (SingleObj M) ⟶ sectionsOn p a) hW, W = fst _ _ →
      (MonoidAction.toCatCenter W hW m).app (HomotopyCategory.mk s) = 𝟙 _ := by
    rintro W hW rfl
    refine (MonoidAction.toCatCenter_app _ _ m s).trans ?_
    refine Eq.trans ?_ (HomotopyCategory.homMk_id _)
    exact congrArg HomotopyCategory.homMk (Truncated.Edge.ext rfl)
  exact key _ _ h

/-- **What is pulled back from fixed points is fixed.** -/
theorem sectionsCentre_app_eq_id (f : K' ⟶ K) (hf : f ≫ a = a') (hfix : G' ≫ f = fst _ _ ≫ f)
    (m : M) (s : SectionsHo p a) :
    (sectionsCentre p a' G' hG' hGa' m).app ((sectionsFunctor p f hf).obj s) = 𝟙 _ := by
  rw [← sectionsFunctor_map_centre p a (fst _ _) (lift_fst _ _) rfl G' hG' hGa' f hf
    ((whiskerRight_fst _ _).trans hfix.symm) m s, sectionsCentre_fst, CategoryTheory.Functor.map_id]

end Fixed

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k} (h : X ⟶ Y)
  {M : Type (u + 1)} [Monoid M]
  (G : (Prestack.dgPoints X : SSet.{u + 1}) ⊗ nerve (SingleObj M) ⟶ Prestack.dgPoints X)
  (hG : CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (MonoidAction.basePoint M)) ≫ G = 𝟙 _)
  (hGa : G ≫ Prestack.dgPoints.algebra X = fst _ _ ≫ Prestack.dgPoints.algebra X)
  (G' : (Prestack.dgPoints Y : SSet.{u + 1}) ⊗ nerve (SingleObj M) ⟶ Prestack.dgPoints Y)
  (hG' : CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (MonoidAction.basePoint M)) ≫ G' = 𝟙 _)
  (hGa' : G' ≫ Prestack.dgPoints.algebra Y = fst _ _ ≫ Prestack.dgPoints.algebra Y)

attribute [local instance] quasicategory_sheaves preadditiveSheaves preadditiveSheafColours
  monoidalPreadditive_sheafColours

omit [Quasicategory (DGAlgebra k)] in
/-- Pullback of sections on dg points is pullback of sheaves. -/
theorem sectionsPullback_dgPointsMap :
    sectionsPullback (moduleFamilyProj k) (Prestack.dgPointsMap h)
        (Prestack.dgPointsMap_algebra h) = Prestack.pullback h :=
  (coCartesianSectionsRestrict_eqToHom (moduleFamilyProj k) (Prestack.dgPointsMap h)
    (Prestack.dgPointsMap_algebra h)).symm.trans (by
      rw [Prestack.pullback]
      refine congrArg (_ ≫ ·) ?_
      change _ = (Subcomplex.homOfLE _ : _ ⟶ sectionsOn _ _)
      rw [← cancel_mono (coCartesianSections (moduleFamilyProj k)
        (Prestack.dgPoints.algebra X ▷ NFin.{u + 1})).ι, eqToHom_coCartesianSections_ι (by
          rw [← MonoidalCategory.comp_whiskerRight, Prestack.dgPointsMap_algebra])]
      exact (SSet.Subcomplex.homOfLE_ι _).symm)

/-- Pullback of sheaves is additive on monoidal homotopy categories. -/
theorem additive_sectionsOperatorMap :
    (colourFunctor (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))
      (isOperatorCategory_homotopyIndex (qcohMonoidal hm X))
      (sectionsOperatorMap hm (Prestack.dgPointsMap h)
        (Prestack.dgPointsMap_algebra h))).Additive := by
  have key : ∀ (f : (qcohMonoidal hm Y).total ⟶ (qcohMonoidal hm X).total)
      (hf : IsSymmetricMonoidalFunctor (qcohMonoidal hm Y) (qcohMonoidal hm X) f),
      f = Prestack.pullback h →
      (colourFunctor (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))
        (isOperatorCategory_homotopyIndex (qcohMonoidal hm X)) (ofSymMon hf)).Additive := by
    rintro f hf rfl
    exact additive_pullbackColours hm h
  exact key _ (isSymMonFunctor_sectionsPullback hm _ _) (sectionsPullback_dgPointsMap h)

include hG' hGa' in
/-- **Push-forwards keep the sign**: along a map that commutes with the actions, a universal arrow
from a tuple with one member negated by the loops and the others fixed to the pullback of a sheaf
makes the loops negate that sheaf. -/
theorem isNegationEdge_of_isUniversalOver
    (heq : Prestack.dgPointsMap h ▷ nerve (SingleObj M) ≫ G' = G ≫ Prestack.dgPointsMap h)
    {m : M} (hm2 : m * m = 1) {n : ℕ}
    {x : SectionsHo (moduleFamilyProj k) (Prestack.dgPoints.algebra X)}
    (z : Fin n → (Prestack.QCoh X : SSet.{u + 1}) _⦋0⦌)
    {π : ∀ i, x ⟶ ((sheafToColours hm X).obj (SSet.hoObj (z i))).1}
    (hπ : IsOperatorTuple (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X)) π)
    (hx : (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X)).obj x = FinPtd.of n)
    {φ : FinPtd.of.{u + 1} n ⟶ FinPtd.of 1} (hφ : ∀ i : Fin n, φ i = some (0 : Fin 1))
    (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (θ : x ⟶ (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap h)
      (Prestack.dgPointsMap_algebra h)).obj ((sheafToColours hm Y).obj (SSet.hoObj F)).1)
    (hθ : (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X)).IsHomLift φ θ)
    (hu : IsUniversalOver (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X))
      (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra Y))
      (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap h)
        (Prestack.dgPointsMap_algebra h)) φ (𝟙 (FinPtd.of.{u + 1} 1)) θ)
    (j : Fin n)
    (hj : ∀ v, Prestack.IsNegationEdge ((Prestack.dgPoints.algebra X).app _ v)
      ((Prestack.sectionMap X (z j)).app _ v)
      ((Prestack.sectionMap X (z j)).app _ (pointLoop X G m v)))
    (hne : ∀ i, i ≠ j → (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra X) G hG
      hGa m).app ((sheafToColours hm X).obj (SSet.hoObj (z i))).1 = 𝟙 _)
    (v : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Prestack.IsNegationEdge ((Prestack.dgPoints.algebra Y).app _ v)
      ((Prestack.sectionMap Y F).app _ v)
      ((Prestack.sectionMap Y F).app _ (pointLoop Y G' m v)) := by
  have := additive_sectionsOperatorMap hm h
  refine (transHom_eq_neg_iff Y G' hG' hGa' hm hm2 F).1 ?_ v
  exact transHom_eq_neg_of_isUniversalOver (isOperatorCategory_homotopyIndex (qcohMonoidal hm X))
    (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra X) G hG hGa m)
    (sectionsIndex_map_centre _ _ G hG hGa m)
    (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))
    (sectionsOperatorMap hm (Prestack.dgPointsMap h) (Prestack.dgPointsMap_algebra h))
    (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra Y) G' hG' hGa' m)
    (sectionsIndex_map_centre _ _ G' hG' hGa' m)
    (fun b => sectionsFunctor_map_centre _ _ G' hG' hGa' G hG hGa _ _ heq m b)
    hπ hx hφ θ hθ hu j ((transHom_eq_neg_iff X G hG hGa hm hm2 (z j)).2 hj) hne

end LanglandsTheory.Hecke

end
