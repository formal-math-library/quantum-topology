import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWhisker
import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWindows

/-!
# Composites of graded classes as families of classes

An equation between the composites of the two bracketings in the category of graded classes is an
equation of families of classes: the families pulled back and multiplied, carried over by the
comparisons of inverse images and external products.

## Main results

* `LanglandsSatake.AssociatorSystem.gradedComp_eq_of_comp_eq`
* `LanglandsSatake.PullbackSystem.classHom_inj`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)]

open PullbackSystem PullbackSystem.Classes

namespace PullbackSystem

theorem classHom_inj [∀ P, EnoughInjectives (M P)] {Φ : PullbackSystem M} {P W : V} {μ : P ⟶ W}
    {Z : M W} {K : M P} {x y : ∀ n, Ext ((Φ.pull μ).obj Z) K n} {hx : IsEven x} {hy : IsEven y}
    (h : classHom μ x hx = classHom μ y hy) : x = y :=
  eq_of_heq (Hom.mk.inj h).2

end PullbackSystem

namespace AssociatorSystem

variable [∀ P, EnoughInjectives (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  (N : AssociatorSystem E) {P Q R U V' W : V} {μPQ : (E.tensor.obj P).obj Q ⟶ U}
  {μUR : (E.tensor.obj U).obj R ⟶ W} {μQR : (E.tensor.obj Q).obj R ⟶ V'}
  {μPV : (E.tensor.obj P).obj V' ⟶ W}
  (hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPV = E.tmap μPQ (𝟙 R) ≫ μUR)
  {MP : M P} {MQ : M Q} {MR : M R} {MU : M U} {MV : M V'} {MW MW' : M W}
  {x : ∀ i, Ext ((Φ.pull μPQ).obj MU) (((E.ext P Q).obj MP).obj MQ) i} (hx : IsEven x)
  {y : ∀ i, Ext ((Φ.pull μUR).obj MW) (((E.ext U R).obj MU).obj MR) i} (hy : IsEven y)
  {x' : ∀ i, Ext ((Φ.pull μQR).obj MV) (((E.ext Q R).obj MQ).obj MR) i} (hx' : IsEven x')
  {y' : ∀ i, Ext ((Φ.pull μPV).obj MW') (((E.ext P V').obj MP).obj MV) i} (hy' : IsEven y')
  (α : MW ⟶ MW')

/-- **Equal composites of classes give equal products of families.** -/
theorem gradedComp_eq_of_comp_eq
    (h : (classHom μUR y hy : (⟨W, MW⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
        E.prodHom (classHom μPQ x hx : (⟨U, MU⟩ : Φ.Classes) ⟶ ⟨_, _⟩)
          (𝟙 (⟨R, MR⟩ : Φ.Classes)) =
      (Φ.moduleMap W).map α ≫ (classHom μPV y' hy' : (⟨W, MW'⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
        E.prodHom (𝟙 (⟨P, MP⟩ : Φ.Classes))
          (classHom μQR x' hx' : (⟨V', MV⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
            N.assoc ⟨P, MP⟩ ⟨Q, MQ⟩ ⟨R, MR⟩) :
    gradedComp (gradedPre ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app MW)
        (gradedPost (gradedMap (Φ.pull (E.tmap μPQ (𝟙 R))) y) ((E.thetaLeft μPQ MR).app MU)))
        (gradedMap ((E.ext _ R).flip.obj MR) x) =
      gradedPre ((Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)).map α ≫
          (Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPV) _ hμ).app MW')
        (gradedPost (gradedMap (Φ.pull (N.assocV P Q R))
          (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μQR) μPV _ rfl).app MW')
            (gradedPost (gradedMap (Φ.pull (E.tmap (𝟙 P) μQR)) y')
              ((E.thetaRight μQR MP).app MV))) (gradedMap ((E.ext P _).obj MP) x')))
          (N.assocM MP MQ MR)) := by
  replace h := h.trans (congrArg (fun z => (Φ.moduleMap W).map α ≫ z)
    (Category.assoc _ _ _).symm)
  set q := (classHom μPV y' hy' : (⟨W, MW'⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
    E.prodHom (𝟙 (⟨P, MP⟩ : Φ.Classes))
      (classHom μQR x' hx' : (⟨V', MV⟩ : Φ.Classes) ⟶ ⟨_, _⟩) with hq
  have hl : Hom.cls ((classHom μUR y hy : (⟨W, MW⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
      E.prodHom (classHom μPQ x hx : (⟨U, MU⟩ : Φ.Classes) ⟶ ⟨_, _⟩)
        (𝟙 (⟨R, MR⟩ : Φ.Classes))) =
      gradedComp (gradedPre ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app MW)
        (gradedPost (gradedMap (Φ.pull (E.tmap μPQ (𝟙 R))) y) ((E.thetaLeft μPQ MR).app MU)))
        (gradedMap ((E.ext _ R).flip.obj MR) x) := by
    refine Eq.trans (b := gradedComp (gradedPre ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app MW)
      (gradedMap (Φ.pull (E.tmap μPQ (𝟙 R))) y)) (Hom.cls (E.prodHom
        (classHom μPQ x hx : (⟨U, MU⟩ : Φ.Classes) ⟶ ⟨_, _⟩) (𝟙 (⟨R, MR⟩ : Φ.Classes))))) rfl ?_
    rw [E.cls_prodHom_id_right μPQ hx MR]
    exact (gradedPost_gradedComp _ _ _).symm.trans
      (congrArg (gradedComp · _) (gradedPre_gradedPost _ _ _))
  have hr : Hom.cls q =
      gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μQR) μPV _ rfl).app MW')
        (gradedPost (gradedMap (Φ.pull (E.tmap (𝟙 P) μQR)) y')
          ((E.thetaRight μQR MP).app MV))) (gradedMap ((E.ext P _).obj MP) x') := by
    refine Eq.trans (b := gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μQR) μPV _ rfl).app MW')
      (gradedMap (Φ.pull (E.tmap (𝟙 P) μQR)) y')) (Hom.cls (E.prodHom (𝟙 (⟨P, MP⟩ : Φ.Classes))
        (classHom μQR x' hx' : (⟨V', MV⟩ : Φ.Classes) ⟶ ⟨_, _⟩)))) rfl ?_
    rw [E.cls_prodHom_id_left μQR hx' MP]
    exact (gradedPost_gradedComp _ _ _).symm.trans
      (congrArg (gradedComp · _) (gradedPre_gradedPost _ _ _))
  rw [← hl, ← hr]
  have e : q ≫ N.assoc ⟨P, MP⟩ ⟨Q, MQ⟩ ⟨R, MR⟩ =
      classHom (E.tmap μPQ (𝟙 R) ≫ μUR)
        (gradedPre ((Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPV) _ hμ).app MW')
          (gradedPost (gradedMap (Φ.pull (N.assocV P Q R)) (Hom.cls q)) (N.assocM MP MQ MR)))
        (((Hom.even q).gradedMap _).gradedPost _ |>.gradedPre _) := by
    refine Hom.ext' hμ ?_
    change gradedComp (gradedPre _ (gradedMap _ (Hom.cls q))) (gradedOf _) = gradedPre _ _
    refine (gradedComp_gradedOf _ _).trans ((gradedPre_gradedPost _ _ _).trans ?_)
    refine Eq.trans ?_ (gradedPre_gradedPre _ _ _).symm
    exact congrArg (gradedPre · _) (Φ.compMap_congr _ _ rfl hμ MW')
  replace h := h.trans ((congrArg (fun z => (Φ.moduleMap W).map α ≫ z) e).trans
    (moduleMap_comp_classHom _ _ _))
  rw [← gradedPre_gradedPre]
  exact eq_of_heq (Hom.mk.inj h).2

end AssociatorSystem

end LanglandsSatake

end
