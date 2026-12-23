import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ColouredTransports
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.StepClasses
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.EdgeSigns
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.Family.Proofs.LocalUniversalEdges

/-!
# The restriction to the Grassmannian as the class at a colour

A point of the Grassmannian is, forgetting its frame, a chain with roots over the identity
operation of its colour.  So the restriction of a section at the chain of one colour to the
Grassmannian has the class of the section at the colour pulled back along this morphism.

## Main definitions and results

* `LanglandsTheory.rootsOverColour`
* `LanglandsTheory.sheafClass_grassmannianRestriction`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g)
  (n : ℕ)

/-- **A point of the Grassmannian as a chain with roots over the identity of its colour.** -/
def rootsOverColour : (grassmannianGerbe k H X n).toBasedCategory ⥤ᵇ
    (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (ColourOperation.toFactorisation.obj (colourIdentity.{u} n))).toBasedCategory where
  obj A := ⟨A.obj.point, A.obj.operation_eq⟩
  map {A B} f := ⟨f.hom.hom, IsHomLift.of_fac'
    (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _) _ _ A.obj.operation_eq
    B.obj.operation_eq (f.hom.operation_eq.trans (by simp; exact (eqToHom_trans _ _).symm))⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl
  w := rfl

variable [CharZero k]

/-- **The restriction to the Grassmannian has the class at the colour.** -/
theorem sheafClass_grassmannianRestriction
    (hW : leftFibrations
      (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    {v : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v)
    (hx : (colourPart.{u} n).leaves.card = 1) :
    Prestack.sheafClass (grassmannianRestriction ⟨_, v, hv⟩ rfl) =
      HeckeAction.partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW hv
        (colourPart.{u} n) hx (rootsOverColour hR hR' n) := by
  refine HeckeAction.sheafClass_eq_partClass _ hW hv _ hx _ ?_
  let e := (Hecke.fibreSpaceIso hR hR' (isPullback_localChains k H X) hW
    (ColourOperation.toFactorisation.obj (colourIdentity.{u} n))).hom
  let D := Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (rootsOverColour hR hR' n))
  have key : grassmannianParts k H X n = (D ≫ e) ≫ Hecke.partPoint (colourPart.{u} n) := by
    let ι := (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n))).ι
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((congrArg (_ ≫ ·)
        (pullback.lift_fst _ _ _)).trans (SSet.comp_const _ _)).symm)
      rfl
    refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ ((congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _))).symm)
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans ?_
      have hb : (D ≫ e) ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
          Prestack.dgPoints.algebra (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :=
        (Category.assoc _ _ _).trans ((congrArg (D ≫ ·) (Hecke.fibreSpaceIso_hom_base hR hR'
          (isPullback_localChains k H X) hW _)).trans (Prestack.dgPointsMap_algebra _))
      refine points_hom_ext (isPullback_localChains k H X) ?_ ?_ ?_
      · have hι : D ≫ (Prestack.dgPoints _).ι ≫ fst _ _ = ι ≫ fst _ _ ≫
            Prestack.Hom.points (ClassicalPrestack.deRhamMap (rootsOverColour hR hR' n)) := by
          simp only [D, ι, Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc,
            whiskerRight_fst]
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
          ((Category.assoc _ _ _).trans (congrArg (D ≫ ·) (Hecke.fibreSpaceIso_hom_chains hR hR'
            (isPullback_localChains k H X) hW _))))).symm
        refine Eq.trans ?_ ((reassoc_of% hι) _).symm
        refine (Category.assoc _ _ _).trans (congrArg (ι ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (fst _ _ ≫ ·) ?_)))
        refine (pullback.lift_snd _ _ _).trans ?_
        refine Eq.trans ?_ ((congrArg (· ≫ nerveMap _)
          (ClassicalPrestack.isPullback_deRhamPoints (rootsOverColour hR hR' n)).w).trans
            (Category.assoc _ _ _))
        exact (Category.assoc _ _ _).symm
      · refine ((Category.assoc _ _ _).trans (congrArg (ι ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (fst _ _ ≫ ·) (RootedGrassmannianPoint.toHeckeSpace_toOperation k H X n)).trans
            (SSet.comp_const _ _))))).trans ((SSet.comp_const _ _).trans ?_)
        exact ((congrArg ((D ≫ e) ≫ ·) pullback.condition.symm).trans ((congrArg (_ ≫ ·)
          (SSet.comp_const _ _)).trans (SSet.comp_const _ _))).symm.trans
            (Category.assoc _ _ _).symm
      · refine ((Category.assoc _ _ _).trans (congrArg (ι ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (fst _ _ ≫ ·)
            (RootedGrassmannianPoint.toHeckeSpace_toAlgebras k H X n))))).trans
            (Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ toAnimated k)
                ((Category.assoc _ _ _).trans hb))))).symm)
        ext d ⟨z, hz⟩
        exact hz
    · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
        ((Category.assoc _ _ _).trans ((congrArg (D ≫ ·) (Hecke.fibreSpaceIso_hom_base hR hR'
          (isPullback_localChains k H X) hW _)).trans (Prestack.dgPointsMap_algebra _)))).symm
  refine ((homVertexEquiv _ _).symm_apply_apply _).trans ?_
  exact (congrArg (· ≫ v) key).trans ((Category.assoc _ _ _).trans rfl)

end LanglandsTheory

end
