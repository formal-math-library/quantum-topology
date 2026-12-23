import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.FurtherTheory.SheafColimits.Sheaves
import Canon.Lemmas.InfinityCat.FunctorModule.Map
import Canon.Lemmas.LanglandsTheory.HalfTwist.NegatedSection
import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.LanglandsStatement.HalfTwistedColimits
import Canon.Lemmas.LanglandsStatement.HalfTwistedModule.Submodule
import Canon.Lemmas.FurtherNotions.SelfModule.ActionFunctors

/-!
# Fibres of half-twisted D-modules

Taking the fibre at a point of the gerbe is a functor from half-twisted D-modules to complexes that
is linear over complexes.  For a trivial line on the final prestack it has the ground ring as a
value.

## Main results

* `LanglandsStatement.isVectLinear_fibre`
* `LanglandsStatement.exists_point_halfTwisted_fibre_iso`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry FurtherNotions LanglandsTheory

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **The fibre of half-twisted D-modules at a point is linear over complexes.** -/
theorem isVectLinear_fibre (x : Prestack.point k ⟶ (squareRootGerbe L).deRham) :
    IsVectLinear ((halfTwisted L).ι ≫ Prestack.underlyingPullback x) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let Z := (squareRootGerbe L).deRham
  let f := Prestack.pullback (Prestack.toPoint Z)
  let M : SSet.{u + 1} := functorModule (Prestack.qcohProj Z) f
  have hV := Prestack.isSymmetricMonoidal_qcohProj hq (Prestack.point k)
  have hB := Prestack.isSymmetricMonoidal_qcohProj hq Z
  have hf := Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint Z)
  have hx := Prestack.isSymMonFunctor_pullback hq x
  have hfx : f ≫ Prestack.pullback x = 𝟙 _ := by
    rw [← Prestack.pullback_comp, ← Prestack.pullback_id]
    exact congrArg Prestack.pullback (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      ((Category.comp_id _).symm.trans ((Over.w _).trans ((Over.w _).symm.trans
        (Category.comp_id _))))))
  let Λ : (halfTwistedModule L : SSet.{u + 1}) ⟶
      selfModule (Prestack.qcohProj (Prestack.point k)) :=
    (halfTwistedModule L).ι ≫ Limits.pullback.fst (selfModule.toAlgebra (Prestack.qcohProj Z)) f ≫
      selfModule.map hx
  have hb : Λ ≫ selfModule.toBase _ = halfTwistedModule.toBase L := by
    rw [Category.assoc, Category.assoc, selfModule.map_toBase]
    rfl
  have ha : Λ ≫ selfModule.toAlgebra _ = halfTwistedModule.toAlgebra L := by
    rw [Category.assoc, Category.assoc, selfModule.map_toAlgebra, Limits.pullback.condition_assoc,
      hfx, Category.comp_id]
    rfl
  obtain ⟨o, ho, hoι⟩ := halfTwistedModule.exists_isEquivalence_underlying (L := L)
  have : Quasicategory (NMarked.{u + 1} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hΛι : fibreMap Λ hb (NMarked.pt.{u + 1} 0) ≫ (fibre _ (NMarked.pt.{u + 1} 0)).ι ≫
      selfModule.arrow _ ≫ arrowEnd _ 0 =
        o ≫ ((halfTwisted L).ι ≫ Prestack.underlyingPullback x) ≫
          (Prestack.QCoh (Prestack.point k)).ι := by
    have hp : Prestack.underlyingPullback x ≫ (Prestack.QCoh (Prestack.point k)).ι =
      (Prestack.QCoh Z).ι ≫ Prestack.pullback x := Subcomplex.lift_ι _ _
    have hs : selfModule.map hx ≫ selfModule.arrow (Prestack.qcohProj (Prestack.point k)) ≫
        arrowEnd _ 0 = selfModule.arrow (Prestack.qcohProj Z) ≫ arrowEnd _ 0 ≫
          Prestack.pullback x := by
      rw [selfModule.map_arrow_assoc, map_arrowEnd]
    rw [Category.assoc, hp]
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (o ≫ ·) (Category.assoc _ _ _)))
    refine Eq.trans ?_ (congrArg (· ≫ Prestack.pullback x) hoι).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ selfModule.arrow _ ≫ arrowEnd _ 0)
      (Subcomplex.lift_ι _ _)).trans ?_)
    simp only [Λ, Category.assoc, hs]
    rfl
  have hΛ : fibreMap Λ hb (NMarked.pt.{u + 1} 0) ≫ selfModuleFamily _ 0 =
      o ≫ (halfTwisted L).ι ≫ Prestack.underlyingPullback x := by
    refine (cancel_mono (Prestack.QCoh (Prestack.point k)).ι).1 ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (TransformationArrows.fibreStart_ι _ _ _))).trans ?_
    exact hΛι.trans (Category.assoc _ _ _).symm
  refine ⟨Λ, ⟨ha, hb, fun e he => ?_, ?_⟩, hb, o, hoι, ?_⟩
  · exact selfModule.isCoCartesianEdge_map hx hB.isCoCartesianFibration hV.isCoCartesianFibration
      (isCoCartesianEdge_restrictAlong (isCommutativeModule_selfModule hB) hV hf
        (isCoCartesianEdge_of_fullSubfamily
          (isCommutativeModule_sheafModule Z).isCoCartesianFibration
          halfTwistedModule.isPushforwardClosed he)).1
  · have := ho.1
    have := ho.2.1
    have := Prestack.quasicategory_qcoh Z
    have := Prestack.quasicategory_qcoh (Prestack.point k)
    have hS := isEquivalence_selfModuleFamily hV 0
    have := hS.1
    refine preservesSmallColimits_of_comp_isEquivalence hS (hΛ ▸
      PresentableObj.preservesSmallColimits_comp ho.preservesSmallColimits
        (PresentableObj.preservesSmallColimits_comp ?_
          (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback x)))
    exact (isClosedUnderSmallColimits_halfTwisted L).preservesSmallColimits_ι
      (StableSheaves.exists_colimits_qcoh Z).1
  · rw [hΛι]
    exact areNaturallyEquivalent_refl _

/-- For a line with a trivialisation there is a half-twisted D-module whose fibre at any point with
trivial root is the ground ring. -/
theorem exists_halfTwisted_fibre_iso (e : StackLine.Iso (StackLine.trivial X) L)
    (y : Prestack.point k ⟶ (signedPoints X).deRham) :
    ∃ F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌,
      Nonempty (hoObj ((Prestack.underlyingPullback
        (y ≫ ClassicalPrestack.deRhamMap (signedToGerbe e))).app _ F.1) ≅
          hoObj (Prestack.structureSheaf (Prestack.point k))) := by
  obtain ⟨F, G, r, hF, hr, hG⟩ := exists_halfTwisted_signedSection e
  have hq : IsCoCartesianFibration (moduleFamilyProj k) :=
    (isCoCartesianFamily_moduleFamilyProj k).1
  let z := Prestack.groundPoint k
  have hz : (Prestack.dgPoints.algebra (Prestack.point k)).app _ z =
    algebraVertex (groundSemifree k) := rfl
  have hE := Prestack.isEquivalence_pointValue hq hz
    ((Prestack.isStronglyInitial_dgPoint_iff _ Prestack.trivialFibrations_point z).1
      (isStronglyInitial_groundSemifree k))
  have hval : ∀ K, (moduleCategoryIncl (groundSemifree k)).app _
      ((Prestack.pointValue hz).app _ K) = (Prestack.sectionMap _ K).app _ z := fun K => by
    rw [← NatTrans.comp_app_apply, Prestack.pointValue_incl, Prestack.sectionMap_eq_qcohFamily]
    exact congrArg ((Prestack.qcohFamily _).app _) (Prod.ext (InfinityCat.const_app_zero z K)
      (InfinityCat.const_app_zero K z).symm)
  let r' := r.map (Prestack.underlyingPullback y)
  have hO : (Prestack.pointValue hz).app _ ((Prestack.underlyingPullback y).app _ G) =
      (Prestack.pointValue hz).app _ (Prestack.structureSheaf (Prestack.point k)) := by
    refine Subtype.ext (Subtype.ext ((hval _).trans (Eq.trans ?_ (hval _).symm)))
    have h₁ : (Prestack.sectionMap _ (Prestack.structureSheaf (Prestack.point k))).app _ z =
        (moduleObject (groundSemifree k) (SemifreeModule.unit (groundSemifree k).1.obj)).1.1 :=
      (congrArg (fun s : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) ⟶ moduleFamily k =>
        s.app (op ⦋0⦌) z) ((InfinityCat.homVertexEquiv _ _).symm_apply_apply
          (Prestack.dgPoints.algebra (Prestack.point k) ≫ unitSection k))).trans
        ((congrArg ((unitSection k).app _) hz).trans (unitSection_algebraVertex (groundSemifree k)))
    have h₂ : (Prestack.sectionMap _ ((Prestack.underlyingPullback y).app _ G)).app _ z =
        (moduleObject (groundSemifree k) (SemifreeModule.unit (groundSemifree k).1.obj)).1.1 := by
      refine Eq.trans (b := (Prestack.sectionMap _ G).app _ ((Prestack.dgPointsMap y).app _ z))
        rfl ?_
      rw [hG]
      refine (SignTwist.twist_app_zero _ _ _ _).trans ?_
      refine (congrArg ((freeSection fun _ : PUnit.{u + 1} => (0 : ℤ)).app _)
        (a₂ := algebraVertex (groundSemifree k)) ?_).trans
          ((tupleVertex_tupleOf _).symm.trans rfl)
      exact congrArg (fun φ => φ.app (op ⦋0⦌) z) (Prestack.dgPointsMap_algebra y)
    exact h₂.trans h₁.symm
  have := hE.1
  have hL := isEquivalence_hoFunctor_map hE
  let i : hoObj ((Prestack.underlyingPullback y).app _ G) ≅
      hoObj (Prestack.structureSheaf (Prestack.point k)) :=
    (hoFunctor.map (Prestack.pointValue hz)).toFunctor.preimageIso (eqToIso (congrArg hoObj hO))
  obtain ⟨R⟩ := hr
  have hr' := (isInvertibleEdge_iff_isIso_class r').1 ((isInvertibleEdge_iff_edge r').2
    ⟨(R.map (Prestack.underlyingPullback y)).ofEq rfl⟩)
  refine ⟨⟨F, hF⟩, ⟨eqToIso (congrArg hoObj (Subtype.ext ?_)) ≪≫ @asIso _ _ _ _ _ hr' ≪≫ i⟩⟩
  exact congrArg (fun φ => φ.app (op ⦋0⦌) F.1)
    (Prestack.pullback_comp y (ClassicalPrestack.deRhamMap (signedToGerbe e)))

/-- A half-twisted D-module for a trivial line has the complex `k` as a fibre. -/
theorem exists_point_halfTwisted_fibre_iso {L : StackLine (ClassicalPrestack.base k)}
    (e : StackLine.Iso (StackLine.trivial (ClassicalPrestack.base k)) L) :
    ∃ (x : Prestack.point k ⟶ (squareRootGerbe L).deRham) (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌),
      Nonempty (hoObj (((halfTwisted L).ι ≫ Prestack.underlyingPullback x).app _ F) ≅
        hoObj (Prestack.structureSheaf (Prestack.point k))) := by
  obtain ⟨s⟩ := nonempty_pointToBase k
  let t : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
      (signedPoints (ClassicalPrestack.base k)).toBasedCategory :=
    ⟨CategoryTheory.Prod.sectL _ (SingleObj.star _), rfl⟩
  exact ⟨_, exists_halfTwisted_fibre_iso e (s ≫ ClassicalPrestack.deRhamMap t)⟩

end LanglandsStatement

end
