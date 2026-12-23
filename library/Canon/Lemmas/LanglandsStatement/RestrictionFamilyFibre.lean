import Canon.LanglandsStatement.RestrictionFamily
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.EvaluationAdjoint
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFaces
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.InfinityCat.RelativeNerveConeAdjoint
import Canon.Lemmas.InfinityCat.RelativeNerveConeValue
import Canon.Lemmas.InfinityCat.RelativeNerveOpFibre

/-!
# Maps of families of restrictions on fibres and Cartesian edges

On the fibre over an index the map of families given by a transformation of diagrams, or by a cone,
is its component there.  Both maps carry Cartesian edges to Cartesian edges.

## Main results

* `LanglandsStatement.mono_opValueIncl`: the inclusion of a fibre can be cancelled;
* `LanglandsStatement.opValueIncl_restrictionFamilyMap`,
  `LanglandsStatement.isCartesianEdge_restrictionFamilyMap`: the map of a transformation;
* `LanglandsStatement.lift_restrictionFamilyCone`,
  `LanglandsStatement.isCartesianEdge_restrictionFamilyCone`: the map of a cone.
-/

universe w

open CategoryTheory Opposite Simplicial InfinityCat MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace LanglandsStatement

variable {I : Type w} [SmallCategory I] {C : SSet.{w}} {D D' : I ⥤ SSet.{w}} (i : I)

/-- The inclusion of a value into the family is a monomorphism. -/
theorem mono_opValueIncl : Mono (opValueIncl D i) :=
  inferInstanceAs (Mono ((opFibreIso D i).hom ≫ Subcomplex.ι _))

/-- The map of a transformation on the fibre over an index is its component there. -/
theorem opValueIncl_restrictionFamilyMap (α : D ⟶ D') :
    opValueIncl D i ≫ restrictionFamilyMap α = α.app i ≫ opValueIncl D' i := by
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine (congrArg (opFunctorCompOpFunctorIso.inv.app _ ≫ ·)
    ((opFunctor.map_comp _ _).symm.trans ((congrArg opFunctor.map
      (Monadicity.valueIncl_nerveMapNat _ i)).trans (opFunctor.map_comp _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (opFunctorCompOpFunctorIso.inv.naturality (α.app i)).symm)

/-- The map of a cone on the fibre over an index is its component there. -/
theorem lift_restrictionFamilyCone (α : (Functor.const I).obj C ⟶ D) :
    lift (𝟙 C) (SSet.const (opObjEquiv.symm (ComposableArrows.mk₀ i))) ≫ restrictionFamilyCone α =
      α.app i ≫ opValueIncl D i := by
  ext n x
  exact congrArg opObjEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app
    (lift_relativeNerveCone (G := D ⋙ opFunctor) (C := C.op)
      { app := fun j => opFunctor.map (α.app j)
        naturality := fun j k f => (Category.id_comp _).trans ((congrArg opFunctor.map
          ((Category.id_comp _).symm.trans (α.naturality f))).trans (opFunctor.map_comp _ _)) } i)
    _) (opObjEquiv.symm x))

/-- The map of a transformation carries Cartesian edges to Cartesian edges. -/
theorem isCartesianEdge_restrictionFamilyMap (hD : ∀ i, Quasicategory (D.obj i))
    (hD' : ∀ i, Quasicategory (D'.obj i)) (α : D ⟶ D') {e : (restrictionFamily D) _⦋1⦌}
    (he : SSet.IsCartesianEdge (restrictionFamily.proj D) e) :
    SSet.IsCartesianEdge (restrictionFamily.proj D') ((restrictionFamilyMap α).app _ e) :=
  isCartesianEdge_op_of_isCoCartesianEdge (Monadicity.mapsCoCartesianEdges_nerveMapNat
    (fun i => have := hD i; SSet.JoyalHorn.quasicategory_op)
    (fun i => have := hD' i; SSet.JoyalHorn.quasicategory_op) _ _
    (isCoCartesianEdge_of_op_op (isCoCartesianEdge_op_of_isCartesianEdge he)))

/-- The map of a cone carries Cartesian edges to Cartesian edges. -/
theorem isCartesianEdge_restrictionFamilyCone (hC : Quasicategory C)
    (hD : ∀ i, Quasicategory (D.obj i)) (α : (Functor.const I).obj C ⟶ D)
    {e : (C ⊗ (nerve I).op : SSet.{w}) _⦋1⦌} (he : SSet.IsCartesianEdge (snd C (nerve I).op) e) :
    SSet.IsCartesianEdge (restrictionFamily.proj D) ((restrictionFamilyCone α).app _ e) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  refine isCartesianEdge_op_of_isCoCartesianEdge (isCoCartesianEdge_relativeNerveCone
    (fun i => have := hD i; SSet.JoyalHorn.quasicategory_op) _ ?_)
  exact IsCoCartesianEdge.of_isPullback
    (t := C.op ◁ opFunctorCompOpFunctorIso.inv.app (nerve I) ≫ opTensor C (nerve I).op)
    (g := opFunctorCompOpFunctorIso.inv.app (nerve I))
    (IsPullback.of_horiz_isIso ⟨rfl⟩) (isCoCartesianEdge_op_of_isCartesianEdge he)

end LanglandsStatement

end
