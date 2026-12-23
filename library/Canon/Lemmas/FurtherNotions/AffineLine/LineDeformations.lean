import Canon.Lemmas.DerivedGeometry.DGModule.GroupFibration
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.FurtherNotions.AffineLine.ConeMap
import Canon.Lemmas.FurtherNotions.AffineLine.DeformationsLift
import Canon.Lemmas.FurtherNotions.AffineLine.RelativeLift
import Canon.Lemmas.FurtherNotions.AffineLine.UnderlyingSets
import Canon.Lemmas.SSet.UliftUniverse

/-!
# The deformations of a point of the affine line

An element `x` of a commutative algebra `K` is a point of the affine line over `K`.  Its
deformations over `K ⊕ M ⟶ K`, for a simplicial module `M`, are the elements `x + m`, so that the
elements of simplicial modules map to the deformations, over simplicial modules, and over each
module this is a weak equivalence.

## Main definitions and results

* `FurtherNotions.lineDeformations x`: the map from the elements of modules to the deformations.
* `FurtherNotions.isWeakEquivalence_lineDeformations`: it is a weak equivalence over each module.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat DerivedGeometry LanglandsSpectral HomotopicalAlgebra SSet.modelCategoryQuillen
open DerivedGeometry.Prestack (deformations)
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open InfinityCat.Monadicity (valueIncl nerveMapNat)
open InfinityCat.RelativeLocalization (nerveDownIso liftFunctor)
open Export (relativeNerve)

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} (x : K)

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

variable (K) in
/-- The underlying simplicial sets of simplicial modules, on the category with lifted morphisms. -/
abbrev moduleSpaces : ULiftHom.{u + 1} (SimplicialObject (ModuleCat.{u} K)) ⥤ SSet.{u + 1} :=
  ULiftHom.down ⋙ underlyingSets K

/-- The elements of the square-zero extensions with given first part. -/
def shiftBy : moduleSpaces K ⟶ baseDiagram (coneElements (simplicialAugmentation K)) where
  app M :=
    { app := fun d => ↾fun m => ULift.up fun _ => TrivSqZeroExt.inl x + TrivSqZeroExt.inr m.down
      naturality := fun d d' θ => by
        ext m
        refine congrArg ULift.up (funext fun _ => ?_)
        exact ((map_add (TrivSqZeroExt.map ((ULiftHom.down.obj M).map θ).hom) _ _).trans
          (congrArg₂ (· + ·) (TrivSqZeroExt.map_inl _ _) (TrivSqZeroExt.map_inr _ _))).symm }
  naturality M N f := by
    ext d m
    refine congrArg ULift.up (funext fun _ => ?_)
    exact ((map_add (TrivSqZeroExt.map ((ULiftHom.down.map f).app d).hom) _ _).trans
      (congrArg₂ (· + ·) (TrivSqZeroExt.map_inl _ _) (TrivSqZeroExt.map_inr _ _))).symm

/-- The point lies over `K`. -/
theorem proj_linePoint : (affineLine k).proj.app _ (linePoint x) = pointVertex K := by
  have h := congrArg (fun f => f.app (op ⦋0⦌) (constantElement x))
    (congrArg (valueIncl _ (ULiftHom.up.obj (constantSimplicialAlgebra K)) ≫ ·)
      (elementsMap_proj k))
  exact h

/-- The elements with given first part have it as their image. -/
theorem shiftBy_starValue : nerveMapNat (shiftBy x) ≫ starValue _ =
    SSet.const (constantElement x) := by
  ext n s
  refine congrArg ULift.up (funext fun _ => ?_)
  exact (TrivSqZeroExt.fst_add _ _).trans ((congrArg₂ (· + ·) (TrivSqZeroExt.fst_inl _ _)
    (TrivSqZeroExt.fst_inr _ _)).trans (add_zero x))

/-- The elements with given first part, as edges of the line that end at a point. -/
def lineEdges : (Δ[1] : SSet.{u + 1}) ⊗ relativeNerve (moduleSpaces K) ⟶
    (affineLine k).points :=
  (β_ _ _).hom ≫ nerveMapNat (shiftBy x) ▷ Δ[1] ≫ coneMap (simplicialAugmentation K)

/-- The edges lie over the augmentations. -/
theorem lineEdges_proj : lineEdges x ≫ (affineLine k).proj =
    Δ[1] ◁ (relativeNerve.proj _ ≫ (nerveDownIso _).hom) ≫
      MonoidalClosed.uncurry (augmentations K) := by
  rw [augmentations, MonoidalClosed.uncurry_curry, lineEdges, Category.assoc, Category.assoc,
    coneMap_proj, ← comp_whiskerRight_assoc]
  exact (BraidedCategory.braiding_naturality_right_assoc _ _ _).symm

/-- The edges end at the point. -/
theorem lift_lineEdges :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ lineEdges x =
      SSet.const (linePoint x) := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ lineEdges x =
      ι₁ ≫ nerveMapNat (shiftBy x) ▷ Δ[1] ≫ coneMap (simplicialAugmentation K) := by
    rw [lineEdges, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  rw [h, ι₁_comp_assoc, coneMap, reassoc_of% ι₁_pushToStar, ← Category.assoc (nerveMapNat _),
    shiftBy_starValue, reassoc_of% valueIncl_reindex]
  exact const_comp (constantElement x) (valueIncl (elementSpaces k) _ ≫ elementsMap k)

instance kanComplex_elementSpaces (B : ULiftHom.{u + 1} (SimplicialObject (CommAlgCat.{u} k))) :
    KanComplex ((elementSpaces k).obj B) :=
  (SSet.Ulift.kanComplex_iff _).2 ((liftedElements k).obj B).property

variable (M : SimplicialObject (ModuleCat.{u} K))

/-- The square-zero extensions by the members of a simplicial module. -/
abbrev extensionAlgebra : SimplicialObject (CommAlgCat.{u} k) :=
  ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K)).obj M

/-- The elements of a module, as elements of the extension with given first part. -/
def toExtension : (underlyingSets K).obj M ⟶
    (elementSpaces k).obj (ULiftHom.up.obj (extensionAlgebra M)) :=
  (shiftBy x).app (ULiftHom.up.obj M)

/-- The augmentation of the elements of a square-zero extension. -/
def elementsFst : (elementSpaces k).obj (ULiftHom.up.obj (extensionAlgebra M)) ⟶
    (elementSpaces k).obj (ULiftHom.up.obj (constantSimplicialAlgebra K)) :=
  (elementSpaces k).map (ULiftHom.up.map ((simplicialAugmentation K).app M))

/-- The augmentation is a fibration on elements. -/
instance fibration_elementsFst : Fibration (elementsFst M) := by
  refine DerivedGeometry.fibration_addCommGrp (Functor.whiskerRight
    (Functor.whiskerRight ((simplicialAugmentation K).app M) (tupleGroup 1))
      AddCommGrpCat.uliftFunctor.{u + 1, u}) fun n v b hb => ?_
  let b' : ULift.{u + 1} (Fin 1 → K) := b
  refine ⟨(ULift.up fun i => TrivSqZeroExt.inl (b'.down i) :
    ULift.{u + 1} (Fin 1 → TrivSqZeroExt K (M.obj (op ⦋n + 1⦌)))), fun j hj => ?_, ?_⟩
  · refine congrArg ULift.up (funext fun i => (TrivSqZeroExt.map_inl _ _).trans ?_)
    exact (congrArg TrivSqZeroExt.inl (congrFun (congrArg ULift.down (hb j hj)) i)).trans
      (TrivSqZeroExt.inl_zero (M.obj (op ⦋n⦌)))
  · exact congrArg ULift.up (funext fun i =>
      TrivSqZeroExt.fst_inl (M.obj (op ⦋n + 1⦌)) (b'.down i))

/-- The elements with a given first part are a fibre of the augmentation. -/
theorem isPullback_toExtension :
    IsPullback (toExtension x M) (stdSimplex.isTerminalObj₀.from _)
      (elementsFst M) (SSet.const (X := Δ[0]) (constantElement x)) := by
  have w : toExtension x M ≫ elementsFst M =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (X := Δ[0]) (constantElement x) := by
    ext n m
    refine congrArg ULift.up (funext fun _ => ?_)
    exact (TrivSqZeroExt.fst_add _ _).trans ((congrArg₂ (· + ·) (TrivSqZeroExt.fst_inl _ _)
      (TrivSqZeroExt.fst_inr _ _)).trans (add_zero x))
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app w n, fun a b h => ?_, fun a b h => ?_⟩
  · let a' : ULift.{u + 1} (M.obj n) := a
    let b' : ULift.{u + 1} (M.obj n) := b
    have h₁ : (TrivSqZeroExt.inl x + TrivSqZeroExt.inr a'.down : TrivSqZeroExt K (M.obj n)) =
        TrivSqZeroExt.inl x + TrivSqZeroExt.inr b'.down := congrFun (congrArg ULift.down h.1) 0
    exact ULift.ext a' b' (TrivSqZeroExt.inr_injective (add_left_cancel h₁))
  · let a' : ULift.{u + 1} (Fin 1 → TrivSqZeroExt K (M.obj n)) := a
    have h₁ : (a'.down 0).fst = x := congrFun (congrArg ULift.down h) 0
    refine ⟨ULift.up (a'.down 0).snd, ?_, (stdSimplex.objEquiv (m := n)).injective
      (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
    refine ULift.ext _ _ (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h₂ := TrivSqZeroExt.inl_fst_add_inr_snd_eq (a'.down 0)
    rw [h₁] at h₂
    exact h₂

/-- **The elements of modules are deformations of a point of the line.** -/
def lineDeformations : Over.mk (relativeNerve.proj (moduleSpaces K) ≫ (nerveDownIso _).hom) ⟶
    deformationsOver K (affineLine k) (linePoint x) :=
  deformationsLift _ (lineEdges x) (lineEdges_proj x) (lift_lineEdges x)

/-- The elements of a module, in the relative nerve. -/
def moduleIncl : (underlyingSets K).obj M ⟶ relativeNerve (moduleSpaces K) :=
  valueIncl (moduleSpaces K) (ULiftHom.up.obj M)

/-- The elements of a module are the fibre of the relative nerve. -/
theorem isPullback_moduleIncl : IsPullback (moduleIncl M) (stdSimplex.isTerminalObj₀.from _)
    (relativeNerve.proj (moduleSpaces K) ≫ (nerveDownIso _).hom) (SSet.const (moduleVertex M)) :=
  isPullback_valueIncl (moduleSpaces K) M

/-- The edges of the elements of a module. -/
theorem whiskerLeft_lineEdges :
    Δ[1] ◁ moduleIncl M ≫ lineEdges x =
      Δ[1] ◁ toExtension x M ≫ coneEdges (simplicialAugmentation K) M := by
  rw [lineEdges, coneEdges, BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc]
  exact congrArg (fun f => (β_ _ _).hom ≫ f ▷ Δ[1] ≫ coneMap (simplicialAugmentation K))
    (Monadicity.valueIncl_nerveMapNat (shiftBy x) (ULiftHom.up.obj M))

/-- The edges of an extension lie over its augmentation. -/
theorem coneEdges_hom : coneEdges (simplicialAugmentation K) M ≫ (affineLine k).obj.hom =
    fst _ _ ≫ augmentationPath M := by
  rw [augmentationPath, augmentations, MonoidalClosed.uncurry_curry]
  exact coneEdges_proj _ M

/-- The augmentation starts at the extension. -/
theorem augmentationPath_zero : (augmentationPath M).app _ (stdSimplex.obj₀Equiv.symm 0) =
    algebraVertex (extensionAlgebra M) := by
  rw [augmentationPath, augmentations, MonoidalClosed.uncurry_curry]
  exact congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- The point of the line over `K` that an element of `K` gives. -/
theorem constantElement_elementsFibre :
    SSet.const (X := Δ[0]) (constantElement x) ≫ elementsFibre (constantSimplicialAlgebra K) =
      deformationPoint (proj_linePoint x) := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, elementsFibre, pullback.lift_fst]
  exact (const_comp _ _).trans (deformationPoint_fst (proj_linePoint x)).symm

/-- **Over a module the deformations of a point of the line are the elements.** -/
theorem isWeakEquivalence_lineDeformations :
    HigherCat.IsWeakEquivalence (overFibreMap (lineDeformations x) (moduleVertex M)) := by
  have key : ∀ {y} (hy : SSet.const (X := Δ[0]) (constantElement x) ≫
        elementsFibre (constantSimplicialAlgebra K) = y) {H'}
      (hH' : Δ[1] ◁ toExtension x M ≫
        coneEdges (simplicialAugmentation K) M = H') h₁ h₂,
      HigherCat.IsWeakEquivalence (mapOver.relativeLift (F := (affineLine k).obj)
        (augmentationPath_one M) y H' h₁ h₂) := by
    rintro _ rfl _ rfl h₁ h₂
    exact isWeakEquivalence_relativeLift (affineLine k).property (augmentationPath_zero M)
      (augmentationPath_one M) (elementsFst M) (coneEdges (simplicialAugmentation K) M)
      (coneEdges_hom M) (elementsFibre (extensionAlgebra M))
      (lift_zero_coneEdges _ M)
      (isWeakEquivalence_elementsFibre _) (elementsFibre (constantSimplicialAlgebra K))
      (lift_one_coneEdges _ M)
      (isWeakEquivalence_elementsFibre _) (isPullback_toExtension x M) h₂
  refine isWeakEquivalence_deformationsLift _ _ _ _ M (proj_linePoint x)
    (isPullback_moduleIncl M) ?_ ?_
      (key (constantElement_elementsFibre x) (whiskerLeft_lineEdges x M).symm _ _)
  · rw [whiskerLeft_lineEdges, Category.assoc, coneEdges_hom, whiskerLeft_fst_assoc]
  · rw [deformationPoint_fst, comp_const, lift_whiskerLeft_assoc, Category.id_comp]
    refine Eq.trans ?_ ((congrArg (moduleIncl M ≫ ·) (lift_lineEdges x)).trans (comp_const _ _))
    rw [comp_lift_assoc, comp_const, Category.comp_id]

end FurtherNotions
