import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.GluedLoops
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.SuspendedTensors

/-!
# Glued components and the boundary over one algebra

Over the simplicial modules of one algebra, a component glued from a component at a constant
module goes in the fibre product by paths to the boundary of the loop of the latter.

## Main results

* `LanglandsSpectral.lift_eq_gluingBoundary_delooping`;
* `LanglandsSpectral.lift_eq_gluingBoundary_of_isGluedFrom`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry
open HigherCat (hoPullback IsWeakEquivalence)
open SSet (leftFibrations overFibreMap mapπ₀ leftLeg rightLeg)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {D X U W : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})} {a : D ⟶ X}
  {c : D ⟶ U} {f : X ⟶ W} {g : U ⟶ W} {tX : ModuleSection X} {tU : ModuleSection U}
  {tW : ModuleSection W}

/-- The diagram of the family of squares at a simplicial module is its square. -/
theorem diagramAt_squareFamily (M : SimplicialObject (ModuleCat.{u} K)) :
    diagramAt (squareFamily (K := K)) (objectVertex M) =
      moduleDiagram ((moduleSquares K).flip.obj M) :=
  diagramFamily_at_parameter _ M

/-- The fibres at the feet of a square are contractible. -/
theorem IsLocalOverModules.squareFeet (hX : IsLocalOverModules X)
    (M : SimplicialObject (ModuleCat.{u} K)) (v : WalkingCospan) (hv : v ≠ WalkingCospan.one) :
    IsWeakEquivalence (toUnit (Limits.pullback X.hom (SSet.const (X := Δ[0])
      ((moduleDiagram ((moduleSquares K).flip.obj M)).app (op ⦋0⦌) (footVertex v))))) := by
  have h := hX.feet M v hv
  rw [alongVertex_cospanDiagramFamily] at h
  exact (congrArg (fun y => IsWeakEquivalence (toUnit (Limits.pullback X.hom
    (SSet.const (X := Δ[0]) y)))) ((ComposableArrows.ext₀ rfl :
      (nerveMap ((moduleSquares K).obj (WithInitial.incl.obj v))).app (op ⦋0⦌)
          (ComposableArrows.mk₀ M) =
        moduleVertex (((moduleSquares K).obj (WithInitial.incl.obj v)).obj M)).trans
      (moduleDiagram_app_mk₀ ((moduleSquares K).flip.obj M) _).symm)).mp h

/-- Sections over squares, on the legs with a constant path, are the restrictions to the legs. -/
theorem squareLegsAtEnd_sectionsAtParameter {A B : SSet.{u + 1}}
    {θ : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) ⊗ A ⟶ B}
    {δ : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) ⟶ B} (W : Over B)
    {x : A _⦋0⦌} (hδ : diagramAt θ x = δ) {b : B _⦋0⦌} {ve : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
    (hve : (endShape.{u}.hom ≫ δ).app _ ve = b)
    (hpl : diagramAt (leftLeg.ι ▷ A ≫ cospanShape ▷ A ≫ θ) x = leftShape.{u}.hom ≫ δ)
    (hpr : diagramAt (rightLeg.ι ▷ A ≫ cospanShape ▷ A ≫ θ) x = rightShape.{u}.hom ≫ δ)
    (hb : (cospanEnd (cospanShape ▷ A ≫ θ)).app _ x = b) :
    sectionsAtParameter θ W (hδ.trans (Category.id_comp _).symm) ≫ squareLegsAtEnd W hve =
      overFibreMap ((Over.homMk (shapeSections.restrict W.hom θ cospanShape)
          (shapeSections.restrict_proj _ _ _) :
        Over.mk (shapeSections.proj W.hom θ) ⟶
          Over.mk (shapeSections.proj W.hom (cospanShape ▷ A ≫ θ))) ≫ cospanToLegs _) x ≫
        legsToMapOver W hpl hpr hb (leftShape_app_leftEnd hve) (rightShape_app_rightEnd hve) := by
  subst hδ
  have hel := leftShape_app_leftEnd hve
  have her := rightShape_app_rightEnd hve
  have hj : ∀ {S : SSet.{u + 1}} (j : S ⟶ nerve (AsSmall.{u + 1} WalkingCospan)),
      j ≫ cospanShape ≫ diagramAt θ x = (j ≫ cospanShape) ≫ diagramAt θ x := fun j =>
    (Category.assoc _ _ _).symm
  have hjc : cospanShape ≫ wholeShape.{u}.hom ≫ diagramAt θ x =
      cospanShape ≫ diagramAt θ x :=
    congrArg (cospanShape ≫ ·) (Category.id_comp _)
  rw [pathFibreProduct.overFibreMap_comp_eq]
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (cospanToLegs_legsToMapOver W hpl hpr hb hel her
    (comp_diagramAt θ cospanShape x).symm (hj leftLeg.ι) (hj rightLeg.ι) ?_)).symm.trans
      (Category.assoc _ _ _).symm)
  · refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (restrict_sectionsAtParameter θ W (Category.id_comp _).symm cospanShape
        (comp_diagramAt θ cospanShape x).symm hjc)).trans (Category.assoc _ _ _))).symm
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (hoPullback.comp_lift _ _).symm
    exact hoPullback.lift_congr _ (mapOver.precomp_precomp leftLeg.ι _ cospanShape _ W.hom).symm
      (mapOver.precomp_precomp rightLeg.ι _ cospanShape _ W.hom).symm
  · have hv : rightLeg.{u + 1}.ι.app (op ⦋0⦌) rightEnd =
        leftLeg.{u + 1}.ι.app (op ⦋0⦌) leftEnd := rfl
    have hend : (cospanShape ≫ diagramAt θ x).app (op ⦋0⦌)
        (leftLeg.{u + 1}.ι.app (op ⦋0⦌) leftEnd) = b := hel
    exact (mapOver.precomp_evalTo W.hom leftLeg.ι (hj _) rfl hend hel).trans
      (mapOver.precomp_evalTo W.hom rightLeg.ι (hj _) hv hend her).symm

/-- **Glued components go to boundaries**: at the delooping, in the fibre product by paths, a
component glued from one at a simplicial module is the boundary of the loop of the latter. -/
theorem lift_eq_gluingBoundary_delooping (h : a ≫ f = c ≫ g)
    (hX : IsLocalOverModules X) (hU : IsLocalOverModules U) (hW : IsLocalOverModules W)
    (hf : tX ≫ f = tW) (hg : tU ≫ g = tW) (M : SimplicialObject (ModuleCat.{u} K))
    {x : SSet.π₀ (((gluingSquare h ⋙ squareSpaces (moduleDiagram
      ((moduleSquares K).flip.obj M))).obj overlapCorner).obj (op apexShape))}
    {z : SSet.π₀ (((gluingSquare h ⋙ squareSpaces (moduleDiagram
      ((moduleSquares K).flip.obj M))).obj gluedCorner).obj (op endShape))}
    (hz : IsGluedFrom (gluingSquare h ⋙ squareSpaces (moduleDiagram
      ((moduleSquares K).flip.obj M))) x z)
    {va ve : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
    (hva : (apexShape.{u}.hom ≫ moduleDiagram ((moduleSquares K).flip.obj M)).app _ va =
      objectVertex M)
    (hve : (endShape.{u}.hom ≫ moduleDiagram ((moduleSquares K).flip.obj M)).app _ ve =
      objectVertex ((deloopingFunctor K).obj M)) :
    mapπ₀ (overFibreMap (pathFibreProduct.lift a c h) (objectVertex ((deloopingFunctor K).obj M)))
        (mapπ₀ (mapOver.evalTo D.hom hve) z) =
      mapπ₀ (overFibreMap (gluingBoundary hf hg) (objectVertex ((deloopingFunctor K).obj M)))
        ((deloopingComponentsIso hW tW).hom.app M (mapπ₀ (mapOver.evalTo W.hom hva) x)) := by
  let δ := moduleDiagram ((moduleSquares K).flip.obj M)
  have hel := leftShape_app_leftEnd hve
  have her := rightShape_app_rightEnd hve
  have hapex : (wholeShape.{u}.hom ≫ δ).app _ squareApex = objectVertex M :=
    (congrArg ((wholeShape.{u}.hom ≫ δ).app (op ⦋0⦌)) (const_app_point squareApex va).symm).trans
      hva
  refine hz.lift_eq_gluingBoundary hX.leftFibration hU.leftFibration hW.leftFibration
    (bijective_liftedToLegs δ h hX.leftFibration hU.leftFibration hW.leftFibration
      (hX.squareFeet M _ nofun) (hU.squareFeet M _ nofun) (hW.squareFeet M _ nofun)
      (hW.squareFeet M _ nofun)).1 hf hg hva hapex hve _ fun s hs => ?_
  obtain ⟨q, hq⟩ := (hW.bijective_apexValue M).2 (mapπ₀ (mapOver.evalTo W.hom hva) x)
  obtain ⟨p, hp⟩ := (hW.bijective_deloopingToLegs tW M).2
    (mapπ₀ (overFibreMap (squareToLegs W) (objectVertex M)) q)
  have hpS : diagramAt (squareFamily (K := K)) (objectVertex M) = wholeShape.{u}.hom ≫ δ :=
    (diagramAt_squareFamily M).trans (Category.id_comp _).symm
  have hpc : diagramAt (cospanDiagramFamily (K := K)) (objectVertex M) = cospanShape ≫ δ :=
    (comp_diagramAt squareFamily cospanShape _).symm.trans
      (congrArg (cospanShape ≫ ·) (diagramAt_squareFamily M))
  have hpl : diagramAt (leftLeg.ι ▷ _ ≫ cospanDiagramFamily) (objectVertex M) =
      leftShape.{u}.hom ≫ δ :=
    (comp_diagramAt cospanDiagramFamily leftLeg.ι _).symm.trans
      ((congrArg (leftLeg.ι ≫ ·) hpc).trans (Category.assoc _ _ _).symm)
  have hpr : diagramAt (rightLeg.ι ▷ _ ≫ cospanDiagramFamily) (objectVertex M) =
      rightShape.{u}.hom ≫ δ :=
    (comp_diagramAt cospanDiagramFamily rightLeg.ι _).symm.trans
      ((congrArg (rightLeg.ι ≫ ·) hpc).trans (Category.assoc _ _ _).symm)
  have hb : (cospanEnd (cospanDiagramFamily (K := K))).app _ (objectVertex M) =
      objectVertex ((deloopingFunctor K).obj M) := by
    rw [cospanEnd_cospanDiagramFamily, objectVertex_map]
  obtain rfl : mapπ₀ (sectionsAtParameter squareFamily W hpS) q = s := by
    have hev : sectionsAtParameter squareFamily W hpS ≫ mapOver.evalTo W.hom hapex =
        overFibreMap (apexValue W) (objectVertex M) := by
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, sectionsAtParameter_evalTo_fst]
      exact (pullback.lift_fst _ _ _).symm
    refine (mapOver.isWeakEquivalence_evalTo hW.leftFibration hapex
      (CategoryTheory.leftAnodyne_const_asSmall WithInitial.starInitial)).bijective_mapπ₀.1 ?_
    exact (((SSet.mapπ₀_comp_apply _ _ q).symm.trans (congrArg (fun m => mapπ₀ m q) hev)).trans
      hq).trans hs.symm
  have hsquare : sectionsAtParameter squareFamily W hpS ≫ squareLegsAtEnd W hve =
      overFibreMap (squareToLegs W) (objectVertex M) ≫ legsToMapOver W hpl hpr hb hel her :=
    squareLegsAtEnd_sectionsAtParameter W (diagramAt_squareFamily M) hve hpl hpr hb
  have hloops : overFibreMap (deloopingToLegs tW) (objectVertex M) ≫
        legsToMapOver W hpl hpr hb hel her =
      pullbackFibre (deloopingFunctor K) (pathFibreProduct tW tW) M ≫ loopsAtEnd hel her tW :=
    loopsToLegs_legsToMapOver hpl hpr hb hel her tW cospanEnd_cospanDiagramFamily.symm _
      (pullbackFibre_fst _ _ M)
  rw [← hq, deloopingComponentsIso_apexValue hW tW hp]
  refine (SSet.mapπ₀_comp_apply _ _ q).symm.trans ((congrArg (fun m => mapπ₀ m q) hsquare).trans
    (((SSet.mapπ₀_comp_apply _ _ q).trans (congrArg _ hp.symm)).trans ?_))
  exact ((SSet.mapπ₀_comp_apply _ _ p).symm.trans (congrArg (fun m => mapπ₀ m p) hloops)).trans
    (SSet.mapπ₀_comp_apply _ _ p)

/-- **Glued components go to boundaries over one algebra**: the component glued from one at a
constant module is the boundary of its class at the suspension. -/
theorem lift_eq_gluingBoundary_of_isGluedFrom (h : a ≫ f = c ≫ g) (hD : leftFibrations D.hom)
    (hX : IsLocalOverModules X) (hU : IsLocalOverModules U) (hW : IsLocalOverModules W)
    (hf : tX ≫ f = tW) (hg : tU ≫ g = tW) (V : ModuleCat.{u} K)
    {x : SSet.π₀ (((gluingSquare h ⋙ squareSpaces (moduleDiagram ((moduleSquares K).flip.obj
      ((constModules K).obj V)))).obj overlapCorner).obj (op apexShape))}
    {z : SSet.π₀ (((gluingSquare h ⋙ squareSpaces (moduleDiagram ((moduleSquares K).flip.obj
      ((constModules K).obj V)))).obj gluedCorner).obj (op endShape))}
    (hz : IsGluedFrom (gluingSquare h ⋙ squareSpaces (moduleDiagram ((moduleSquares K).flip.obj
      ((constModules K).obj V)))) x z)
    {va ve : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
    (hva : (apexShape.{u}.hom ≫ moduleDiagram ((moduleSquares K).flip.obj
      ((constModules K).obj V))).app _ va = objectVertex ((constModules K).obj V))
    (hve : (endShape.{u}.hom ≫ moduleDiagram ((moduleSquares K).flip.obj
      ((constModules K).obj V))).app _ ve =
        objectVertex ((deloopingFunctor K).obj ((constModules K).obj V))) :
    mapπ₀ (overFibreMap (pathFibreProduct.lift a c h) (objectVertex ((suspendedModules K).obj V)))
        ((componentsFunctor hD).map ((deloopedConstIso K).hom.app V)
          (mapπ₀ (mapOver.evalTo D.hom hve) z)) =
      mapπ₀ (overFibreMap (gluingBoundary hf hg) (objectVertex ((suspendedModules K).obj V)))
        ((suspensionComponentsIso hW tW).hom.app V (mapπ₀ (mapOver.evalTo W.hom hva) x)) := by
  have hP := pathFibreProduct.leftFibrations_hom f g hX.leftFibration hU.leftFibration
    hW.leftFibration
  refine ((NatTrans.naturality_apply (componentsMap hD hP (pathFibreProduct.lift a c h))
    ((deloopedConstIso K).hom.app V) _).trans ?_)
  refine (congrArg ((componentsFunctor hP).map ((deloopedConstIso K).hom.app V))
    (lift_eq_gluingBoundary_delooping h hX hU hW hf hg _ hz hva hve)).trans ?_
  exact (NatTrans.naturality_apply (componentsMap
    (leftFibrations_loops hW.leftFibration tW) hP (gluingBoundary hf hg))
      ((deloopedConstIso K).hom.app V) _).symm

end LanglandsSpectral

end
