import Canon.Lemmas.InfinityCat.CatElements.JointEquivalence
import Canon.Lemmas.InfinityCat.ModuleCategory.LeftTensored
import Canon.Lemmas.InfinityCat.ModuleCategory.ModuleSegal

/-!
# The left-tensored infinity-category of a left module

Let `q` be a symmetric monoidal infinity-category with a lax symmetric monoidal functor `U` to
presentable infinity-categories.  Every left module in `q` is a left-tensored infinity-category:
the coCartesian edges of the elements of its diagram, with their targets.

## Main results

* `InfinityCat.isDeltaMonoidal_lastPart`: the algebra of the module is a monoidal infinity-category.
* `InfinityCat.isModuleCategory_target`: the module is a left-tensored infinity-category.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits

noncomputable section

namespace InfinityCat

open coCartesianArrowsOver

/-- The vertices of `N(Δᵒᵖ)` in two universes. -/
theorem liftedNerveMap_pt (I : Fin 1 → SimplexCategory) :
    (liftedNerveMap (DeltaN.changeUniverse.{u + 1, u} 1)).app _ ⟨NDelta.pt I⟩ = NDelta.pt I :=
  ComposableArrows.ext₀ rfl

/-- The edges of `N(Δᵒᵖ)` in two universes. -/
theorem liftedNerveMap_edgeMk {x y : (DeltaN.{u} 1)ᵒᵖ} (f : x ⟶ y) :
    (liftedNerveMap (DeltaN.changeUniverse.{u + 1, u} 1)).app _ ⟨(nerve.edgeMk f).edge⟩ =
      (nerve.edgeMk ((DeltaN.changeUniverse 1).map f)).edge :=
  ComposableArrows.ext₁ rfl rfl (by
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm)

section Diagram

variable {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) (U : V ⟶ PrLTensor.{w, u})
  (N : NDelta.{u + 1} 1 ⟶
    (selfTensored (pullback.snd q (NDelta.cut.{u + 1} 1)) : SSet.{u + 1}))

/-- The diagram of a module on one end of the cylinder. -/
theorem moduleDiagram_arrowEnd (i : Fin 2) {d : SimplexCategoryᵒᵖ} {z : (NDelta.{u} 1).obj d}
    {z' : (NDelta.{u + 1} 1).obj d}
    (hz : (liftedNerveMap (DeltaN.changeUniverse 1)).app d ⟨z⟩ = z') :
    (moduleDiagram q U N).app d ⟨(cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ i).app d z⟩ =
      FurtherTheory.opValue.app d ((pullback.fst _ _ ≫ U).app d
        (((N ≫ Subcomplex.ι _) ≫ arrowEnd _ i).app d z')) := by
  subst hz
  exact (congrArg (fun h : NDelta.{u} 1 ⟶ _ => (moduleDiagram q U N).app d ⟨h.app d z⟩)
    (cylinderArrows_arrowEnd _ i)).trans (congrArg (fun h : NDelta.{u + 1} 1 ⟶ _ =>
      ((pullback.fst _ _ ≫ U) ≫ FurtherTheory.opValue).app d
        (h.app d ((liftedNerveMap (DeltaN.changeUniverse 1)).app d ⟨z⟩)))
          (lift_const_uncurry (N ≫ Subcomplex.ι _) i))

/-- The diagram of a module on the images in one end of the cylinder of the edges of `N(Δᵒᵖ)`. -/
theorem moduleDiagram_edgeMk (i : Fin 2) {x y : (DeltaN.{u} 1)ᵒᵖ} (f : x ⟶ y) :
    ((Ulift.edgeUp ((nerve.edgeMk f).map (cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ i))).map
        (moduleDiagram q U N)).edge =
      ((((nerve.edgeMk ((DeltaN.changeUniverse.{u + 1, u} 1).map f)).map
        ((N ≫ Subcomplex.ι _) ≫ arrowEnd _ i)).map (pullback.fst _ _ ≫ U)).map
          FurtherTheory.opValue).edge :=
  moduleDiagram_arrowEnd q U N i (liftedNerveMap_edgeMk f)

/-- The diagram of a module on the edges from one end of the cylinder to the other. -/
theorem moduleDiagram_edgeAt (I : Fin 1 → SimplexCategory) :
    ((Ulift.edgeUp (edgeAt (cylinderArrows (NDelta.{u} 1)) (NDelta.pt I))).map
        (moduleDiagram q U N)).edge =
      (((edgeAt (N ≫ Subcomplex.ι _) (NDelta.pt I)).map (pullback.fst _ _ ≫ U)).map
        FurtherTheory.opValue).edge := by
  have h₁ := ihomEdge_app (cylinderArrows (NDelta.{u} 1)) (NDelta.pt I)
  rw [MonoidalClosed.uncurry_curry] at h₁
  have h₂ := ihomEdge_app (N ≫ Subcomplex.ι _)
    ((liftedNerveMap (DeltaN.changeUniverse 1)).app _ ⟨NDelta.pt I⟩)
  exact (congrArg (fun y => (moduleDiagram q U N).app _ ⟨y⟩) h₁).trans
    (congrArg (((pullback.fst _ _ ≫ U) ≫ FurtherTheory.opValue).app _) (h₂.symm.trans (congrArg
      (fun y => ihomEdge ((N ≫ Subcomplex.ι _).app _ y)) (liftedNerveMap_pt I))))

end Diagram

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {U : V ⟶ PrLTensor.{w, u}}
  [IsDeltaMonoidal 1 (pullback.snd q (NDelta.cut.{u + 1} 1))]
  {A : NDelta.{u + 1} 1 ⟶ pullback q (NDelta.cut.{u + 1} 1)}
  {N : NDelta.{u + 1} 1 ⟶ (selfTensored (pullback.snd q (NDelta.cut.{u + 1} 1)) : SSet.{u + 1})}
  (hq : IsCoCartesianFibration q) (hU : IsOperadMap q PrLTensor.proj.{w, u} U)
  (hN : IsLeftModuleObject (pullback.snd q (NDelta.cut.{u + 1} 1)) A N)

include hq hU hN

/-- The functors of the diagram of a module at the cells of the end `1` are jointly an
equivalence. -/
theorem isEquivalence_pi_functor_moduleDiagram (I : Fin 1 → SimplexCategory) :
    IsEquivalence (Pi.lift fun c : DeltaN.Cell I => (CatInfty.functor ((Ulift.edgeUp
      ((NDelta.cellEdge I c).map (cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ 1))).map
        (moduleDiagram q U N))).hom) :=
  isEquivalence_pi_functor_congr (moduleDiagram_arrowEnd q U N 1 (liftedNerveMap_pt I)).symm
    (fun c => (moduleDiagram_edgeMk q U N 1 (DeltaN.cellHom I c).op).symm)
    (IsLeftModuleObject.isEquivalence_pi_functor_cellEdge hq hU hN I)

/-- The functors of the diagram of a module to the end `1` and to the last vertex are jointly an
equivalence. -/
theorem isEquivalence_lift_functor_moduleDiagram (n : ℕ) :
    IsEquivalence (lift
      (CatInfty.functor ((Ulift.edgeUp (edgeAt (cylinderArrows (NDelta.{u} 1))
        (NDelta.pt fun _ => ⦋n⦌))).map (moduleDiagram q U N))).hom
      (CatInfty.functor ((Ulift.edgeUp ((NDelta.lastVertexEdge n).map
        (cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ 0))).map (moduleDiagram q U N))).hom) :=
  isEquivalence_lift_functor_congr (moduleDiagram_edgeAt q U N fun _ => ⦋n⦌).symm
    (moduleDiagram_edgeMk q U N 0 (x := op (DeltaN.of fun _ => ⦋n⦌))
      (y := op (DeltaN.of fun _ => ⦋0⦌))
      (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).symm
    (IsLeftModuleObject.isEquivalence_lift_functor hq hU hN n)

/-- **The algebra of a left module is a monoidal infinity-category.** -/
theorem isDeltaMonoidal_lastPart :
    IsDeltaMonoidal 1 (lastPart.proj (catElements.proj (moduleDiagram q U N))) := by
  have hP := isCoCartesianFibration_catElementsProj (moduleDiagram q U N)
  refine ⟨isCoCartesianFibration_lastPart hP, fun I => ?_⟩
  choose F hF using fun c => IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
    ((NDelta.cellEdge I c).map (cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ 1))
  exact exists_isAssociatedFunctor_of_isPullback
    (isPullback_lastPart (catElements.proj (moduleDiagram q U N))) (NDelta.cellEdge I) F hF
    (isEquivalence_pi_lift_of_functor _ _ (isEquivalence_pi_functor_moduleDiagram hq hU hN I) hF)

/-- **Every left module is a left-tensored infinity-category.** -/
theorem isModuleCategory_target :
    IsModuleCategory (moduleDiagram q U N) (lastPart.proj (catElements.proj (moduleDiagram q U N)))
      (transportArrows.target (catElements.proj (moduleDiagram q U N))) := by
  have hP := isCoCartesianFibration_catElementsProj (moduleDiagram q U N)
  refine ⟨isLeftTensored_target hP (isDeltaMonoidal_lastPart hq hU hN) fun n => ?_,
    transportArrows.isAssociatedMap_target hP⟩
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
    (edgeAt (cylinderArrows (NDelta.{u} 1)) (NDelta.pt fun _ => ⦋n⦌))
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
    ((NDelta.lastVertexEdge n).map (cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ 0))
  exact ⟨G, H, hG, hH, isEquivalence_lift_of_functor _ _ _
    (isEquivalence_lift_functor_moduleDiagram hq hU hN n) hG hH⟩

end InfinityCat
