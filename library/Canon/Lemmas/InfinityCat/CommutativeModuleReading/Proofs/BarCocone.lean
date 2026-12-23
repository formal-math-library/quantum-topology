import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Fold
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Proofs.MarkedSteps
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Basic

/-!
# The cocone of the bar construction in the elements of a map of modules

Let `f` be an edge over the active map `⟨2⟩ ⟶ ⟨1⟩` from a pair of modules among presentable
infinity-categories to a module.  Its values on the steps of the intervals with two marked points
have a cocone: the two marked points become one and all steps go there.  If the cocone of `f` on the
bar construction is an operadic colimit, then so is this one.

## Main definitions and results

* `InfinityCat.SemiInertFrom.stepsToPoint`: all points go to one.
* `InfinityCat.PrLTensor.foldValues f`: the values of the edge.
* `InfinityCat.PrLTensor.isOperadicColimit_foldValues`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FurtherNotions.MarkedFin

namespace InfinityCat

/-- The cuts in another universe. -/
theorem MarkedFin.cut_changeUniverse {X Y : (DeltaN.{u} 1)ᵒᵖ} (g : X ⟶ Y)
    (i : Fin (MarkedFin.cut.obj X).card) :
    MarkedFin.cut.map ((DeltaN.changeUniverse.{u + 1, u} 1).map g) i = MarkedFin.cut.map g i := by
  let g' := (DeltaN.changeUniverse.{u + 1, u} 1).map g
  rcases cut_map_cases g i with ⟨h, e⟩ | ⟨h, e⟩ | ⟨d, j, hd, h₁, h₂, e⟩
  · exact (cut_map_eq_base (f := g') (i := i) h).trans e.symm
  · exact (cut_map_eq_marked (f := g') (i := i) h).trans e.symm
  · exact (cut_map_eq_elem (f := g') d hd h₁ h₂).trans e.symm

/-- The steps with two marked points in another universe. -/
theorem TwoPointed.steps_changeUniverse {X Y : (DeltaN.{u} 1)ᵒᵖ} (g : X ⟶ Y) :
    (steps.map ((DeltaN.changeUniverse.{u + 1, u} 1).map g)).right =
      (SemiInertFrom.keepMap id (cutAround.map g) : Fin _ → Option (Fin _)) :=
  congrArg (SemiInertFrom.keepMap id) (funext fun i => congrArg
    (fun x : MarkedPos Unit _ => (MarkedPos.markBase x).relabel NMarked.otherPoint)
      (MarkedFin.cut_changeUniverse g i))

namespace SemiInertFrom

/-- The one point over the end of the active map. -/
def foldPoint : SemiInertOver (ComposableArrows.mk₁ (FinPtd.fold.{u} 2)) :=
  inclEnd.obj ((marked fun _ : Unit => 0).obj (MarkedFin.of 0))

/-- The two marked points of the steps become one. -/
def mergeSteps : cutAround.{u} ⋙ marked id ⋙ inclStart (f := FinPtd.fold 2) ⟶
    cutAround ⋙ MarkedFin.relabel NMarked.keepBoth ⋙ marked (fun _ : Unit => 0) ⋙ inclEnd :=
  Functor.whiskerLeft cutAround mergeMarks

/-- All steps go to the one marked point. -/
def absorbPoints : cutAround.{u} ⋙ MarkedFin.relabel NMarked.keepBoth ⋙
      marked (fun _ : Unit => 0) ⋙ inclEnd (f := FinPtd.fold 2) ⟶
    (Functor.const (DeltaN.{u} 1)ᵒᵖ).obj foldPoint :=
  Functor.whiskerRight absorbMerged (marked (fun _ : Unit => 0) ⋙ inclEnd) ≫
    (Functor.constComp _ _ _).hom

/-- The steps and the two marked points go to one point. -/
def stepsToPoint : cutAround.{u} ⋙ marked id ⋙ inclStart (f := FinPtd.fold 2) ⟶
    (Functor.const (DeltaN.{u} 1)ᵒᵖ).obj foldPoint where
  app X := ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le (1 : Fin 2))
      right := show FinPtd.of.{u} _ ⟶ FinPtd.of (0 + 1) from fun _ => some (Fin.natAdd 0 0)
      w := rfl }
  naturality X Y f := ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    (funext fun i => by
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 ((TwoPointed.steps.map f).prop_hom_right i)
      exact congrArg (Option.bind · fun _ => some (Fin.natAdd 0 0)) hj))

/-- First the two marked points become one, then all steps go there. -/
theorem mergeSteps_absorbPoints : mergeSteps.{u} ≫ absorbPoints = stepsToPoint := by
  refine NatTrans.ext (funext fun X => ObjectProperty.hom_ext _
    (CommaMorphism.ext (Subsingleton.elim _ _) (funext fun i => ?_)))
  change Fin ((cutAround.obj X).card + 2) at i
  change ((merge (cutAround.obj X).card i).bind fun j =>
    (keepMap (fun _ : Unit => 0) (absorbMerged.app X) j).bind some) = some (Fin.natAdd 0 0)
  induction i using Fin.addCases with
  | left i =>
    have h : keepMap (fun _ : Unit => (0 : Fin 1)) (absorbMerged.app X) (Fin.castAdd 1 i) =
        some (Fin.natAdd 0 0) := Fin.addCases_left i
    rw [merge, Fin.addCases_left, Option.bind_some]
    exact congrArg (Option.bind · some) h
  | right i =>
    rw [merge, Fin.addCases_right, Option.bind_some]
    exact congrArg (Option.bind · some) (keepMap_natAdd _ _ 0)

/-- The semi-inert maps of these squares are those of the squares to the identity of `⟨1⟩`. -/
theorem transformationFunctor_stepsToPoint :
    transformationFunctor stepsToPoint.{u} ⋙ SemiInertOver.changeUniverse.{u + 1, u} _ ⋙
        SemiInertOver.toArrows _ =
      (𝟭 (Fin 2)).prod (DeltaN.changeUniverse.{u + 1, u} 1 ⋙ TwoPointed.steps) ⋙
        transformationFunctor TwoPointed.toPoint.ι := by
  have h₁ : (SemiInertOver.toArrows _).obj
      ((SemiInertOver.changeUniverse.{u + 1, u} _).obj foldPoint.{u}) = TwoPointed.toPoint.pt :=
    ObjectProperty.FullSubcategory.ext (congrArg Arrow.mk (funext fun i =>
      congrArg some (Subsingleton.elim (α := Fin 1) _ _)))
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, P⟩
    match i with
    | 0 => rfl
    | 1 => exact h₁
  · rintro ⟨i, P⟩ ⟨j, P'⟩ ⟨f, g⟩
    match i, j, f with
    | 0, 0, f =>
      exact FinPtd.SemiInertArrow.heq rfl rfl (heq_of_eq rfl)
        (heq_of_eq (TwoPointed.steps_changeUniverse g).symm)
    | 0, 1, f => exact FinPtd.SemiInertArrow.heq rfl h₁ (heq_of_eq rfl) (heq_of_eq rfl)
    | 1, 0, f => exact absurd (leOfHom f : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1, f => exact FinPtd.SemiInertArrow.heq h₁ h₁ (heq_of_eq rfl) (heq_of_eq rfl)

end SemiInertFrom

namespace PrLTensor

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
  {X Y : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌} (f : Edge X Y)
  (hf : (commutativeModulesOver.proj proj.{w, u} B).app _ f.edge = (NFin.fold 2).edge)

/-- The values of an edge over the active map `⟨2⟩ ⟶ ⟨1⟩`. -/
noncomputable def foldValues : SSet.uliftFunctor.{u + 1, u}.obj
    (nerve (SemiInertOver (ComposableArrows.mk₁ (FinPtd.fold.{u} 2)))) ⟶ PrLTensor.{w, u} :=
  liftedNerveMap (SemiInertOver.changeUniverse _) ≫
    commutativeModulesOver.valuesOver f.edge (hf.trans (NFin.fold_edge_eq 2))

/-- The products of the values are the infinity-categories of the edge. -/
theorem products_foldValues : products (foldValues f hf) = foldDiagram f hf :=
  Category.assoc _ _ _

/-- The cocone of the edge on the steps is that on the injective maps out of `⟨2⟩`. -/
theorem liftedCocone_foldValues :
    liftedCocone (foldValues f hf) (nerveHomotopy SemiInertFrom.stepsToPoint) =
      liftedNerveMap (DeltaN.changeUniverse 1 ⋙ TwoPointed.steps) ▷ Δ[1] ≫
        modulePairCocone proj.{w, u} B f hf := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine congrArg (f.edge.1.map.app d) (Subtype.ext (Prod.ext ?_ ?_))
  · obtain ⟨⟨x⟩, t⟩ := z
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    change ((transformationFunctor SemiInertFrom.stepsToPoint).obj
      ((stdSimplex.objEquiv t).toOrderHom i, (x : ComposableArrows _ _).obj i)).obj.left =
        (stdSimplex.objEquiv t).toOrderHom i
    generalize (stdSimplex.objEquiv t).toOrderHom i = k
    match k with
    | 0 => rfl
    | 1 => rfl
  · obtain ⟨⟨x⟩, t⟩ := z
    exact congrArg (fun Φ : Fin 2 × (DeltaN.{u} 1)ᵒᵖ ⥤ FinPtd.SemiInertArrow.{u + 1} =>
      (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' x ⋙ Φ)
        SemiInertFrom.transformationFunctor_stepsToPoint

/-- The steps with two marked points, in the next universe, are cofinal. -/
theorem isCofinal_liftedNerveMap_steps :
    IsCofinal (liftedNerveMap (DeltaN.changeUniverse.{u + 1, u} 1 ⋙ TwoPointed.steps)) := by
  have := isIso_liftedNerveMap_changeUniverse.{u}
  have e : liftedNerveMap (DeltaN.changeUniverse.{u + 1, u} 1 ⋙ TwoPointed.steps) =
      (asIso (liftedNerveMap (DeltaN.changeUniverse.{u + 1, u} 1))).hom ≫
        nerveMap TwoPointed.steps := rfl
  rw [e, isCofinal_iso_comp_iff]
  exact TwoPointed.isCofinal_nerveMap_steps

/-- **The cocone of the steps is an operadic colimit** if that of the bar construction is. -/
theorem isOperadicColimit_foldValues [IsSymmetricMonoidal proj.{w, u}]
    (hX : X ∈ (fibre (commutativeModulesOver.proj proj.{w, u} B) (NFin.pt 2)).obj (op ⦋0⦌))
    (hY : Y ∈ (fibre (commutativeModulesOver.proj proj.{w, u} B) (NFin.pt 1)).obj (op ⦋0⦌))
    (h : IsOperadicColimit (nerveMap TwoPointed.cuts ≫ modulePair proj.{w, u} B ⟨X, hX⟩)
      (nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone proj.{w, u} B f hf)
      ((moduleForget proj.{w, u} B).app _ ⟨Y, hY⟩)) :
    IsOperadicColimit
      (ι₀ ≫ liftedCocone (foldValues f hf) (nerveHomotopy SemiInertFrom.stepsToPoint))
      (liftedCocone (foldValues f hf) (nerveHomotopy SemiInertFrom.stepsToPoint))
      ((moduleForget proj.{w, u} B).app _ ⟨Y, hY⟩) := by
  have hy := ι₁_modulePairCocone f hf hY
  rw [← ι₀_modulePairCocone f hf hX] at h
  have h' := (isOperadicColimit_whiskerRight_iff TwoPointed.isCofinal_nerveMap_cuts _ hy).1 h
  have h'' := (isOperadicColimit_whiskerRight_iff isCofinal_liftedNerveMap_steps _ hy).2 h'
  rw [liftedCocone_foldValues, ι₀_comp_assoc]
  exact h''

end PrLTensor

end InfinityCat
