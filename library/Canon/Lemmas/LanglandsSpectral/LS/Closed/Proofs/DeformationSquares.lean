import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.DeformationSpaces
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationGluing

/-!
# Squares of deformations as squares of relative spaces

A square of prestacks with compatible points gives a square of left fibrations of deformations,
and its spaces of maps over a square of simplicial modules are those of the pointed prestacks
relative to the augmentations.

## Main definitions and results

* `LanglandsSpectral.squareTransformation`: a map of squares from its components;
* `LanglandsSpectral.deformationsSquareToRelative`, an isomorphism.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace LanglandsSpectral

section Transformation

variable {C : Type*} [Category* C] {G G' : WithInitial WalkingCospan ⥤ C}
  (τ : ∀ v, G.obj v ⟶ G'.obj v)

/-- A family of maps that commutes with the four maps of a square is natural. -/
def squareTransformation
    (hl : G.map (WithInitial.homTo WalkingCospan.left) ≫ τ leftCorner =
      τ gluedCorner ≫ G'.map (WithInitial.homTo WalkingCospan.left))
    (hr : G.map (WithInitial.homTo WalkingCospan.right) ≫ τ rightCorner =
      τ gluedCorner ≫ G'.map (WithInitial.homTo WalkingCospan.right))
    (hl' : G.map (WithInitial.incl.map WalkingCospan.Hom.inl) ≫ τ overlapCorner =
      τ leftCorner ≫ G'.map (WithInitial.incl.map WalkingCospan.Hom.inl))
    (hr' : G.map (WithInitial.incl.map WalkingCospan.Hom.inr) ≫ τ overlapCorner =
      τ rightCorner ≫ G'.map (WithInitial.incl.map WalkingCospan.Hom.inr)) : G ⟶ G' where
  app := τ
  naturality := by
    have hstar : ∀ c : WalkingCospan, G.map (WithInitial.homTo c) ≫ τ (WithInitial.incl.obj c) =
        τ gluedCorner ≫ G'.map (WithInitial.homTo c) := by
      rintro (_ | _ | _)
      · have e : WithInitial.homTo WalkingCospan.one = WithInitial.homTo WalkingCospan.left ≫
            WithInitial.incl.map WalkingCospan.Hom.inl := WithInitial.starInitial.hom_ext _ _
        rw [e, G.map_comp, G'.map_comp, Category.assoc, hl', reassoc_of% hl]
      · exact hl
      · exact hr
    have hincl : ∀ {c c' : WalkingCospan} (m : c ⟶ c'),
        G.map (WithInitial.incl.map m) ≫ τ (WithInitial.incl.obj c') =
          τ (WithInitial.incl.obj c) ≫ G'.map (WithInitial.incl.map m) := by
      rintro _ _ (⟨⟩ | _ | _)
      · refine Eq.trans ?_ ((congrArg (τ _ ≫ ·) ((congrArg G'.map
          (WithInitial.incl.map_id _)).trans (G'.map_id _))).trans (Category.comp_id _)).symm
        exact (congrArg (· ≫ τ _) ((congrArg G.map (WithInitial.incl.map_id _)).trans
          (G.map_id _))).trans (Category.id_comp _)
      · exact hl'
      · exact hr'
    rintro (v | _) (v' | _) m
    · exact hincl m
    · exact m.elim
    · exact (congrArg (fun n => G.map n ≫ τ _) (WithInitial.starInitial.hom_ext m _)).trans
        ((hstar v').trans (congrArg (fun n => τ _ ≫ G'.map n)
          (WithInitial.starInitial.hom_ext m _).symm))
    · rw [show m = 𝟙 WithInitial.star from WithInitial.starInitial.hom_ext _ _, G.map_id, G'.map_id,
        Category.id_comp, Category.comp_id]

end Transformation

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {Y X U W : Prestack k} {σY : Y.points _⦋0⦌} {σX : X.points _⦋0⦌} {σU : U.points _⦋0⦌}
  {σW : W.points _⦋0⦌} {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj}
  {g : U.obj ⟶ W.obj} (h : a ≫ f = c ≫ g) (ha : a.left.app _ σY = σX)
  (hc : c.left.app _ σY = σU) (hf : f.left.app _ σX = σW) (hg : g.left.app _ σU = σW)

variable (K) in
/-- The square of deformations. -/
abbrev deformationsSquare : WithInitial WalkingCospan ⥤
    Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) :=
  gluingSquare (deformationsMap_square (K := K) h ha hc hf hg)

variable {mY : pointShape K ⟶ Y.obj} {mX : pointShape K ⟶ X.obj} {mU : pointShape K ⟶ U.obj}
  {mW : pointShape K ⟶ W.obj} (hσY : Y.proj.app _ σY = pointVertex K)
  (hσX : X.proj.app _ σX = pointVertex K) (hσU : U.proj.app _ σU = pointVertex K)
  (hσW : W.proj.app _ σW = pointVertex K) (hmY : mY.left = SSet.const σY)
  (hmX : mX.left = SSet.const σX) (hmU : mU.left = SSet.const σU) (hmW : mW.left = SSet.const σW)
  (wa : mY ≫ a = mX) (wc : mY ≫ c = mU) (wf : mX ≫ f = mW) (wg : mU ≫ g = mW)

include h in
/-- The pointed square commutes. -/
theorem underHom_square :
    (Under.homMk a wa : Under.mk mY ⟶ Under.mk mX) ≫ (Under.homMk f wf : _ ⟶ Under.mk mW) =
      (Under.homMk c wc : Under.mk mY ⟶ Under.mk mU) ≫ (Under.homMk g wg : _ ⟶ Under.mk mW) :=
  Under.UnderMorphism.ext h

/-- The square of pointed prestacks. -/
abbrev pointedSquare : WithInitial WalkingCospan ⥤ Under (pointShape K) :=
  gluingSquare (underHom_square h wa wc wf wg)

variable (e : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) ⟶
  (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}))

/-- **Deformations over the shapes of a square, as relative spaces**, at a corner. -/
def deformationsCornerToRelative : ∀ v : WithInitial WalkingCospan,
    (deformationsSquare K h ha hc hf hg ⋙ squareSpaces e).obj v ⟶
      (pointedSquare h wa wc wf wg ⋙ relativeSpaces (shapeEnd e) (shapeEndToPoint K _)).obj v :=
  fun v => match v with
  | WithInitial.star =>
    { app := deformationsToRelative e hσY hmY
      naturality := fun _ _ m => deformationsToRelative_naturality e hσY hmY m }
  | WithInitial.of WalkingCospan.left =>
    { app := deformationsToRelative e hσX hmX
      naturality := fun _ _ m => deformationsToRelative_naturality e hσX hmX m }
  | WithInitial.of WalkingCospan.right =>
    { app := deformationsToRelative e hσU hmU
      naturality := fun _ _ m => deformationsToRelative_naturality e hσU hmU m }
  | WithInitial.of WalkingCospan.one =>
    { app := deformationsToRelative e hσW hmW
      naturality := fun _ _ m => deformationsToRelative_naturality e hσW hmW m }

/-- **Deformations over the shapes of a square are the relative spaces.** -/
def deformationsSquareToRelative : deformationsSquare K h ha hc hf hg ⋙ squareSpaces e ⟶
    pointedSquare h wa wc wf wg ⋙ relativeSpaces (shapeEnd e) (shapeEndToPoint K _) :=
  squareTransformation
    (deformationsCornerToRelative h ha hc hf hg hσY hσX hσU hσW hmY hmX hmU hmW wa wc wf wg e)
    (NatTrans.ext (funext fun j => deformationsToRelative_postcomp e hσY hmY hσX hmX a ha wa j))
    (NatTrans.ext (funext fun j => deformationsToRelative_postcomp e hσY hmY hσU hmU c hc wc j))
    (NatTrans.ext (funext fun j => deformationsToRelative_postcomp e hσX hmX hσW hmW f hf wf j))
    (NatTrans.ext (funext fun j => deformationsToRelative_postcomp e hσU hmU hσW hmW g hg wg j))

/-- It is an isomorphism. -/
theorem isIso_deformationsSquareToRelative : IsIso
    (deformationsSquareToRelative h ha hc hf hg hσY hσX hσU hσW hmY hmX hmU hmW wa wc wf wg e) := by
  have : ∀ v, IsIso ((deformationsSquareToRelative h ha hc hf hg hσY hσX hσU hσW hmY hmX hmU hmW
      wa wc wf wg e).app v) := by
    rintro ((_ | _ | _) | _)
    · have : ∀ j, IsIso ((deformationsCornerToRelative h ha hc hf hg hσY hσX hσU hσW hmY hmX hmU
        hmW wa wc wf wg e (WithInitial.of WalkingCospan.one)).app j) := fun j =>
          isIso_deformationsToRelative e hσW hmW j
      exact NatIso.isIso_of_isIso_app (deformationsCornerToRelative h ha hc hf hg hσY hσX hσU hσW
        hmY hmX hmU hmW wa wc wf wg e (WithInitial.of WalkingCospan.one))
    · have : ∀ j, IsIso ((deformationsCornerToRelative h ha hc hf hg hσY hσX hσU hσW hmY hmX hmU
        hmW wa wc wf wg e (WithInitial.of WalkingCospan.left)).app j) := fun j =>
          isIso_deformationsToRelative e hσX hmX j
      exact NatIso.isIso_of_isIso_app (deformationsCornerToRelative h ha hc hf hg hσY hσX hσU hσW
        hmY hmX hmU hmW wa wc wf wg e (WithInitial.of WalkingCospan.left))
    · have : ∀ j, IsIso ((deformationsCornerToRelative h ha hc hf hg hσY hσX hσU hσW hmY hmX hmU
        hmW wa wc wf wg e (WithInitial.of WalkingCospan.right)).app j) := fun j =>
          isIso_deformationsToRelative e hσU hmU j
      exact NatIso.isIso_of_isIso_app (deformationsCornerToRelative h ha hc hf hg hσY hσX hσU hσW
        hmY hmX hmU hmW wa wc wf wg e (WithInitial.of WalkingCospan.right))
    · have : ∀ j, IsIso ((deformationsCornerToRelative h ha hc hf hg hσY hσX hσU hσW hmY hmX hmU
        hmW wa wc wf wg e WithInitial.star).app j) := fun j =>
          isIso_deformationsToRelative e hσY hmY j
      exact NatIso.isIso_of_isIso_app (deformationsCornerToRelative h ha hc hf hg hσY hσX hσU hσW
        hmY hmX hmU hmW wa wc wf wg e WithInitial.star)
  exact NatIso.isIso_of_isIso_app _

end LanglandsSpectral

end
