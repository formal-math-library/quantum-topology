import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.DeformationSquares

/-!
# Images of glued deformations

Maps of prestacks between the corners of two squares that commute with their maps and take points
to points take a deformation glued from one at the apex to one glued from its image.

## Main definitions and results

* `LanglandsSpectral.deformationsSquareMap`: the map of squares of deformations;
* `LanglandsSpectral.IsGluedFrom.image`: the image of a glued deformation is glued from the image.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {Y X U W Y' X' U' W' : Prestack k} {σY : Y.points _⦋0⦌} {σX : X.points _⦋0⦌}
  {σU : U.points _⦋0⦌} {σW : W.points _⦋0⦌} {σY' : Y'.points _⦋0⦌} {σX' : X'.points _⦋0⦌}
  {σU' : U'.points _⦋0⦌} {σW' : W'.points _⦋0⦌}
  {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj} {g : U.obj ⟶ W.obj}
  {a' : Y'.obj ⟶ X'.obj} {c' : Y'.obj ⟶ U'.obj} {f' : X'.obj ⟶ W'.obj} {g' : U'.obj ⟶ W'.obj}
  (h : a ≫ f = c ≫ g) (ha : a.left.app _ σY = σX) (hc : c.left.app _ σY = σU)
  (hf : f.left.app _ σX = σW) (hg : g.left.app _ σU = σW)
  (h' : a' ≫ f' = c' ≫ g') (ha' : a'.left.app _ σY' = σX') (hc' : c'.left.app _ σY' = σU')
  (hf' : f'.left.app _ σX' = σW') (hg' : g'.left.app _ σU' = σW')
  {φY : Y.obj ⟶ Y'.obj} {φX : X.obj ⟶ X'.obj} {φU : U.obj ⟶ U'.obj} {φW : W.obj ⟶ W'.obj}
  (hY : φY.left.app _ σY = σY') (hX : φX.left.app _ σX = σX') (hU : φU.left.app _ σU = σU')
  (hW : φW.left.app _ σW = σW') (hl : a ≫ φX = φY ≫ a') (hr : c ≫ φU = φY ≫ c')
  (hl' : f ≫ φW = φX ≫ f') (hr' : g ≫ φW = φU ≫ g')

/-- The maps at the corners. -/
def deformationsCornerMap : ∀ v : WithInitial WalkingCospan,
    (deformationsSquare K h ha hc hf hg).obj v ⟶ (deformationsSquare K h' ha' hc' hf' hg').obj v :=
  fun v => match v with
  | WithInitial.star => deformationsMap φY hY
  | WithInitial.of WalkingCospan.left => deformationsMap φX hX
  | WithInitial.of WalkingCospan.right => deformationsMap φU hU
  | WithInitial.of WalkingCospan.one => deformationsMap φW hW

/-- **The map of squares of deformations.** -/
def deformationsSquareMap :
    deformationsSquare K h ha hc hf hg ⟶ deformationsSquare K h' ha' hc' hf' hg' :=
  squareTransformation (deformationsCornerMap h ha hc hf hg h' ha' hc' hf' hg' hY hX hU hW)
    (deformationsMap_square hl ha hY hX ha') (deformationsMap_square hr hc hY hU hc')
    (deformationsMap_square hl' hf hX hW hf') (deformationsMap_square hr' hg hU hW hg')

variable (e : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) ⟶
  (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}))

include hX hU hl hr hl' hr' in
/-- **The image of a glued deformation is glued from the image.** -/
theorem IsGluedFrom.image
    {x : SSet.π₀ ((((deformationsSquare K h ha hc hf hg ⋙ squareSpaces e).obj overlapCorner)).obj
      (op apexShape))}
    {z : SSet.π₀ ((((deformationsSquare K h ha hc hf hg ⋙ squareSpaces e).obj gluedCorner)).obj
      (op endShape))}
    (hz : IsGluedFrom (deformationsSquare K h ha hc hf hg ⋙ squareSpaces e) x z) :
    IsGluedFrom (deformationsSquare K h' ha' hc' hf' hg' ⋙ squareSpaces e)
      (SSet.mapπ₀ (((squareSpaces e).map (deformationsMap (K := K) φW hW)).app (op apexShape)) x)
      (SSet.mapπ₀ (((squareSpaces e).map (deformationsMap (K := K) φY hY)).app (op endShape)) z) :=
  IsGluedFrom.map (Functor.whiskerRight (deformationsSquareMap h ha hc hf hg h' ha' hc' hf' hg'
    hY hX hU hW hl hr hl' hr') (squareSpaces e)) hz

end LanglandsSpectral

end
