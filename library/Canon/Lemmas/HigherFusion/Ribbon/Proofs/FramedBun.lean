import Canon.Lemmas.HigherFusion.Ribbon.Bun.FramedEquivalence
import Canon.Lemmas.HigherFusion.Ribbon.Framings.SolidToLifted
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.SolidManifolds

/-!
# Framed pictures and solidly framed constructible bundles

The constructible bundles over the simplices with a solid framing form the `∞`-category of solidly
framed stratified spaces.  The category of cells and framed pictures, in families over simplices of
parameters, is equivalent to its full subcategory on the stratified spaces of the cells.

## Main definitions

* `HigherFusion.solidToBun`: the total spaces of the solidly framed resolved bundles.
* `HigherFusion.cellBundle`: the stratified space of a cell, as a solidly framed constructible
  bundle over the point.

## Main results

* `HigherFusion.isWeakEquivalence_solidToBun`
* `HigherFusion.PictureCell.framed_equivalence_framedBun`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram.Bisimplicial
open HigherCat.NUpleSimplicialSpace (objMap)

noncomputable section

namespace HigherFusion

open Condensation

/-- The total spaces of the solidly framed resolved bundles. -/
def solidToBun : solidManifolds ⟶ framedBun ⋙ diag :=
  Functor.whiskerRight (solidToLifted ≫ liftedToBun) diag

/-- **The simplicial space of the solidly framed resolved bundles is equivalent to that of the
solidly framed constructible bundles.** -/
theorem isWeakEquivalence_solidToBun (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (solidToBun.app N) :=
  (isWeakEquivalence_diag_map _ (isWeakEquivalence_solidToLifted N)).comp
    (isWeakEquivalence_liftedToBun N)

/-- The stratified space of a cell, as a solidly framed constructible bundle over the point. -/
def cellBundle (J : FramedCell 0) : ((framedBun ⋙ diag) _⦋0⦌) _⦋0⦌ :=
  (solidToBun.app _).app _ J.cell.solidManifold

/-- The class of the stratified space of a cell among the solidly framed stratified spaces. -/
def cellBundleClass (J : FramedCell 0) :
    SSet.π₀ ((flagged.obj (framedBun ⋙ diag)).obj (op (zeroIndex 1))) :=
  SSet.π₀.mk (toFlagged (cellBundle J))

/-- `HigherFusion.PictureCell.category`: **with the arrows reversed, the category of cells and
framed pictures, in families over simplices of parameters, is equivalent as an `∞`-category to the
full subcategory of the solidly framed stratified spaces on those of the cells.**

The solidly framed stratified spaces are those of Ayala and Francis (Definitions 2.3 and 2.33), with
manifolds with walls as fibres.  Their tangent functor leads from the exit paths to the vector
spaces and their injections.  In degree `n` the simplicial space `HigherFusion.framedBun` consists
of the constructible bundles over the `n`-simplex
(`HigherFusion.SmoothSpace.isConstructibleBundle_iff`) with a lift of this functor to the vector
spaces with an injection to `ℝ³` (`HigherFusion.WalledBundle.bijective_framing_functor`).

The framed pictures are the image of `HigherFusion.FramedPictureCell.incl`.  Those over a fixed
simplex of parameters compose as in the category of pictures, and they restrict as there
(`HigherFusion.PictureCell.framed_map_comp`).  The equivalence is one of univalent completions.  It
takes every cell to its stratified space, and a chain of framed pictures to the total space of its
reversed cylinder, whose link maps are the maps of the stratified spaces
(`HigherFusion.link_cylinders`), with a solid framing.  This is said for the pictures that restrict
to the stratified spaces, as bundles over the walls, and these are all up to homotopy
(`HigherFusion.isWeakEquivalence_cleanToPictures`).  All pictures come from the framed ones by
turning the frames (`HigherFusion.isEquivalence_framedToTurned_and_existsUnique`). -/
theorem PictureCell.framed_equivalence_framedBun :
    (∀ (q : ℕ) (J K : FramedCell q) (f : PictureCell.mk K.cell ⟶ PictureCell.mk J.cell),
      (∃ g : J ⟶ K, g.1 = f) ↔ f.tube.param = OrderHom.id ∧
        ∃ g : FramedPictureCell.mk K.cell ⟶ FramedPictureCell.mk J.cell,
          FramedPictureCell.incl.map g = f) ∧
    (∀ (q : ℕ) {J K N : FramedCell q} (f : J ⟶ K) (g : K ⟶ N),
      (f ≫ g).1 = HigherFusion.PictureCell.category.comp g.1 f.1) ∧
    IsFullyFaithful (fullSubι (flagged.obj (framedBun ⋙ diag)) (Set.range cellBundleClass)) ∧
    ∃ e : InfinityEquivalence (flagged.obj (levelNerve PictureCell.framed))
        (fullSub (flagged.obj (framedBun ⋙ diag)) (Set.range cellBundleClass)),
      (∀ J : FramedCell 0, ∃ y, objMap (fullSubι _ _) y = toFlagged (cellBundle J) ∧
        e.Matches (toFlagged (ComposableArrows.mk₀ J)) y) ∧
      ∀ {n} (x : ((levelNerve cleanPairs) _⦋n⦌) _⦋0⦌), ∃ t y,
        ((Functor.whiskerRight forgetSolid diag).app _).app _ t = (cylinders.app _).app _ x ∧
          ((fullSubι _ _).app _).app _ y = toFlagged ((solidToBun.app _).app _ t) ∧
            e.Matches (toFlagged ((cleanToPictures.app _).app _ x)) y :=
  ⟨fun _ _ _ _ => ⟨fun ⟨g, e⟩ => e ▸ ⟨g.2.1, ⟨g.1, g.2.2⟩, rfl⟩,
      fun ⟨h, g, e⟩ => ⟨⟨g.1, (congrArg (fun f => f.tube.param) e).trans h, g.2⟩, e⟩⟩,
    fun _ _ _ _ _ _ => rfl, isFullyFaithful_fullSubι _ _,
    exists_fullSub_of_solidManifolds solidToBun isWeakEquivalence_solidToBun⟩

end HigherFusion

end
