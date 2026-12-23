import Canon.HigherFusion.Condensation.Proofs.FullSub.Hom
import Canon.Lemmas.HigherCat.Proofs.FullSegalParts
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Proofs.Cells
import Canon.Lemmas.HigherFusion.Ribbon.Framings.StraightToFull
import Canon.Lemmas.HigherFusion.Ribbon.Framings.StraightToUnfolded
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.SolidlyFramedManifolds

/-!
# Framed pictures and solidly framed manifolds

The constructible bundles over the simplices with a solid framing form the `∞`-category of solidly
framed manifolds.  The stratified spaces of the cells are some of its objects.  The category of
cells and framed pictures, in families over simplices of parameters, is equivalent to the full
subcategory on them.

## Main definitions

* `HigherFusion.solidManifolds`: the solidly framed manifolds with walls, as a simplicial space.
* `HigherFusion.cellClass`: the class of the stratified space of a cell.
* `HigherFusion.cylinders`: the reversed cylinders of chains of framed pictures.

## Main results

* `HigherFusion.PictureCell.framed_equivalence_solidManifolds`
* `HigherFusion.exists_fullSub_of_solidManifolds`: the same for all simplicial spaces that are
  weakly equivalent to that of the solidly framed manifolds.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram.Bisimplicial
open HigherCat.NUpleSimplicialSpace (objMap)

noncomputable section

namespace HigherFusion

open Condensation Region ConstructibleBundle

/-- The solidly framed manifolds with walls, as a simplicial space (Ayala and Francis, Definitions
2.11 and 2.33).  In degree `n` it consists of the constructible bundles over the `n`-simplex with a
solid framing, that is an injection of the fibrewise constructible tangent bundle into the trivial
bundle `ℝ³`, and of their isomorphisms, in families over simplices.  Such an injection lifts the
tangent functor to the vector spaces with an injection to `ℝ³`
(`HigherFusion.WalledBundle.SolidFraming.lift`).  The map to the constructible bundles without solid
framings is `HigherFusion.forgetSolid`.

A bundle is given by smooth resolutions of the closures of its strata and by the link maps.  The
projection of its total space to the simplex is a weakly constructible bundle
(`HigherFusion.WalledBundle.isWeaklyConstructible_projection`).  The fibres are conically smooth
stratified spaces (`HigherFusion.WalledFamily.IsManifold.existsUnique_conicallySmoothStructure`),
manifolds of dimension three with surfaces as the only other strata, or surfaces alone.  All bundles
with such fibres over the vertices are taken, so these manifolds are a full part of the solidly
framed stratified spaces.  Those whose framing has no folds at the walls, the cells among them,
satisfy the Segal condition (`HigherFusion.hasSegalSquares_unfoldedBundles`). -/
abbrev solidManifolds : SimplicialObject SSet.{0} := solidBundles ⋙ diag

/-- The class of the stratified space of a cell among the solidly framed manifolds. -/
def cellClass (J : FramedCell 0) :
    SSet.π₀ ((flagged.obj solidManifolds).obj (op (zeroIndex 1))) :=
  SSet.π₀.mk (toFlagged (X := solidManifolds) J.cell.solidManifold)

/-- The reversed cylinders of chains of framed pictures that restrict to the stratified spaces: the
constructible bundles over the simplices with these restrictions as link maps. -/
def cylinders : levelNerve cleanPairs ⟶ walledBundles ⋙ diag :=
  (cleanToManifolds ≫ cellManifoldsι) ≫ Functor.whiskerRight forgetFramings diag

/-- The link maps of a reversed cylinder are the maps of stratified spaces. -/
theorem link_cylinders {n : ℕ} (x : ComposableArrows (WideSubcategory (cleanPairMaps (op ⦋0⦌))) n)
    {i j : Fin (n + 1)} (h : i ≤ j) {w} (hw : w ∈ ((WalledBundle.Chain.bundle
      ((cylinders.app (op ⦋n⦌)).app (op ⦋0⦌) x).1 0).unzip j).space) (hi : w.2.2 ∈ face i j) :
    (WalledBundle.Chain.bundle ((cylinders.app (op ⦋n⦌)).app (op ⦋0⦌) x).1 0).link i j h w =
      Map.ψ (x.map (homOfLE h)).1.1.2 (w.1, w.2.1) :=
  let y : ComposableArrows (RegionCell Cell.region 0) n :=
    x ⋙ wideSubcategoryInclusion _ ⋙ (pairToThin.app (op ⦋0⦌)).toFunctor
  (SimplexBundle.ofMaps_of_mem (hid := y.map_id) (hcomp := fun _ _ _ h h' =>
    (y.map_comp (homOfLE h) (homOfLE h')).symm) h hw.2 hi).1

/-- If the simplicial space of the solidly framed manifolds is weakly equivalent to another one `Y`,
in every degree, then the category of cells and framed pictures, in families over simplices of
parameters, is equivalent to the full subcategory of `Y` on the images of the stratified spaces of
the cells.  The equivalence takes every cell to this image, and a chain of framed pictures that
restrict to the stratified spaces to the image of its reversed cylinder with a solid framing. -/
theorem exists_fullSub_of_solidManifolds {Y : SimplicialObject SSet.{0}} (F : solidManifolds ⟶ Y)
    (hF : ∀ N, IsWeakEquivalence (F.app N)) :
    ∃ e : InfinityEquivalence (flagged.obj (levelNerve PictureCell.framed))
        (fullSub (flagged.obj Y) (Set.range fun J : FramedCell 0 =>
          SSet.π₀.mk (toFlagged ((F.app _).app _ J.cell.solidManifold)))),
      (∀ J : FramedCell 0, ∃ y,
        objMap (fullSubι _ _) y = toFlagged ((F.app _).app _ J.cell.solidManifold) ∧
          e.Matches (toFlagged (ComposableArrows.mk₀ J)) y) ∧
      ∀ {n} (x : ((levelNerve cleanPairs) _⦋n⦌) _⦋0⦌), ∃ t y,
        ((Functor.whiskerRight forgetSolid diag).app _).app _ t = (cylinders.app _).app _ x ∧
          ((fullSubι _ _).app _).app _ y = toFlagged ((F.app _).app _ t) ∧
            e.Matches (toFlagged ((cleanToPictures.app _).app _ x)) y := by
  let z (J : FramedCell 0) : ((levelNerve cleanPairs) _⦋0⦌) _⦋0⦌ :=
    ComposableArrows.mk₀ (⟨(J : PairCell 0)⟩ : WideSubcategory (cleanPairMaps (op ⦋0⦌)))
  have hz (J : FramedCell 0) : (cleanToPictures.app _).app _ (z J) = ComposableArrows.mk₀ J :=
    ComposableArrows.ext₀ rfl
  have ht (J : FramedCell 0) : ∃ t : ((straightBundles linkedBundles ⋙ diag) _⦋0⦌) _⦋0⦌,
      ((Functor.whiskerRight (straightToFull linkedBundles) diag).app _).app _ t =
          ((cleanToManifolds ≫ cellManifoldsι).app _).app _ (z J) ∧
        ((Functor.whiskerRight straightToSolid diag).app _).app _ t = J.cell.solidManifold :=
    exists_straightToSolid_eq _ J.cell.isBoundedManifold_region.isManifold
      J.cell.isBoundedManifold_region.isFibreBundle (fibre_cleanToManifolds (op ⦋0⦌) (z J) 0)
  choose t ht ht' using ht
  have hY (J : FramedCell 0) : toFlagged (((Functor.whiskerRight straightToSolid diag ≫ F).app
      (op ⦋0⦌)).app (op ⦋0⦌) (t J)) = toFlagged ((F.app _).app _ J.cell.solidManifold) :=
    congrArg (fun x => toFlagged ((F.app (op ⦋0⦌)).app (op ⦋0⦌) x)) (ht' J)
  have hγ := isWeakEquivalence_straightToFull linkedBundles
  obtain ⟨e, he⟩ := InfinityEquivalence.exists_fullSub_of_zigzag (S := Set.range
      fun J : FramedCell 0 => SSet.π₀.mk (toFlagged ((F.app _).app _ J.cell.solidManifold)))
    (β := cleanToManifolds ≫ cellManifoldsι) (δ := Functor.whiskerRight straightToSolid diag ≫ F)
    hasSegalSquares_framed isWeakEquivalence_cleanToPictures
    (fun N => (isFullyFaithfulAt_withFibres _
      (fun _ _ => (Cell.isBoundedManifold_region _).isManifold) N).comp_iff.2
        (isFullyFaithfulAt_cleanToManifolds N)) hγ
    (fun N => (isFullyFaithfulAt_of_isWeakEquivalence hF N).comp_iff.2
      ((isFullyFaithfulAt_unfoldedBundlesι N).comp_iff.2
        (isFullyFaithfulAt_of_isWeakEquivalence isWeakEquivalence_straightToUnfolded N)))
    fun c => by
      constructor
      · rintro ⟨J, rfl⟩
        exact ⟨z J, t J, congrArg SSet.π₀.mk (ht J).symm, congrArg SSet.π₀.mk (hY J)⟩
      · rintro ⟨x, s, h, rfl⟩
        obtain ⟨J, rfl⟩ : ∃ J, z J = x := ⟨x.left.obj, ComposableArrows.ext₀ rfl⟩
        have hs : SSet.π₀.mk (t J) = SSet.π₀.mk s :=
          (hγ _).bijective_mapπ₀.1 ((congrArg SSet.π₀.mk (ht J)).trans h)
        exact ⟨J, (congrArg SSet.π₀.mk (hY J)).symm.trans
          (mk_toFlagged_eq.2 (congrArg (SSet.mapπ₀ _) hs))⟩
  refine ⟨e, fun J => ?_, fun {n} x => ?_⟩
  · obtain ⟨y, hy, h⟩ := he (z J) (t J) (congrArg SSet.π₀.mk (ht J).symm)
    exact ⟨y, hy.trans (hY J), (congrArg (fun x => e.Matches (toFlagged x) y) (hz J)).mp h⟩
  · obtain ⟨s, hs⟩ := Canon.surjective_app_zero_of_rlp
      (rlp_monomorphisms_straightToFull linkedBundles (op ⦋n⦌) (op ⦋0⦌))
      (((cleanToManifolds ≫ cellManifoldsι).app _).app _ x)
    obtain ⟨y, hy, h⟩ := he x s (congrArg SSet.π₀.mk hs.symm)
    exact ⟨_, y, congrArg (((Functor.whiskerRight forgetFramings diag).app _).app _) hs, hy, h⟩

/-- `HigherFusion.PictureCell.category`: **with the arrows reversed, the category of cells and
framed pictures, in families over simplices of parameters, is equivalent as an `∞`-category to the
full subcategory of the solidly framed manifolds on the stratified spaces of the cells.**

The solidly framed manifolds are those of Ayala and Francis (Definition 2.33): constructible bundles
over the simplices with an injection of the fibrewise constructible tangent bundle into the trivial
bundle `ℝ³`.  The framed pictures over a simplex of parameters compose as in the category of
pictures, and they restrict as there (`HigherFusion.PictureCell.framed_map_comp`).  Both sides
satisfy the Segal condition, and the equivalence is one of their univalent completions.  It takes
every cell to its stratified space, and a chain of framed pictures to its reversed cylinder with a
solid framing.  This is said for the pictures that restrict to the stratified spaces, as bundles
over the walls, and these are all up to homotopy
(`HigherFusion.isWeakEquivalence_cleanToPictures`). -/
theorem PictureCell.framed_equivalence_solidManifolds :
    (∀ (q : ℕ) {J K N : FramedCell q} (f : J ⟶ K) (g : K ⟶ N),
      (f ≫ g).1 = HigherFusion.PictureCell.category.comp g.1 f.1) ∧
    IsFullyFaithful (fullSubι (flagged.obj solidManifolds) (Set.range cellClass)) ∧
    ∃ e : InfinityEquivalence (flagged.obj (levelNerve PictureCell.framed))
        (fullSub (flagged.obj solidManifolds) (Set.range cellClass)),
      (∀ J : FramedCell 0, ∃ y, objMap (fullSubι _ _) y = toFlagged J.cell.solidManifold ∧
        e.Matches (toFlagged (ComposableArrows.mk₀ J)) y) ∧
      ∀ {n} (x : ((levelNerve cleanPairs) _⦋n⦌) _⦋0⦌), ∃ t y,
        ((Functor.whiskerRight forgetSolid diag).app _).app _ t = (cylinders.app _).app _ x ∧
          ((fullSubι _ _).app _).app _ y = toFlagged t ∧
            e.Matches (toFlagged ((cleanToPictures.app _).app _ x)) y :=
  ⟨fun _ _ _ _ _ _ => rfl, isFullyFaithful_fullSubι _ _,
    exists_fullSub_of_solidManifolds (𝟙 solidManifolds) fun _ => isWeakEquivalence_of_isIso _⟩

end HigherFusion

end
