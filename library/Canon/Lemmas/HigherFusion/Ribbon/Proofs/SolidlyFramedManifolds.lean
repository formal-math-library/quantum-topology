import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Equivalence
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Proofs.Cells
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.InfinityCategory

/-!
# Framed pictures are maps of solidly framed manifolds

The solidly framed manifolds form a simplicial space with the constructible bundles over the
`n`-simplex in degree `n`.  Those that are isomorphic to the stratified space of a cell form a full
part.  With the arrows reversed, and in families over simplices of parameters, this part is
equivalent to the category of cells and framed pictures.

## Main definitions

* `HigherFusion.framedManifolds`: the simplicial space of solidly framed manifolds with walls.
* `HigherFusion.cellManifolds`: the part of the stratified spaces of the cells.
* `HigherFusion.cleanToPictures`, `HigherFusion.cleanToManifolds`: the equivalences.

## Main results

* `HigherFusion.PictureCell.framed_equivalence_cellManifolds`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram.Bisimplicial

noncomputable section

namespace HigherFusion

open Region ConstructibleBundle

/-- The solidly framed manifolds with walls, as a simplicial space (Ayala and Francis, Definitions
2.3 and 2.33).  In degree `n` it consists of the solidly framed constructible bundles over the
`n`-simplex and of their isomorphisms, in families over simplices.

The total space of such a bundle is a fibre bundle over every stratum of the simplex
(`HigherFusion.ConstructibleBundle.isWeaklyConstructible_projection`), and the link maps are
constructible bundles.  The isomorphisms are the homeomorphisms of the total spaces that lift to the
unzips (`HigherFusion.ConstructibleBundle.Chain.laws_iff_exists_homeomorph`).  The fibres are
manifolds of dimension three with surfaces as walls, through which the framing is continuous, or
surfaces alone.  In a family every member satisfies these conditions; the arcs that the link maps
send to a point of a wall may shrink in a family, as the total space does not see their lengths
(`HigherFusion.Cell.exists_homeomorph_thinSlide`). -/
abbrev framedManifolds : SimplicialObject SSet.{0} := fullBundles linkedBundles ⋙ diag

/-- The solidly framed manifolds that are isomorphic to the stratified space of a cell: the
constructible bundles with such fibres over the vertices. -/
abbrev cellManifolds : SimplicialObject SSet.{0} :=
  fullBundles (linkedBundles.withFibres cellRegions) ⋙ diag

/-- The inclusion in all solidly framed manifolds. -/
def cellManifoldsι : cellManifolds ⟶ framedManifolds :=
  Functor.whiskerRight (fullBundlesMap And.left) diag

/-- The bundles whose fibres are the stratified spaces of cells and whose link maps are fibre
bundles over the walls, as solidly framed manifolds. -/
def cleanToCells : cleanBundles cellRegions ⋙ diag ⟶ cellManifolds :=
  Functor.whiskerRight (cleanToLinked fun _ _ => Cell.isBoundedManifold_region _) diag

/-- **The solidly framed bundles whose fibres are the stratified spaces of cells are the solidly
framed manifolds that are isomorphic to these spaces**, up to weak equivalences in every degree from
those whose link maps are fibre bundles over the walls. -/
theorem solidlyFramed_equivalence_cellManifolds (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((Functor.whiskerRight (cleanBundlesι cellRegions) diag :
      _ ⟶ solidlyFramed).app N) ∧ IsWeakEquivalence (cleanToCells.app N) :=
  ⟨isWeakEquivalence_cleanBundlesι N, isWeakEquivalence_cleanToLinked _ N⟩

/-- The framed pictures that restrict to the stratified spaces, as bundles over the walls, among all
framed pictures. -/
def cleanToPictures : levelNerve cleanPairs ⟶ levelNerve PictureCell.framed :=
  levelNerveMap cleanPairsι ≫ pairToPictures

/-- A map to the bundles with given fibres, with values whose link maps are fibre bundles over the
walls, as a map to the part of such bundles. -/
def cleanLift {O : SSet.{0}} {V : O ⟶ regions} {X : SimplicialObject SSet.{0}}
    (f : X ⟶ bundles V ⋙ diag) (hf : ∀ N L (x : (X.obj N).obj L) (d : Fin (L.unop.len + 1)),
      ((LabelledChain.chain ((f.app N).app L x)).bundle d).IsConstructible) :
    X ⟶ cleanBundles V ⋙ diag where
  app N :=
    { app := fun L => TypeCat.ofHom fun x => ⟨(f.app N).app L x, hf N L x⟩
      naturality := fun L L' α => by
        ext x : 3
        have h := ConcreteCategory.congr_hom ((f.app N).naturality α) x
        exact Subtype.ext h }
  naturality N N' θ := by
    ext L x : 5
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality θ) L) x
    exact Subtype.ext h

/-- The bundles of chains of framed pictures that restrict to the stratified spaces, as bundles over
the walls. -/
def cleanToBundles : levelNerve cleanPairs ⟶ cleanBundles cellRegions ⋙ diag :=
  cleanLift (levelNerveMap cleanPairsι ≫ pairToBundles) fun N L
    (x : ComposableArrows (WideSubcategory (cleanPairMaps L)) N.unop.len) _ =>
      (isConstructible_chainBundle_iff
        (x ⋙ wideSubcategoryInclusion _ ⋙ (pairToThin.app L).toFunctor)).2
          fun i _ => (x.map' i (i + 1)).property

/-- The maps of solidly framed manifolds that framed pictures give. -/
def cleanToManifolds : levelNerve cleanPairs ⟶ cellManifolds :=
  cleanToBundles ≫ cleanToCells

/-- A cell goes to its stratified space. -/
theorem fibre_cleanToManifolds (L : SimplexCategoryᵒᵖ)
    (x : ComposableArrows (WideSubcategory (cleanPairMaps L)) 0) (d : Fin (L.unop.len + 1)) :
    (Chain.bundle (Subtype.val ((cleanToManifolds.app (op ⦋0⦌)).app L x)) d).fibre 0 =
      (Cell.region (PairCell.cell x.left.obj)).family :=
  fibre_toConstructible _ (fun _ => Cell.isBoundedManifold_region _) 0

/-- The framed pictures that restrict to the stratified spaces, as bundles over the walls, are all
framed pictures up to homotopy. -/
theorem isWeakEquivalence_cleanToPictures (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (cleanToPictures.app N) :=
  (isWeakEquivalence_cleanPairsι N).comp (isWeakEquivalence_pairToPictures N)

/-- The bundles of chains of framed pictures do not depend on the condition on the restrictions. -/
theorem cleanToBundles_comp (N : SimplexCategoryᵒᵖ) :
    cleanToBundles.app N ≫ (Functor.whiskerRight (cleanBundlesι cellRegions) diag).app N =
      (levelNerveMap cleanPairsι).app N ≫ pairToBundles.app N :=
  rfl

/-- Framed pictures are the maps of solidly framed manifolds. -/
theorem isFullyFaithfulAt_cleanToManifolds (N : SimplexCategoryᵒᵖ) :
    IsFullyFaithfulAt cleanToManifolds N :=
  (isFullyFaithfulAt_of_isWeakEquivalence
    (fun N => (solidlyFramed_equivalence_cellManifolds N).2) N).comp_iff.2 <|
      (isFullyFaithfulAt_of_isWeakEquivalence isWeakEquivalence_cleanBundlesι N).comp_iff.1 <|
        (isFullyFaithfulAt_pairToBundles N).comp_iff.2
          (isFullyFaithfulAt_of_isWeakEquivalence isWeakEquivalence_cleanPairsι N)

/-- Every solidly framed manifold that is isomorphic to the stratified space of a cell comes from
a cell. -/
theorem surjective_cleanToManifolds :
    Function.Surjective (SSet.mapπ₀ (cleanToManifolds.app (op ⦋0⦌))) := fun y => by
  obtain ⟨hc, hm⟩ := solidlyFramed_equivalence_cellManifolds (op ⦋0⦌)
  obtain ⟨c, rfl⟩ := hm.bijective_mapπ₀.2 y
  obtain ⟨x, hx⟩ := surjective_pairToBundles
    (SSet.mapπ₀ ((Functor.whiskerRight (cleanBundlesι cellRegions) diag).app (op ⦋0⦌)) c)
  obtain ⟨x, rfl⟩ := (isWeakEquivalence_cleanPairsι (op ⦋0⦌)).bijective_mapπ₀.2 x
  refine ⟨x, (SSet.mapπ₀_comp_apply (cleanToBundles.app (op ⦋0⦌)) _ x).trans (congrArg _ ?_)⟩
  refine hc.bijective_mapπ₀.1 (Eq.trans ?_ hx)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, cleanToBundles_comp]

/-- **The category of cells and framed pictures is equivalent, with the arrows reversed, to the full
part of the solidly framed manifolds that consists of the stratified spaces of the cells.**

The framed pictures over a simplex of parameters compose as in the category of pictures, and they
restrict as there (`HigherFusion.PictureCell.framed_map_comp`).  They and the part `cellManifolds`
satisfy the Segal condition, and this part is full.  A framed picture is a map of strand regions,
with slabs as walls.  Those that restrict to the stratified spaces, with the middles of the slabs as
walls, and are bundles over the walls there, form a simplicial category.  It has a weak equivalence
in every degree to all framed pictures and a functor to `cellManifolds` that takes every cell to its
stratified space (`HigherFusion.fibre_cleanToManifolds`), is fully faithful in every degree and
meets every path component of objects. -/
theorem PictureCell.framed_equivalence_cellManifolds :
    (∀ (q : ℕ) {J K N : FramedCell q} (f : J ⟶ K) (g : K ⟶ N),
      (f ≫ g).1 = HigherFusion.PictureCell.category.comp g.1 f.1) ∧
    HasSegalSquares (levelNerve PictureCell.framed) ∧ HasSegalSquares cellManifolds ∧
      (∀ N, IsFullyFaithfulAt cellManifoldsι N) ∧ (∀ N, IsWeakEquivalence (cleanToPictures.app N)) ∧
        (∀ N, IsFullyFaithfulAt cleanToManifolds N) ∧
          Function.Surjective (SSet.mapπ₀ (cleanToManifolds.app (op ⦋0⦌))) :=
  ⟨fun _ _ _ _ _ _ => rfl, hasSegalSquares_framed,
    hasSegalSquares_of_isFullyFaithfulAt isFullyFaithfulAt_cleanToManifolds
      surjective_cleanToManifolds ((hasSegalSquares_iff_of_isWeakEquivalence
        isWeakEquivalence_cleanToPictures).2 hasSegalSquares_framed),
    isFullyFaithfulAt_withFibres _ fun _ _ => (Cell.isBoundedManifold_region _).isManifold,
    isWeakEquivalence_cleanToPictures, isFullyFaithfulAt_cleanToManifolds,
    surjective_cleanToManifolds⟩

end HigherFusion

end
