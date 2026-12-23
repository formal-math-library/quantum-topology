import Canon.Lemmas.AdditionalLemmas.SegalCompletion.ArrowRows
import Canon.Lemmas.HigherCat.Proofs.SegalDescent
import Canon.Lemmas.HigherCat.SimplicialCategories
import Canon.Lemmas.HigherFusion.Ribbon.Cells.FatChains
import Canon.Lemmas.HigherFusion.Ribbon.Cells.FramedPictures
import Canon.Lemmas.HigherFusion.Ribbon.Cells.ThinChains
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.StandardCells
import Canon.Lemmas.HigherFusion.Ribbon.Strata.IsoDegree
import Canon.Lemmas.HigherFusion.Ribbon.Strata.ObjectSharp
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Strict

/-!
# Framed pictures and bundles whose fibres are the stratified spaces of cells

The framed pictures over simplices of parameters are the solidly framed constructible bundles over
simplices whose fibres are the stratified spaces of the cells, up to homotopy.

## Main definitions

* `HigherFusion.solidlyFramed`: the simplicial space of these bundles.
* `HigherFusion.pairToPictures`, `HigherFusion.pairToBundles`: the equivalences with it and with the
  chains of framed pictures, from the framed pictures that restrict to the stratified spaces.

## Main results

* `HigherFusion.PictureCell.framed_equivalence_solidlyFramed`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram.Bisimplicial

noncomputable section

namespace HigherFusion

open Region

/-- The solidly framed constructible bundles over simplices whose fibres are the stratified spaces
of the cells, and their isomorphisms.  Up to weak equivalence these are the solidly framed manifolds
that are isomorphic to such a space (`HigherFusion.solidlyFramed_equivalence_cellManifolds`). -/
abbrev solidlyFramed : SimplicialObject SSet.{0} := bundles cellRegions ⋙ diag

/-- The framed pictures that restrict to the stratified spaces, as framed pictures. -/
def pairToPictures : levelNerve pairCells ⟶ levelNerve PictureCell.framed :=
  levelNerveMap pairToFat ≫ levelNerveMap PictureCell.framedIso.inv

/-- The bundles of chains of framed pictures that restrict to the stratified spaces, with the
isomorphisms that are the identity of the fibres. -/
def pairToRigid : levelNerve pairCells ⟶ rigidBundles cellRegions ⋙ diag :=
  levelNerveMap pairToThin ≫ thinToRigid ≫
    Functor.whiskerLeft _ AdditionalLemmas.SegalCompletion.toDiag

/-- The bundles of chains of framed pictures that restrict to the stratified spaces. -/
def pairToBundles : levelNerve pairCells ⟶ solidlyFramed :=
  pairToRigid ≫ Functor.whiskerRight (rigidBundlesι cellRegions) diag

/-- The framed pictures that restrict to the stratified spaces are, up to homotopy, all framed
pictures. -/
theorem isWeakEquivalence_pairToPictures (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (pairToPictures.app N) :=
  (isWeakEquivalence_pairToFat N).comp (isWeakEquivalence_of_isIso _)

/-- Chains of framed pictures are, up to homotopy, bundles with given fibres. -/
theorem isWeakEquivalence_pairToRigid (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (pairToRigid.app N) :=
  (isWeakEquivalence_pairToThin N).comp ((isWeakEquivalence_thinToRigid N).comp
    (AdditionalLemmas.SegalCompletion.isWeakEquivalence_toDiag
      (Region.isWeakEquivalence_rigidBundles_map _ _)))

/-- The stratified space of a cell over a simplex is isomorphic to a constant one. -/
theorem exists_constant_iso_region (p : ℕ) (J : SimplexCell p) : ∃ C : Region (.simplex 0),
    Nonempty (constant C p ≅ (Cell.region J.cell : Region (.simplex p))) :=
  have ⟨e⟩ := nonempty_thinIso_standard J
  ⟨(Cell.standard J.cell.len).region, ⟨e.hom, e.inv, e.inv_hom_id, e.hom_inv_id⟩⟩

/-- The framed pictures are the morphisms of the simplicial space of bundles. -/
theorem isFullyFaithfulAt_pairToBundles (N : SimplexCategoryᵒᵖ) :
    IsFullyFaithfulAt pairToBundles N :=
  (isFullyFaithfulAt_rigidBundlesι exists_constant_iso_region N).comp_iff.2
    (isFullyFaithfulAt_of_isWeakEquivalence isWeakEquivalence_pairToRigid N)

/-- Every object comes from a cell. -/
theorem surjective_pairToBundles :
    Function.Surjective (SSet.mapπ₀ (pairToBundles.app (op ⦋0⦌))) := fun y => by
  obtain ⟨r, rfl⟩ := surjective_rigidBundlesι cellRegions y
  obtain ⟨x, rfl⟩ := (isWeakEquivalence_pairToRigid (op ⦋0⦌)).bijective_mapπ₀.2 r
  exact ⟨x, SSet.mapπ₀_comp_apply (pairToRigid.app (op ⦋0⦌)) _ x⟩

/-- The framed pictures satisfy the Segal condition. -/
theorem hasSegalSquares_framed : HasSegalSquares (levelNerve PictureCell.framed) :=
  (hasSegalSquares_iff_of_isWeakEquivalence isWeakEquivalence_pairToPictures).1
    (hasSegalSquares_levelNerve fun _ J => ⟨_, nonempty_pairIso_standard J⟩)

/-- **The framed pictures are the solidly framed bundles whose fibres are the stratified spaces of
cells.**  The framed pictures over a simplex of parameters compose as in the category of pictures.
Their chains and the bundles over simplices satisfy the Segal condition.  The framed pictures that
restrict to the stratified spaces have a weak equivalence in every degree to the former and, to the
latter, a functor that is fully faithful in every degree and meets every path component of objects.

The theorem on all solidly framed manifolds is
`HigherFusion.PictureCell.framed_equivalence_cellManifolds`. -/
theorem PictureCell.framed_equivalence_solidlyFramed :
    (∀ (q : ℕ) {J K N : FramedCell q} (f : J ⟶ K) (g : K ⟶ N),
      (f ≫ g).1 = HigherFusion.PictureCell.category.comp g.1 f.1) ∧
    HasSegalSquares (levelNerve PictureCell.framed) ∧ HasSegalSquares solidlyFramed ∧
      (∀ N, IsWeakEquivalence (pairToPictures.app N)) ∧ (∀ N, IsFullyFaithfulAt pairToBundles N) ∧
        Function.Surjective (SSet.mapπ₀ (pairToBundles.app (op ⦋0⦌))) :=
  ⟨fun _ _ _ _ _ _ => rfl, hasSegalSquares_framed,
    hasSegalSquares_of_isFullyFaithfulAt isFullyFaithfulAt_pairToBundles surjective_pairToBundles
      ((hasSegalSquares_iff_of_isWeakEquivalence isWeakEquivalence_pairToPictures).2
        hasSegalSquares_framed),
    isWeakEquivalence_pairToPictures, isFullyFaithfulAt_pairToBundles, surjective_pairToBundles⟩

end HigherFusion

end
