import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LocallyTrivial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasMembers
import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasPostnikovLocal
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.LoopsLifts
import Canon.Lemmas.DerivedGeometry.Sieves.SliceIdentity

/-!
# The arrows out of the trivial torsor as an atlas of the classifying stack

For a smooth affine group over a field of characteristic zero with loops the group at the trivial
torsor, the arrows out of the trivial torsor over the ground field form an atlas of the classifying
stack whose self-intersection lifts backwards along maps bijective on `H₀`, and every point of the
stack is étale locally in its image.

## Main results

* `DerivedGeometry.hasBackLifts_torsorAtlas`: the backward lifts.
* `DerivedGeometry.mem_locallyIn_range_torsorAtlas`: every point is locally in the image.
* `DerivedGeometry.isPostnikovLocal_of_isClassifyingStack`: so the stack is Postnikov local.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration

noncomputable section

namespace DerivedGeometry

/-- The arrows out of the trivial torsor, over a left fibration. -/
abbrev torsorAtlas {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {S : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ S) :
    Over.mk (sliceEnd (torsorVertex H η) ≫ S.hom) ⟶ S :=
  Over.homMk (sliceEnd (torsorVertex H η)) rfl

/-- **The self-intersection of the arrows out of the trivial torsor lifts backwards.** -/
theorem hasBackLifts_torsorAtlas {k : Type u} [Field k] [CharZero k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] {S : Over (animatedAlgebras k)}
    (η : classifyingPoints k H ⟶ S) (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hS : leftFibrations S.hom)
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫
        arrowSource S.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k))))) :
    HasBackLifts (torsorAtlas η) := fun hP hP' _ hf r hr => by
  obtain ⟨x, e, he⟩ := exists_edge_over_torsorIntersection η hT hS hloop hP hP' hf r hr
  exact ⟨e.edge, e.tgt_eq, he⟩

/-- **Every point of a classifying stack is étale locally in the image of the arrows out of the
trivial torsor.** -/
theorem mem_locallyIn_range_torsorAtlas {k : Type u} [CommRing k] [Algebra ℚ k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] {S : Over (animatedAlgebras k : SSet.{u + 1})}
    {η : classifyingPoints k H ⟶ S} (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hη : IsUniversalMapTo IsDerivedStack η) (x : S.left _⦋0⦌) :
    x ∈ locallyIn (etaleCoverings k) S (Set.range ((torsorAtlas η).left.app (op ⦋0⦌))) := by
  have := animatedAlgebras.quasicategory k
  have := hη.1.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  obtain ⟨y, e, he, ⟨d⟩⟩ := exists_covering_edge_trivialTorsor hT hη x
  exact ⟨y, e, he, (leftFibrations_sliceEnd _).range_edge d
    ⟨identityArrow (torsorVertex H η), sliceEnd_identityArrow _⟩⟩

/-- **A classifying stack with loops the group at the trivial torsor is Postnikov local.** -/
theorem isPostnikovLocal_of_isClassifyingStack {k : Type u} [Field k] [CharZero k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {S : Over (animatedAlgebras k : SSet.{u + 1})}
    {η : classifyingPoints k H ⟶ S} (hη : IsUniversalMapTo IsDerivedStack η)
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫
        arrowSource S.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k))))) :
    IsPostnikovLocal S :=
  have := animatedAlgebras.quasicategory k
  have := hη.1.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  .of_atlas hT (torsorAtlas η) hη.2.1 (leftFibrations_sliceEnd _)
    (rlp_slice_torsorVertex _ η hη.1 (isStronglyInitial_ofAlgebraFunctor_ground k))
    (isPostnikovLocal_torsorIntersection η hT hη.1 hloop)
    (hasBackLifts_torsorAtlas η hT hη.1 hloop) (mem_locallyIn_range_torsorAtlas hT hη)

end DerivedGeometry

end
