import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct

/-!
# The arrows out of the trivial torsor are Postnikov local

When the ground ring is strongly initial the arrows out of the trivial torsor lie over animated
algebras by a trivial fibration, so they are local along every cone.

## Main results

* `DerivedGeometry.IsPostnikovLocal.of_rlp`: trivial fibrations over animated algebras.
* `DerivedGeometry.isPostnikovLocal_slice_torsorVertex`: the arrows out of the trivial torsor.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A left fibration that is a trivial fibration over animated algebras is Postnikov local. -/
theorem IsPostnikovLocal.of_rlp {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : leftFibrations W.hom)
    (h : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp W.hom) : IsPostnikovLocal W where
  tower A hA _ :=
    have := mono_coneInclusion (postnikovCone hA)
    ⟨isLocalAlong_of_restricts hW (restricts_of_rlp _ h), fun n =>
      have := mono_coneInclusion (postnikovSquareZero hA n).squareCone
      isLocalAlong_of_restricts hW (restricts_of_rlp _ h)⟩
  split T _ _ N _ _ _ _ _ _ m :=
    have := mono_coneInclusion (splitSquareZero k T N m).squareCone
    isLocalAlong_of_restricts hW (restricts_of_rlp _ h)

/-- **The arrows out of the trivial torsor are Postnikov local.** -/
theorem isPostnikovLocal_slice_torsorVertex {H : Type u} [CommRing H] [HopfAlgebra k H]
    {S : Over (animatedAlgebras k : SSet.{u + 1})} {η : classifyingPoints k H ⟶ S}
    (hS : leftFibrations S.hom)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)))) :
    IsPostnikovLocal (Over.mk (sliceEnd (torsorVertex H η) ≫ S.hom)) := by
  have := animatedAlgebras.quasicategory k
  have := hS.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  exact IsPostnikovLocal.of_rlp
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd _) hS)
    (rlp_slice_torsorVertex H η hS hk)

end DerivedGeometry
