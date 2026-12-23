import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Components
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.OpenInverse

/-!
# Open parts of the Grassmannian over `X²` and sections

The inverse image of an open part of the Beilinson–Drinfeld Grassmannian of a torus over `X²` under
the section through two points is an open part of `X²`.  It is not empty just when the open part
meets the closure of the stratum of these points.

## Main results

* `LanglandsSatake.exists_opens_sectionPoint`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement LanglandsSatake.Torus

attribute [local instance] zariskiTopologyPoints

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] {a b : TorusGrassmannianPoints k M}
  {s : TrivialisedTorsor.Class (torusScheme k M)
    (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))}

/-- **An open part of the Grassmannian over `X²`** has as inverse image under the section through
`a` and `b` an open part of `X²`, which is empty just when it does not meet the closure of the
stratum. -/
theorem exists_opens_sectionPoint (hs : IsFusionSection a b s) (V : Opens (PairPoint M X)) :
    ∃ U : (power X (ULift.{u} Bool)).left.Opens,
      (∀ (R : CommAlgCat.{u} k) (z : algSpecObj R ⟶ power X (ULift.{u} Bool)),
        (∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S), Nontrivial S →
          (grassmannian X (torusScheme k M) (ULift.{u} Bool)).map φ (sectionPoint s z) ∉
            (pointsClosure _ (V : Set (PairPoint M X))ᶜ).obj S) ↔ Set.range z.left ⊆ U) ∧
      ((U : Set (power X (ULift.{u} Bool)).left).Nonempty ↔
        ((V : Set (PairPoint M X)) ∩ closure (pairStratum a b)).Nonempty) := by
  have hZ := isClosedSubfunctor_pointsClosure (V : Set (PairPoint M X))ᶜ
  obtain ⟨U, hU⟩ := hZ.exists_opens (Y := power X (ULift.{u} Bool)) (fun R z => sectionPoint s z)
    fun φ z => (Point.map_map _ _ _).symm
  have hV (y : PairPoint M X) :
      y ∉ (pointsClosure _ (V : Set (PairPoint M X))ᶜ).obj (CommAlgCat.of k k) ↔ y ∈ V := by
    rw [pointsClosure_obj_eq_closure, V.isOpen.isClosed_compl.closure_eq, Set.notMem_compl_iff]
    rfl
  have hU' (z : algSpecObj (CommAlgCat.of k k) ⟶ power X (ULift.{u} Bool)) :
      Set.range z.left ⊆ U ↔ (sectionPoint s z : PairPoint M X) ∈ V :=
    (hU _ z).symm.trans (hZ.forall_notMem_iff.trans (hV _))
  refine ⟨U, hU, fun ⟨q, hq⟩ => ?_, fun ⟨y, hyV, hy⟩ => ?_⟩
  · have := (smooth_and_connectedSpace_power (X := X) (I := ULift.{u} Bool)).1
    have : JacobsonSpace (power X (ULift.{u} Bool)).left :=
      LocallyOfFiniteType.jacobsonSpace (power X (ULift.{u} Bool)).hom
    obtain ⟨q', hq', hc⟩ := nonempty_inter_closedPoints ⟨q, hq⟩ U.isOpen.isLocallyClosed
    obtain ⟨z, rfl⟩ := range_rationalImage.{u, u}.ge hc
    refine ⟨_, (hU' z.down).1 ?_, sectionPoint_mem_closure hs z.down⟩
    rintro _ ⟨x, rfl⟩
    have : Subsingleton (PrimeSpectrum k) := inferInstance
    exact Set.mem_of_eq_of_mem (congrArg z.down.left (Subsingleton.elim (α := PrimeSpectrum k) x
      (IsLocalRing.closedPoint k))) hq'
  · obtain ⟨y', hy', hy⟩ := mem_closure_iff.1 hy V V.isOpen hyV
    rw [← sectionPoint_eq_of_mem_pairStratum hs hy] at hy'
    exact ⟨_, (hU' _).2 hy' ⟨IsLocalRing.closedPoint k, rfl⟩⟩

end LanglandsSatake

end
