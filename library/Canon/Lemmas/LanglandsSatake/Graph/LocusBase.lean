/-
Closed points of the locus of loop graphs and of its image.
-/
import Canon.Lemmas.LanglandsSatake.Graph.LoopValues
import Canon.Lemmas.LanglandsStatement.Satake.BoundedPoints
import Canon.Lemmas.LanglandsStatement.Satake.CellStrata

/-!
# The locus of loop graphs over the affine Grassmannian

The locus of loop graphs is a closure of closed points. Over the affine Grassmannian the closed
points of the closure of the loops of level `N`, in the window of any level `L ≥ N`, are again such
points: this is where the locus can live, and it reduces its closed points to a local question
over the windows.

## Main results

* `LanglandsSatake.closedPoint_mem_closedPoints`: a rational point is closed.
* `LanglandsSatake.closure_boundedPoints_inter_closedPoints`: the points of bounded loops.
* `LanglandsSatake.exists_loopClosedPoint_of_mem_loopGraphLocus`: where a closed point of the locus goes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement
open AlgebraicGeometry (LoopGroup ArcGroup)

namespace LanglandsSatake

/-- A rational point of a variety is closed. -/
theorem closedPoint_mem_closedPoints {k : Type u} [Field k]
    {Y : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType Y.hom]
    (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ Y) :
    p.left.base (IsLocalRing.closedPoint k) ∈ closedPoints Y.left := by
  have : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  have : LocallyOfFiniteType (p.left ≫ Y.hom) := by
    rw [Over.w p]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.FiniteType.of_surjective _ (by simpa using Function.surjective_id))
  have : LocallyOfFiniteType p.left := locallyOfFiniteType_of_comp p.left Y.hom
  exact p.left.closePoints_subset_preimage_closedPoints
    (IsLocalRing.isClosed_singleton_closedPoint k)

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {M N L : ℕ}
include hG P

/-- **The points of the loops of level `N` in the window of a level `L ≥ N`** are the closed points
of their closure. -/
theorem closure_boundedPoints_inter_closedPoints (hL : N ≤ L) :
    closure (ρ.loopClosedPoint L '' {g | ρ.IsBounded N g}) ∩
        closedPoints (ρ.latticeAmbient L k).left =
      ρ.loopClosedPoint L '' {g | ρ.IsBounded N g} := by
  set s := loopQuotientPoint k H (CommAlgCat.of k k) '' {g | ρ.IsBounded N g}
  have hs : IsClosed s := by
    simpa [s] using ρ.isClosed_image_loopClosedPoint_mem hG P (N := N) isClosed_univ
  have hLg : ∀ g : LoopGroup k H k, ρ.IsBounded N g → ρ.IsBounded L g :=
    fun g hg j a b m hm => hg j a b m (by omega)
  have he : ρ.levelPoints L s = ρ.loopClosedPoint L '' {g | ρ.IsBounded N g} := by
    refine subset_antisymm ?_ fun x ⟨g, hg, hx⟩ => ⟨g, ⟨hLg g hg, g, hg, rfl⟩, hx⟩
    rintro _ ⟨g, ⟨hgL, g', hg', hgg'⟩, rfl⟩
    exact ⟨g', hg', (ρ.loopClosedPoint_eq_iff_class hG P (hLg g' hg') hgL).2 hgg'⟩
  rw [← he]
  exact ρ.closure_levelPoints_inter_closedPoints_eq hG P hs

/-- **A closed point of the locus lies over the point of a loop of level `N`.** -/
theorem exists_loopClosedPoint_of_mem_loopGraphLocus {x : (graphAmbient ρ M (M + N)).left}
    (hx : x ∈ loopGraphLocus ρ M N) (hxc : x ∈ closedPoints (graphAmbient ρ M (M + N)).left) :
    ∃ g, ρ.IsBounded N g ∧
      (graphLattice ρ M (M + N)).left.base x = ρ.loopClosedPoint (M + N) g := by
  have := LanglandsStatement.MatrixRealisation.smooth_latticeAmbient ρ (M + N) k
  have : JacobsonSpace (ρ.latticeAmbient (M + N) k).left :=
    LocallyOfFiniteType.jacobsonSpace (ρ.latticeAmbient (M + N) k).hom
  have : LocallyOfFiniteType ((graphLattice ρ M (M + N)).left ≫
      (ρ.latticeAmbient (M + N) k).hom) := by
    rw [Over.w]
    infer_instance
  have : LocallyOfFiniteType (graphLattice ρ M (M + N)).left := locallyOfFiniteType_of_comp _
    (ρ.latticeAmbient (M + N) k).hom
  have hq : (graphLattice ρ M (M + N)).left.base x ∈
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) := by
    refine closure_mono ?_ (image_closure_subset_closure_image
      (graphLattice ρ M (M + N)).left.continuous ⟨x, hx, rfl⟩)
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g.1, g.2, (graphLattice_graphPoint_closedPoint ρ g.2).symm⟩
  obtain ⟨g, hg, he⟩ := (closure_boundedPoints_inter_closedPoints hG P ρ (L := M + N) (by omega)).subset
    ⟨hq, (graphLattice ρ M (M + N)).left.closePoints_subset_preimage_closedPoints hxc⟩
  exact ⟨g, hg, he.symm⟩

end LanglandsSatake

end
