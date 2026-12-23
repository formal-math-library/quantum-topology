import Canon.Lemmas.LanglandsSatake.Torus.PairPoint
import Canon.Lemmas.LanglandsStatement.SatakeTorus.FusionSection

/-!
# The values of a section of the Beilinson–Drinfeld Grassmannian of a torus

The values of a section over `X²` through `a` and `b` at the pairs of equal points of the curve are
limits of its values at the pairs of different points.

## Main results

* `LanglandsSatake.sectionPoint_mem_pairStratum`: the values away from the diagonal.
* `LanglandsSatake.sectionPoint_mem_closure`: all values lie in the closure of these.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement LanglandsSatake.Torus

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] {a b : TorusGrassmannianPoints k M}
  {s : TrivialisedTorsor.Class (torusScheme k M)
    (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))}

/-- The points of the curve under the value of a section. -/
theorem coordinate_sectionPoint (z : algSpecObj (CommAlgCat.of k k) ⟶ power X (ULift.{u} Bool))
    (i : Bool) : PairPoint.coordinate (M := M) (sectionPoint s z) i =
      coord (algebraPoint k ≫ z) ⟨i⟩ := by
  unfold PairPoint.coordinate
  rw [x_sectionPoint]

variable [IsAlgClosed k]

/-- Over two different points a section through `a` and `b` is a point of the stratum. -/
theorem sectionPoint_mem_pairStratum (hs : IsFusionSection a b s)
    (z : algSpecObj (CommAlgCat.of k k) ⟶ power X (ULift.{u} Bool))
    (hz : coord z ⟨false⟩ ≠ coord z ⟨true⟩) :
    (sectionPoint s z : PairPoint M X) ∈ pairStratum a b := by
  refine ⟨fun h => hz ?_, s, hs, congrArg (sectionPoint s) (x_sectionPoint s z)⟩
  rwa [coordinate_sectionPoint, coordinate_sectionPoint, coord_comp, coord_comp, cancel_epi] at h

variable [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]

/-- **A section through `a` and `b` lies in the closure of the stratum.** -/
theorem sectionPoint_mem_closure (hs : IsFusionSection a b s)
    (z : algSpecObj (CommAlgCat.of k k) ⟶ power X (ULift.{u} Bool)) :
    (sectionPoint s z : PairPoint M X) ∈ closure (pairStratum a b) :=
  sectionPoint_mem_closure_of_ne s (sectionPoint_mem_pairStratum hs) z

/-- The closure of a stratum has a point over two equal points of the curve. -/
theorem exists_mem_closure_coordinate_eq [Module.Free ℤ M] [Module.Finite ℤ M]
    (a b : TorusGrassmannianPoints k M) :
    ∃ y : PairPoint M X, y ∈ closure (pairStratum a b) ∧
      y.coordinate false = y.coordinate true := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  obtain ⟨s, hs⟩ := exists_isFusionSection X a b
  obtain ⟨p, -⟩ := exists_ratPoint_mem (X := X) isClosed_univ Set.univ_nonempty
  refine ⟨_, sectionPoint_mem_closure hs (inv (algebraPoint k) ≫ tuple fun _ => p), ?_⟩
  rw [coordinate_sectionPoint, coordinate_sectionPoint, IsIso.hom_inv_id_assoc, coord_tuple,
    coord_tuple]

end LanglandsSatake

end
