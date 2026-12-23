/-
Vertices and edges of unions of cubes in their operadic nerve.
-/
import Canon.ChainFactorization.CubeNerve
import Canon.Lemmas.FactorizationHomology.CubeFamiliesEnvelope
import Canon.Lemmas.FurtherTheory.CubeNerve.Edges

/-!
# The identification with the operadic nerve on vertices and edges

* `FurtherTheory.CubeNerveEdges.cubesAsNerve_vertex`: a vertex keeps its numbers of cubes.
* `FurtherTheory.CubeNerveEdges.cubesAsNerve_edge`: the edge of a morphism goes to that morphism.
-/

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FurtherTheory.CubeNerveEdges

variable {n : ℕ}

/-- The family of a vertex, read in the framed manifolds, has the same numbers of cubes. -/
theorem cubesAsNerve_vertex (v : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌) :
    FrOp.family v.1 =
      (CubeObj.toRect (OperadicNerve.family ((cubesAsNerve n).hom.app _ v))).1 := by
  have h : (cubesAsNerve n).inv.app _ ((cubesAsNerve n).hom.app _ v) = v :=
    ConcreteCategory.congr_hom ((cubesAsNerve n).hom_inv_id_app (op ⦋0⦌)) v
  exact (congrArg (fun w : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌ => FrOp.family w.1) h).symm

/-- The edge of a morphism of families of unions of cubes. -/
theorem cubesAsNerve_edge {X Y : CubeObj.Families n} (F : X ⟶ Y)
    (hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (CubeObj.toRectHom F).1) ∈
      (cubeFamilies.{1} n).obj (op ⦋1⦌)) :
    (cubesAsNerve n).hom.app _ ⟨_, hm⟩ =
      (CoherentNerve.ofNerve (CubeObj.Families n)).app (op ⦋1⦌) (ComposableArrows.mk₁ F) := by
  rw [cubesAsNerve]
  exact CubeEdges.nerveIso_inv_app_edge F hm

/-- Every morphism of families of unions of cubes gives such an edge. -/
theorem edge_mem {X Y : CubeObj.Families n} (F : X ⟶ Y) :
    (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (CubeObj.toRectHom F).1) ∈
      (cubeFamilies.{1} n).obj (op ⦋1⦌) :=
  CubeEdges.edge_mem F

end FurtherTheory.CubeNerveEdges
