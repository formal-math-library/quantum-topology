/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Triangulation.PLEquiv
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.CellularSum
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.Triangulated
import Canon.Lemmas.Triangulation.SimplexBoundaryChain

/-!
# Fundamental cycles made of cells

A cellular map sends a suitable fundamental cycle of its manifold, in the complex of its cells, to
the sum of the cells of its chain. This holds for a map of a triangulated manifold, and passes to
disjoint unions and to the opposite orientation.

## Main definitions and results

* `FurtherTheorems.StableTheory.CellularMap.IsCellCycle`: the fundamental cycles made of cells.
* `FurtherTheorems.StableTheory.CellularMap.isCellCycle_ofTriangulation`: triangulated manifolds.
* `FurtherTheorems.StableTheory.exists_isCellCycle`: every map of a closed manifold is cellular.
* `FurtherTheorems.StableTheory.CellularMap.IsCellCycle.sum`, `IsCellCycle.reverse`.
-/

open scoped Manifold ContDiff
open Set Function BordismB AlgebraicTopology

noncomputable section

namespace FurtherTheorems.StableTheory

variable {X : Type} [TopologicalSpace X] {m : ℕ}

/-- The chain of the cells of a singular chain, in the space of coordinates. -/
def coordChain (X : Type) [TopologicalSpace X] (m : ℕ) :
    singularChain X m →ₗ[ℤ] singularChain (CoordSpace X) m :=
  Finsupp.lmapDomain ℤ ℤ fun s => SingularSimplex.ofMap
    ⟨coord (SingularSimplex.toMap s), continuous_coord (SingularSimplex.toMap s)⟩

/-- The chain of one cell. -/
theorem coordChain_single (σ : C(stdSimplex ℝ (Fin (m + 1)), X)) (a : ℤ) :
    coordChain X m (Finsupp.single (SingularSimplex.ofMap σ) a) =
      Finsupp.single (SingularSimplex.ofMap ⟨coord σ, continuous_coord σ⟩) a := by
  refine Finsupp.mapDomain_single.trans ?_
  simp only [SingularSimplex.toMap_ofMap]

namespace CellularMap

variable {M N : ClosedOrientedManifold m} {f : C(M.carrier, X)} {g : C(N.carrier, X)}

/-- A fundamental cycle which the map to the complex sends to the sum of the cells. -/
def IsCellCycle (D : CellularMap M f) (z : singularChain M.carrier m) : Prop :=
  Manifold.IsFundamentalCycle M.orientation z ∧
    singularChainPush m D.map z = coordChain X m D.chain

/-- **The cycle of a triangulation is made of cells.** -/
theorem isCellCycle_ofTriangulation {n : ℕ} {M : ClosedOrientedManifold (n + 1)}
    {T : TriangulationB M.carrier} (hT : T.IsOfClass (𝓡 (n + 1)) ∞) (o : T.Orientation (n + 1))
    (ho : o.IsFundamental M.orientation) (f : C(M.carrier, X)) :
    (CellularMap.ofTriangulation hT o ho f).IsCellCycle o.singularChain := by
  refine ⟨o.isFundamentalCycle_singularChain_iff.2 ho, ?_⟩
  refine (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (map_sum _ _ _).symm)
  refine Eq.trans ?_ (coordChain_single _ _).symm
  refine (singularChainPush_single _ _ _ _).trans
    (congrArg (Finsupp.single · ((o.sign s : ℤˣ) : ℤ)) (SingularSimplex.ext_toMap fun t => ?_))
  rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]
  exact cellMap_toSingular f s t

/-- The cycle of a disjoint union. -/
theorem IsCellCycle.sum {D : CellularMap M f} {E : CellularMap N g} {y : singularChain M.carrier m}
    {z : singularChain N.carrier m} (hy : D.IsCellCycle y) (hz : E.IsCellCycle z) :
    (D.sum E).IsCellCycle
      (singularChainPush m (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier)) y +
        singularChainPush m (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier)) z) := by
  refine ⟨hy.1.sum hz.1, (map_add _ _ _).trans ?_⟩
  rw [chain_sum, map_add, ← hy.2, ← hz.2, ← singularChainPush_comp, ← singularChainPush_comp]
  rfl

/-- The cycle for the opposite orientation. -/
theorem IsCellCycle.reverse {D : CellularMap M f} {y : singularChain M.carrier m}
    (hy : D.IsCellCycle y) : D.reverse.IsCellCycle (-y) :=
  ⟨Manifold.IsFundamentalCycle.neg hy.1, (map_neg (singularChainPush m D.map) y).trans (by
    rw [chain_reverse, map_neg, ← hy.2])⟩

end CellularMap

/-- **Every map of a closed oriented manifold is cellular**, with a fundamental cycle which is made
of cells and whose image is the chain. -/
theorem exists_isCellCycle {n : ℕ} (M : ClosedOrientedManifold (n + 1)) (f : C(M.carrier, X)) :
    ∃ (D : CellularMap M f) (z : singularChain M.carrier (n + 1)), D.IsCellCycle z ∧
      D.chain = singularChainPush (n + 1) f z := by
  obtain ⟨T, hT⟩ : ∃ T : TriangulationB M.carrier, T.IsOfClass (𝓡 (n + 1)) ∞ := by
    cases isEmpty_or_nonempty M.carrier
    · exact ⟨TriangulationB.ofIsEmpty M.carrier, by simp, fun s hs => hs.elim⟩
    · exact TriangulationB.exists_isOfClass_infty
  obtain ⟨o, ho⟩ := (isOfClass_one hT).exists_orientation_isFundamental M.orientation
    finrank_euclideanSpace_fin
  exact ⟨_, _, CellularMap.isCellCycle_ofTriangulation hT o ho f,
    CellularMap.chain_ofTriangulation hT o ho f⟩

end FurtherTheorems.StableTheory
