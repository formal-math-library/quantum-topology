import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Systems.Crossing
import Canon.Published2.CutSystem.Crossings
import Mathlib.Data.ENat.BigOperators

/-!
# Crossings of two cut systems

The proofs count the crossings of two cut systems of a surface as a natural number, in which a pair
of curves with infinitely many common points counts for nothing.  The official number is infinite
as soon as there is such a pair.  So the two numbers agree exactly when the curves have finitely
many common points, for instance when they cross transversely.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.CutVertexCrossings

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {x y : Canon.CutVertex n F}

/-- The official number of crossings of two cut systems is that of the proofs if and only if no
curve of the first has infinitely many points in common with a curve of the second. -/
theorem crossings_eq_iff :
    CutSystem.crossings (fun l => (x.curve l).range) (fun k => (y.curve k).range) =
      x.crossings y ↔ ∀ l k, ((x.curve l).range ∩ (y.curve k).range).Finite := by
  refine ⟨fun h l k => ?_, fun h => ?_⟩
  · have h' := ENat.lt_top_of_sum_ne_top (h.trans_ne (ENat.natCast_ne_top _)) (Finset.mem_univ l)
    exact encard_lt_top_iff.1 (ENat.lt_top_of_sum_ne_top h'.ne (Finset.mem_univ k))
  · simp [CutSystem.crossings, Canon.CutVertex.crossings, fun l k => (h l k).cast_ncard_eq]

/-- For cut systems of an oriented surface whose curves cross transversely, the official number of
crossings is that of the proofs. -/
theorem crossings_eq_of_isTransverse [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : Canon.ManifoldOrientation (𝓡 2) F)
    (h : ∀ l k, (x.curve l).IsTransverse (y.curve k)) :
    CutSystem.crossings (fun l => (x.curve l).range) (fun k => (y.curve k).range) =
      x.crossings y :=
  crossings_eq_iff.2 fun l k => Canon.finite_inter_range o (h l k)

end Published2.Links.CutVertexCrossings
