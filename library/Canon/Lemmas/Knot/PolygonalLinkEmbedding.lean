/-
Polygonal links are the piecewise linear embeddings of disjoint circles.
-/
import Canon.Lemmas.Checks.PLCircle

/-!
# Polygonal links as piecewise linear embeddings of circles

A link is a collection of embeddings of the circle with disjoint images, and a piecewise linear link
is one whose embeddings are piecewise linear.  Such links are the disjoint unions of simple closed
polygons.

## Main results

* `Knot.isPolygonalLink_iff_exists_embedding`: the links with `k` components that are piecewise
  linear are the polygonal links.
-/

open Set PiecewiseLinear

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Polygonal links are piecewise linear links.**  A subset of a normed space is a polygonal link
with `k` components exactly when it is the image of `k` disjoint circles `ℝ / ℤ` under a piecewise
linear embedding: one that is given on each interval `[0, 1]` by finitely many affine maps. -/
theorem isPolygonalLink_iff_exists_embedding {L : Set E} {k : ℕ} :
    IsPolygonalLink L k ↔ ∃ f : Fin k × AddCircle (1 : ℝ) → E, Topology.IsEmbedding f ∧
      (∀ i, IsAffineSelectionOn (fun t : ℝ => f (i, t)) (Icc 0 1)) ∧ range f = L := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  constructor
  · rintro ⟨K, hK, hd, rfl⟩
    choose f hf hA hr using fun i => Checks.isPolygonal_iff_exists_embedding.1 (hK i)
    have hc : Continuous fun p : Fin k × AddCircle (1 : ℝ) => f p.1 p.2 :=
      continuous_prod_of_discrete_left.2 fun i => (hf i).continuous
    refine ⟨fun p => f p.1 p.2, (hc.isClosedEmbedding ?_).isEmbedding, hA, ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ (h : f i x = f j y)
      obtain rfl : i = j := by
        by_contra hij
        exact Set.disjoint_left.1 (hd hij) (hr i ▸ mem_range_self x)
          (h ▸ hr j ▸ mem_range_self y)
      rw [(hf i).injective h]
    · ext x
      simp [← hr]
  · rintro ⟨f, hf, hA, rfl⟩
    refine ⟨fun i => range fun x => f (i, x), fun i => Checks.isPolygonal_iff_exists_embedding.2
      ⟨fun x => f (i, x), hf.comp (isEmbedding_prodMkRight i), hA i, rfl⟩, fun i j hij => ?_, ?_⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact hij (congrArg Prod.fst (hf.injective hy)).symm
    · ext x
      simp

end Knot
