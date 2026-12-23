/-
Families of disjoint circles with the same points.
-/
import Canon.Lemmas.Surface.Annulus
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Families of circles with the same points

A connected subset of finitely many disjoint closed sets lies in one of them.  So two disjoint
families of circles with the same points have the same circles.

## Main results

* `FarFloer.Sutured.SmallIsotopy.exists_range_eq_of_circleSet_eq`: the circles are the same.
-/

open Set Function

namespace FarFloer.Sutured.SmallIsotopy

/-- Two disjoint families of embedded circles with the same points have the same circles. -/
theorem exists_range_eq_of_circleSet_eq {X : Type*} [TopologicalSpace X] [T2Space X] {m n : ℕ}
    {a : Fin n → Circle → X} {a' : Fin m → Circle → X}
    (ha : ∀ i, Topology.IsEmbedding (a i)) (ha' : ∀ i, Topology.IsEmbedding (a' i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hd' : Pairwise fun i j => Disjoint (range (a' i)) (range (a' j)))
    (h : Manifold3.circleSet a' = Manifold3.circleSet a) (i : Fin m) :
    ∃ j, range (a' i) = range (a j) := by
  obtain ⟨j, hj⟩ := Surface.Annulus.subset_of_subset_iUnion
    (fun k => (isCompact_range (ha k).continuous).isClosed) hd ⟨a' i, ha' i, rfl⟩
    ((subset_iUnion (fun k => range (a' k)) i).trans h.subset)
  obtain ⟨k, hk⟩ := Surface.Annulus.subset_of_subset_iUnion
    (fun l => (isCompact_range (ha' l).continuous).isClosed) hd' ⟨a j, ha j, rfl⟩
    ((subset_iUnion (fun l => range (a l)) j).trans h.superset)
  obtain rfl : i = k := by
    by_contra hne
    exact disjoint_left.1 (hd' hne) (mem_range_self 1) (hk (hj (mem_range_self 1)))
  exact ⟨j, hj.antisymm hk⟩

/-- An injective map keeps a family of circles disjoint. -/
theorem pairwise_disjoint_comp {X Z : Type*} {n : ℕ} {ν : X → Z} (hν : Injective ν)
    {c : Fin n → Circle → X} (hc : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    Pairwise fun i j => Disjoint (range (ν ∘ c i)) (range (ν ∘ c j)) := fun i j hij => by
  show Disjoint (range (ν ∘ c i)) (range (ν ∘ c j))
  rw [range_comp, range_comp]
  exact disjoint_image_of_injective hν (hc hij)

end FarFloer.Sutured.SmallIsotopy
