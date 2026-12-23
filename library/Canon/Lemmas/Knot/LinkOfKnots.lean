/-
Finitely many knots with pairwise disjoint images form a link.
-/
import Canon.Knot.Basic

/-!
# A link from knots with disjoint images

* `Knot.Link.ofKnots`: the link whose `i`-th component is the knot `K i`, for knots `K i` with
  pairwise disjoint images.
* `Knot.Link.carrier_ofKnots`: its image is the union of the images of the knots.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

namespace Link

/-- The link with `n` components whose `i`-th component is the knot `K i`, for `n` knots with
pairwise disjoint images. -/
def ofKnots [IsManifold I ∞ M] [T2Space M] (K : Fin n → Link I M 1)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => (K i).carrier)) : Link I M n where
  toFun i := K i 0
  contMDiff' i := (K i).contMDiff 0
  periodic' i := (K i).periodic 0
  mfderiv_ne_zero' i := (K i).mfderiv_ne_zero 0
  injective' i j s t h := by
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) (Set.mem_iUnion.2 ⟨0, s, rfl⟩)
        (Set.mem_iUnion.2 ⟨0, t, h.symm⟩)
    subst hij
    exact ⟨rfl, ((K i).injective h).2⟩

/-- The image of `Knot.Link.ofKnots K hdisj` is the union of the images of the knots `K i`. -/
theorem carrier_ofKnots [IsManifold I ∞ M] [T2Space M] (K : Fin n → Link I M 1)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => (K i).carrier)) :
    (ofKnots K hdisj).carrier = ⋃ i, (K i).carrier := by
  unfold carrier
  refine Set.iUnion_congr fun i => ?_
  ext x
  constructor
  · intro hx
    exact Set.mem_iUnion.2 ⟨0, hx⟩
  · intro hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    rwa [Subsingleton.elim j 0] at hj

end Link

end Knot
