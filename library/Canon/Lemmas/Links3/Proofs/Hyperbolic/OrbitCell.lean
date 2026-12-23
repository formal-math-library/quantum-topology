/-
The cells of the orbit of a cyclic group as Voronoi cells.
-/
import Canon.Lemmas.Hyperbolic.CyclicCovolume
import Canon.Published2.Voronoi.Basic

/-!
# The cells of an orbit and the Voronoi cells

The cells `Hyperbolic.UpperHalfSpace.orbitCell g x n` of the orbit of a point under the powers of an
isometry are the Voronoi cells of this orbit, where a point that is equally near to several points
of the orbit is kept in the first of its cells only.
-/

namespace Published3.Links.OrbitCell

open Hyperbolic Hyperbolic.UpperHalfSpace Published2

variable (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (x : UpperHalfSpace)

/-- A cell of an orbit is the Voronoi cell of its point without the Voronoi cells of the points with
a smaller index. -/
theorem orbitCell_eq_voronoiCell_diff (n : ℤ) :
    orbitCell g x n = Voronoi.cell (Set.range fun k : ℤ => (g ^ k) x) ((g ^ n) x) \
      ⋃ k < n, Voronoi.cell (Set.range fun k : ℤ => (g ^ k) x) ((g ^ k) x) := by
  ext p
  simp only [orbitCell, Voronoi.cell, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion,
    Set.forall_mem_range, not_exists, not_forall, not_le]
  refine and_congr_right fun h => forall₂_congr fun k _ => ⟨fun hk => ⟨n, hk⟩, ?_⟩
  rintro ⟨j, hj⟩
  exact (h j).trans_lt hj

/-- The Voronoi cell of a point of the orbit consists of the points of its cell and of points that
are equally near to a point with a smaller index. -/
theorem voronoiCell_eq_orbitCell_union (n : ℤ) :
    Voronoi.cell (Set.range fun k : ℤ => (g ^ k) x) ((g ^ n) x) = orbitCell g x n ∪
      {p ∈ Voronoi.cell (Set.range fun k : ℤ => (g ^ k) x) ((g ^ n) x) |
        ∃ k < n, dist p ((g ^ k) x) = dist p ((g ^ n) x)} := by
  ext p
  simp only [orbitCell, Voronoi.cell, Set.mem_ofPred_eq, Set.mem_union, Set.forall_mem_range]
  constructor
  · intro h
    by_cases hk : ∃ k < n, dist p ((g ^ k) x) = dist p ((g ^ n) x)
    · exact Or.inr ⟨h, hk⟩
    · exact Or.inl ⟨h, fun k hkn => (h k).lt_of_ne fun he => hk ⟨k, hkn, he.symm⟩⟩
  · rintro (h | h)
    exacts [h.1, h.1]

end Published3.Links.OrbitCell
