import Canon.Diagram.MoveBound.Proofs.WeightedPattern
import Canon.Lemmas.Links2.Proofs.NormalPattern.Pattern
import Canon.Published2.NormalSurface.Curve

/-!
# Weighted numbers of points

A pattern on a complex of tetrahedra and its pattern of arcs have the same points, so their numbers
of points agree for every weight on the edges.
-/

open Finset

namespace Published2.Links.NormalPattern

variable {V : Type*} [LinearOrder V] {K : Canon.TetraComplex V}

/-- **Weighted numbers of points agree.** The number of points of a pattern on a complex of
tetrahedra, each counted with the weight of its edge, is the weight of its pattern of arcs, for
all weights. -/
theorem edgeWeighted_eq (w : Finset V → ℕ) (P : K.Pattern) :
    LowDimensionalTopology.edgeWeighted w P = NormalSurface.weightedCount (toArcPattern P) w := by
  refine (sum_congr rfl fun e _ => ?_).trans (sum_fiberwise_of_maps_to P.mem_edges fun x => w x.1)
  rw [sum_congr rfl fun x hx => congrArg w (mem_filter.1 hx).2, sum_const, smul_eq_mul, mul_comm]
  rfl

end Published2.Links.NormalPattern
