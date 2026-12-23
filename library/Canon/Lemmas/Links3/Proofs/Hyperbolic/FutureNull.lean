import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Horoball
import Canon.Published3.Hyperbolic.LightCone

/-!
# Future null vectors

Some proofs write a vector of Minkowski space as a pair of a time and a vector of Euclidean space.
The pairs that satisfy `LowDimensionalTopology.IsFutureNull` are the vectors of the official open positive
light cone.
-/

open Hyperbolic Hyperbolic.HyperboloidCoord

namespace Published3.Links

/-- **Future null vectors** are the vectors of the open positive light cone. -/
theorem isFutureNull_iff_mem_lightCone {d : ℕ} (n : ℝ × EuclideanSpace ℝ (Fin (d + 1))) :
    LowDimensionalTopology.IsFutureNull n ↔
      (Fin.cons n.1 n.2.ofLp : Fin (d + 2) → ℝ) ∈ HyperboloidModel.lightCone (d + 1) := by
  refine and_congr ?_ Iff.rfl
  rw [lorentzProd_apply, PiLp.inner_apply]
  simp only [Hyperboloid.minkowskiForm, Fin.cons_zero, Fin.cons_succ]
  simp [sub_eq_zero, neg_add_eq_zero, sq]

end Published3.Links
