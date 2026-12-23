/-
Paths in every order of the scale of the smooth pairs are smooth sections of the cylinder.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Regularity
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Lifts of smooth vectors

* `FarTopology.InstantonClosed.Cylinder.inclusion_pow_embed_self`: the lift of a smooth vector to an
  order.
-/

open Set Module  Filter Topology UniformSpace
open SpectralFlow (SolvableOperator)
open scoped ContDiff  RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- The lift of a smooth vector to an order. -/
theorem inclusion_pow_embed_self {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} (hT : SolvableOperator T) (n : ℕ) (p : S) :
    (hT.inclusion ^ n) (hT.embed n p) = (p : Completion S) := by
  simpa [SolvableOperator.embed_zero] using hT.inclusion_pow_embed 0 n p

end FarTopology.InstantonClosed.Cylinder
