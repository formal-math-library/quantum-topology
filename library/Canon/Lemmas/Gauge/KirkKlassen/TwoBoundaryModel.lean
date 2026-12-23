/-
A collar of one of two boundary tori.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# A collar of one boundary torus of two

A map into `M`, read in the first summand of `M ⊕ M`, does not reach the boundary of the second
summand.
-/

open scoped Manifold

open Set

noncomputable section

namespace Gauge.CollarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If `M` has a boundary point, a collar in the first of two copies misses part of the boundary
of `M ⊕ M`. -/
theorem not_boundary_subset_sumInl (c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M) {z : M}
    (hz : z ∈ I.boundary M) :
    ¬ I.boundary (M ⊕ M) ⊆
      (fun p => (Sum.inl (c p) : M ⊕ M)) '' {p | (p.2 : ℝ) = 0} := fun h => by
  obtain ⟨p, -, hp⟩ := h (show (Sum.inr z : M ⊕ M) ∈ I.boundary (M ⊕ M) from
    ModelWithCorners.boundary_disjointUnion (I := I) (M := M) (M' := M) ▸ Or.inr ⟨z, hz, rfl⟩)
  exact Sum.inl_ne_inr hp

end Gauge.CollarModel
