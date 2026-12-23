/-
Triangulations of spheres by the boundary of a simplex.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Published2.SphereCells

/-!
# Triangulations of spheres by the boundary of a simplex

## Main results

* `Published2.SphereCells.eq_of_homeomorph`: homeomorphic spheres have the same dimension.
* `Published2.SphereCells.numVertices_eq`: if the sphere `Sⁿ` is triangulated by the boundary of a
  simplex, then this simplex has `n + 2` vertices.
* `Published2.SphereCells.exists_homeomorph`: two triangulations of this kind differ by a
  homeomorphism of the sphere.
-/

namespace Published2.SphereCells

open Metric Set Topology
open scoped Manifold

/-- Homeomorphic spheres have the same dimension. -/
theorem eq_of_homeomorph {m n : ℕ} (h : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : m = n := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have h1 := Brouwer.finrank_eq_of_mem_source (𝓡 m) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin m)) x)
    (h.transOpenPartialHomeomorph (chartAt (EuclideanSpace ℝ (Fin n)) (h x)))
    (mem_chart_source _ x) (mem_chart_source (EuclideanSpace ℝ (Fin n)) (h x))
  simpa using h1

variable {n : ℕ} (T : TriangulationB (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

/-- If the sphere `Sⁿ` is triangulated by the boundary of a simplex, then this simplex has `n + 2`
vertices. -/
theorem numVertices_eq (hT : ∀ s, s ∈ T.complex.faces ↔ s.Nonempty ∧ s ≠ Finset.univ) :
    T.numVertices = n + 2 := by
  obtain ⟨N, F, h1, h2, h3, f⟩ := T
  change ∀ s, s ∈ F ↔ s.Nonempty ∧ s ≠ Finset.univ at hT
  change N = n + 2
  obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨s, hs, -⟩ := mem_iUnion₂.1 (f.symm x).2
  rcases N with _ | _ | m
  · exact ((h1 s hs).choose).elim0
  · exact absurd (Finset.eq_univ_of_card s (le_antisymm (Finset.card_le_univ s) (by
      simpa using h1 s hs))) ((hT s).1 hs).2
  · obtain rfl : F = (AbstractSimplicialComplex.simplexBoundaryB m).faces := Set.ext hT
    rw [eq_of_homeomorph ((Manifold.simplexBoundaryHomeomorphSphere m).symm.trans f)]

/-- Two triangulations of the sphere by the boundary of a simplex differ by a homeomorphism of the
sphere. -/
theorem exists_homeomorph {T T' : TriangulationB (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hT : ∀ s, s ∈ T.complex.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (hT' : ∀ s, s ∈ T'.complex.faces ↔ s.Nonempty ∧ s ≠ Finset.univ) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ k (s : T.Simplex k), ∃ s' : T'.Simplex k,
        h '' TriangulationCells.openSimplex T s.1 = TriangulationCells.openSimplex T' s'.1 := by
  have e : T.numVertices = T'.numVertices :=
    (numVertices_eq T hT).trans (numVertices_eq T' hT').symm
  obtain ⟨N, F, h1, h2, h3, f⟩ := T
  obtain ⟨N', F', h1', h2', h3', f'⟩ := T'
  obtain rfl : N = N' := e
  obtain rfl : F = F' := Set.ext fun s => (hT s).trans (hT' s).symm
  refine ⟨f.symm.trans f', fun k s => ⟨s, ?_⟩⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    change 0 < (f'.symm (f' (f.symm y))).1 i ↔ _
    rw [f'.symm_apply_apply]
    exact hy i
  · intro hx
    refine ⟨f (f'.symm x), fun i => ?_, by simp⟩
    change 0 < (f.symm (f (f'.symm x))).1 i ↔ _
    rw [f.symm_apply_apply]
    exact hx i

end Published2.SphereCells
