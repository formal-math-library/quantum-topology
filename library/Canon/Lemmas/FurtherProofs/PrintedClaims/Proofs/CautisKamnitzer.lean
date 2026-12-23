/-
The Cautis–Kamnitzer invariant and Khovanov homology, with an unspecified regrading.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.KhovanovComparison.Proofs

/-!
# The Cautis–Kamnitzer invariant recovers Khovanov homology, as printed

The library proves the comparison for the regrading `(i, j) ↦ (i + j, j)`.  The printed claim asks
for some regrading, the same for all links.

## Main results

* `FurtherProofs.exists_regrading_bigradedCohomology`: the printed claim.
-/

open FurtherTheory CautisKamnitzer

open scoped Manifold

namespace FurtherProofs

/-- **The invariant of Cautis and Kamnitzer recovers Khovanov homology**, as printed: one
invertible linear regrading `φ` of `ℤ × ℤ`, the same for all links, carries the cohomology of the
kernel of an oriented link, in cohomological degree `i` and weight `j`, to its complex Khovanov
homology in bidegree `φ (i, j)`, and the cohomology depends on the isotopy class of the link
only. -/
theorem exists_regrading_bigradedCohomology :
    (∃ φ : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ, ∀ (n : ℕ)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        (∃ D : TangleDiagram [] [], D.IsDiagramOf L) ∧
        (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L) ∧
        ∀ (D : TangleDiagram [] []) (P : Diagram.PD) (o : P.Orientation),
          D.IsDiagramOf L → P.IsDiagramOf o L → ∀ (N : ℕ) (hN : D.width ≤ N) (i j : ℤ),
            Nonempty (TangleKernel.cohomology 1 ![-2, -2]
              (TangleKernel.tangleKernel 1 ![-2, -2] D hN) i j ≃ₗ[ℂ]
                KhovanovB.homology ℂ P o (φ (i, j)).1 (φ (i, j)).2)) ∧
    ∀ (n : ℕ) (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D D' : TangleDiagram [] []), L.Equivalent L' → D.IsDiagramOf L → D'.IsDiagramOf L' →
        ∀ (N N' : ℕ) (hN : D.width ≤ N) (hN' : D'.width ≤ N') (i j : ℤ),
          Nonempty (TangleKernel.cohomology 1 ![-2, -2]
            (TangleKernel.tangleKernel 1 ![-2, -2] D hN) i j ≃ₗ[ℂ]
              TangleKernel.cohomology 1 ![-2, -2]
                (TangleKernel.tangleKernel 1 ![-2, -2] D' hN') i j) := by
  obtain ⟨⟨φ, _, hφ⟩, h⟩ := exists_regrading_bigradedCohomology_equiv_khovanov_proved
  exact ⟨⟨φ, hφ⟩, h⟩

end FurtherProofs
