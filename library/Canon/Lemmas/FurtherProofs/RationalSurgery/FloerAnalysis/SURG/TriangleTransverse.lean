/-
The three upper families of the surgery triangle cross one another transversally and simply.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleFrame

/-!
# The upper families of the surgery triangle

The meridian family, the middle family and the third family meet pairwise in a band where two of
the graphs agree, transversally, and on the torus in one point each, `(0, h 0)`, `(0, 0)` and
`(h 0, 0)` for the height `h` of the middle curve, where `h 0 = 3 ε / 10`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Manifold Manifold3 HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open FurtherProofs.RationalSurgery

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- Adding integers to the coordinates does nothing. -/
theorem torus_eq_of_sub {x y : ℝ × ℝ} (h₁ : ∃ m : ℤ, x.1 - y.1 = m)
    (h₂ : ∃ n : ℤ, x.2 - y.2 = n) : F.torus x = F.torus y := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  rw [← F.torus_periodic y m n]
  congr 1
  exact Prod.ext (by linarith) (by linarith)

end TriangleFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
