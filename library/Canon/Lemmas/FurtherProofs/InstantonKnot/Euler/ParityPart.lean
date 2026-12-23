/-
The even and the odd part of instanton homology in terms of the canonical grading.
-/
import Canon.Lemmas.InstantonFloer.Admissible.DegreePart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Parity

/-!
# The even and the odd part of instanton homology

## Main result

* `FurtherProofs.InstantonKnot.parityPart_eq_degreePart`: the parts are those of the canonical
  grading.
-/

open scoped Manifold ContDiff
open GaugeAnalysis InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}
  {d : OrientationData a} {ε : a.CriticalClass → ZMod 2}

/-- **The even and the odd part** of the homology are those of the canonical grading. -/
theorem parityPart_eq_degreePart (h : IsCanonicalParity d ε) : d.parityPart = d.degreePart ε := by
  funext p
  have h1 (x : a.CriticalClass) : (∃ ε, IsCanonicalParity d ε ∧ ε x = p) ↔ ε x = p :=
    ⟨fun ⟨_, h', hx⟩ => isCanonicalParity_unique h h' ▸ hx, fun hx => ⟨ε, h, hx⟩⟩
  simp only [OrientationData.parityPart, OrientationData.degreePart, h1]

end FurtherProofs.InstantonKnot
