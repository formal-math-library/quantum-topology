import Canon.HeegaardFloer.Holomorphic.GenericPath
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Regular discs under conjugation

A chart family along a disc, composed with the reflection `(s, t) ↦ (1 - s, t)` of the strip, is
one along the reflected disc for the tori in the other order.  For the path `-J_{1-s}` its two
coefficients are the reflected ones with the opposite sign, so the reflected disc is regular for
this path when the disc is regular for `J`.  With a diffeomorphism of symmetric products this says
that the conjugate of a regular disc is regular for the conjugate path, and conversely.
-/

open scoped Manifold ContDiff Topology ENNReal ComplexConjugate

open Set Metric

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer.Conjugation

open _root_.HeegaardFloer

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The path `s ↦ -J_{1-s}`. -/
def mirrorPath (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
  fun s x => -J (1 - s) x

end FurtherProofs.DInvariant.HeegaardFloer.Conjugation
