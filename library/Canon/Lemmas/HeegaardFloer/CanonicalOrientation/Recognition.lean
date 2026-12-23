/-
How the integral homology of a diagram tells the canonical systems of orientations.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Flavours

/-!
# Recognising the canonical orientations

The integral homology groups of a diagram, for all its systems of orientations, tell which of them
are canonical.

## Main definitions

* `HeegaardFloer.AnalyticDiagram.Recognises D or s J`: the homology tells the systems equivalent to
  `or` from the others.

This file contains definitions only.
-/

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- At the path `J` the homology of the generators of `s` tells the systems of orientations that are
equivalent to `or` from the others: `HF⁻` always, and `HF⁺` if it has towers for some system; if it
has none it is a part of `HF⁻`. -/
structure AnalyticDiagram.Recognises (D : AnalyticDiagram o) (or : D.Orientations)
    (s : Manifold.VectorFieldClass (𝓡 3) M) (J : D.StructurePath) : Prop where
  /-- For the other systems `HF⁻` is killed near one. -/
  minus_of_ne : ∀ or', ¬ D.AreEquivalent or or' (D.spinGenerators s) →
    IsKilledNearOne (D.integralHomology or' J .minus (D.spinGenerators s))
  /-- For `or` it is not. -/
  minus : ¬ IsKilledNearOne (D.integralHomology or J .minus (D.spinGenerators s))
  /-- Either `HF⁺` has towers for `or` alone, or it has none and is the torsion of `HF⁻`. -/
  plus : (¬ HasNoTowers (D.integralHomology or J .plus (D.spinGenerators s)) ∧
      ∀ or', ¬ D.AreEquivalent or or' (D.spinGenerators s) →
        HasNoTowers (D.integralHomology or' J .plus (D.spinGenerators s))) ∨
    ∀ or', HasNoTowers (D.integralHomology or' J .plus (D.spinGenerators s)) ∧
      Nonempty (D.integralHomology or' J .plus (D.spinGenerators s) ≃ₗ[ℤ[X]]
        Submodule.torsion' ℤ[X] (D.integralHomology or' J .minus (D.spinGenerators s))
          (Submonoid.powers (Polynomial.X : ℤ[X])))

end HeegaardFloer

end
