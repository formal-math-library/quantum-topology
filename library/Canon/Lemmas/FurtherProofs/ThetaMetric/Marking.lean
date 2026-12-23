/-
Markings of an oriented surface and trace forms of representations.
-/
import Canon.Goldman.CupPairing
import Canon.Lemmas.Goldman.Symplectic.HandleDuality
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle
import Canon.Lemmas.Lie.RepresentationDifferential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Markings and trace forms

## Main definitions

* `ThetaMetric.IsOppositeMarking`: markings of a surface opposite to its orientation.
* `ThetaMetric.IsTraceForm`: multiples of the trace form of a representation.
-/

noncomputable section

open Goldman
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace ThetaMetric

/-- The marking `e` of the surface is opposite to its orientation: the fundamental class is minus
the chain of the relator. -/
def IsOppositeMarking {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {x : S} (oS : Manifold.Orientation (𝓡 2) S) {g : ℕ}
    (e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g) : Prop :=
  ∀ c, IsFundamentalGroupCycle oS x c →
    ∀ f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ,
      (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
        Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c =
          -handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b)

/-- The trace form of the representation `V` is `-m` times the form `B` on the Lie algebra. -/
def IsTraceForm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type} [TopologicalSpace G]
    [ChartedSpace E G] [Group G] {N : ℕ} (V : G →* Matrix.specialUnitaryGroup (Fin N) ℂ)
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (m : ℕ) : Prop :=
  let D := LieGroup.repDeriv (E := E) ((Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V)
  ∀ X Y : E, (D X * D Y).trace = -(m * B X Y : ℝ)

end ThetaMetric
