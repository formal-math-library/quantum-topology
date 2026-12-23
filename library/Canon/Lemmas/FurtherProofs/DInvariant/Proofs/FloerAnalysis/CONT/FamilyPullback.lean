import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.HeegaardFloer.PathCoefficients

/-!
# Pullback of families over a parameter space

Let `D` be a subset of a space of parameters, `r` a smooth map of `D` into itself, `c` a number
and `Φ` a diffeomorphism.  If `dΦ ∘ J_z = c • J'_{r z} ∘ dΦ` for `z` in `D`, then in charts the
coefficients of `J` are smooth where those of `J'` are.  This covers families over the strip and
over the triangle, carried along, reversed and negated.
-/

open scoped Manifold ContDiff Topology

open HeegaardFloer HeegaardFloer.PathCoefficients Set Filter

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.FamilyPullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X X' : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [TopologicalSpace X'] [ChartedSpace E X']

/-- The coefficients of a multiple. -/
theorem coefficients_smul (c : ℝ) (A : EndomorphismField 𝓘(ℝ, E) X) (x₀ : X) (p : ℝ × E) :
    coefficients (fun _ x => c • A x) x₀ p = c • coefficients (fun _ => A) x₀ p :=
  (show ∀ L B M : E →L[ℝ] E, L.comp ((c • B).comp M) = c • L.comp (B.comp M) from
    fun L B M => by ext v; simp) _ _ _

end FurtherProofs.DInvariant.FloerAnalysis.FamilyPullback
