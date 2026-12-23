import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Submanifold
import Mathlib.Analysis.Matrix.Normed

/-!
# Tangent vectors of bundles of spheres in coordinates

## Main results

* `SeidelSmith.exists_fderiv_mem_tangent`: vectors over tangent vectors of the base.
* `SeidelSmith.fderiv_mem_tangent_of_hasDerivAt`: vertical vectors.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Set
open scoped Matrix.Norms.Frobenius

namespace SeidelSmith

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {Ψ : V × Matrix (Fin 2) (Fin 2) ℂ → E} {K : Set E} {Q : V}

/-- Over a tangent vector of the base there are tangent vectors of the bundle. -/
theorem exists_fderiv_mem_tangent {M : V → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : DifferentiableAt ℂ Ψ (Q, M Q)) (hM : DifferentiableAt ℝ M Q) {B : Set V}
    (h : MapsTo (fun Q => Ψ (Q, M Q)) B K) {v : V} (hv : v ∈ tangent B Q) :
    ∃ w, fderiv ℂ Ψ (Q, M Q) (v, w) ∈ tangent K (Ψ (Q, M Q)) := by
  have h1 := (hΨ.hasFDerivAt.restrictScalars ℝ).comp Q
    ((hasFDerivAt_id (𝕜 := ℝ) Q).prodMk hM.hasFDerivAt)
  have h2 := fderiv_mem_tangent h1.differentiableAt h hv
  rw [h1.fderiv] at h2
  exact ⟨_, h2⟩

/-- The velocities of curves in the fibres of the bundle are tangent vectors. -/
theorem fderiv_mem_tangent_of_hasDerivAt {m : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {w : Matrix (Fin 2) (Fin 2) ℂ} (hΨ : DifferentiableAt ℂ Ψ (Q, m 0)) (hm : HasDerivAt m w 0)
    (h : ∀ t, Ψ (Q, m t) ∈ K) : fderiv ℂ Ψ (Q, m 0) (0, w) ∈ tangent K (Ψ (Q, m 0)) := by
  have h1 := (hΨ.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) Q).prodMk hm)
  exact Submodule.subset_span (mem_tangentConeAt_of_hasDerivAt h1 (.of_forall h))

end SeidelSmith
