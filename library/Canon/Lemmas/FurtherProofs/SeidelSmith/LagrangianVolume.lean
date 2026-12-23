/-
Volume forms of regular fibres on Lagrangian planes.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Grading
import Canon.Lemmas.FurtherProofs.SeidelSmith.TransverseIsotopy

/-!
# Volume forms on Lagrangian planes

## Main results

* `SeidelSmith.IsRegularFibre.apply_ne_zero`: a volume form on a regular fibre does not vanish on
  the real bases of Lagrangian planes.
-/

open EmbeddedKahler Module FurtherTheory.SymplecticKhovanov

namespace SeidelSmith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {G : E → W} {Y : Set E} {d : ℕ}

/-- A volume form on a regular fibre does not vanish on the real bases of Lagrangian planes. -/
theorem IsRegularFibre.apply_ne_zero (h : IsRegularFibre G Y) (hd : finrank ℂ E = d + finrank ℂ W)
    {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} (hη : IsVolumeFormOn Y η) {y : E} (hy : y ∈ Y) {v : Fin d → E}
    (hv : LinearIndependent ℝ v) (hvT : ∀ i, v i ∈ tangent Y y)
    (hω : ∀ i j, symplecticForm (v i) (v j) = 0) : η y v ≠ 0 := by
  obtain ⟨w, hw, hw0⟩ := hη.2 y hy
  exact apply_ne_zero_of_isotropic (T := (fderiv ℂ G y).ker) (h.finrank_ker hd hy)
    (fun i => (h.mem_tangent_iff hy).1 (hw i)) hw0 hv (fun i => (h.mem_tangent_iff hy).1 (hvT i)) hω

end SeidelSmith
