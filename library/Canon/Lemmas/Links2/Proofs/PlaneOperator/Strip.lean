/-
The potentials on the strip as the official terms of order zero with limits at the ends.
-/
import Canon.Lemmas.Links2.Proofs.PlaneOperator.Triangle

/-!
# Cauchy-Riemann operators on the strip

The proofs about coherent orientations use the operators `ξ ↦ ∂ξ/∂s + i ∂ξ/∂t + S ξ` on the strip.
They are official Cauchy-Riemann operators with the weight one, and the potentials `S` are the terms
of order zero with the limits `i diag a` and `i diag b` at the two ends.

## Main results

* `Published2.Links.PlaneOperator.modelOperator_eq`
* `Published2.Links.PlaneOperator.isPotential_iff`
-/

open HeegaardFloer FloerAnalysis.Orientation Published2.PlaneOperator

namespace Published2.Links.PlaneOperator

variable {d : ℕ}

/-- The operator of a potential is the official Cauchy-Riemann operator on the strip with the
constant complex structure `i` and the weight one. -/
theorem modelOperator_eq (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    modelOperator S = cauchyRiemann strip 1 (fun _ => FloerAnalysis.Gauge.mulI d) S := by
  funext ξ p
  simp [fieldOperator, cauchyRiemann]

/-- The potentials on the strip with the ends `i diag a` and `i diag b` are the terms of order zero
that have these limits at the two ends in the official sense. -/
theorem isPotential_iff {a b : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} :
    IsPotential a b S ↔ HasAsymptotics strip (fun _ => FloerAnalysis.Gauge.mulI d) ![id, id]
      ![-1, 1] ![fun _ => diagI a, fun _ => diagI b] S := by
  have hs (σ : ℤˣ) (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
      ConvergesAtEnd (termAtEnd id (fun _ => FloerAnalysis.Gauge.mulI d) S) l σ ↔
        ConvergesAtEnd S l σ :=
    convergesAtEnd_congr (R := 0) fun q hq => termAtEnd_id hq.1
  constructor
  · intro h
    refine ⟨h.contDiffOn, fun i => ?_⟩
    fin_cases i
    exacts [(hs _ _).2 h.left, (hs _ _).2 h.right]
  · intro h
    exact ⟨h.contDiffOn, (hs _ _).1 (h.convergesAtEnd 0), (hs _ _).1 (h.convergesAtEnd 1)⟩

end Published2.Links.PlaneOperator
