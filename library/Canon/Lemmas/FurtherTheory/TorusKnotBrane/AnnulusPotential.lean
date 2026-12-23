/-
The annulus potential of the mirror curve and the annulus invariants.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.DiscPotential

/-!
# The annulus potential and the annulus invariants

For small `q` the divisible part of the annulus potential is, up to `-Q²`, the generating series
of the annulus invariants.

## Main results

* `FurtherTheory.TorusKnotBrane.exists_hasDivisiblePart_annulusPotential`: the comparison.
-/

noncomputable section

open Filter GromovWitten.TorusKnotBrane Homfly.TorusKnot TopologicalRecursion
open scoped Topology

namespace FurtherTheory.TorusKnotBrane

variable {P Q : ℕ}

/-- **The annulus theorem** in terms of the invariants: for small `q` and any coordinate `ρ` the
divisible part of the annulus potential has, up to `-Q²`, the polynomials in `q` of the annulus
invariants as coefficients. -/
theorem exists_hasDivisiblePart_annulusPotential (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε → (∃ ρ, IsMirrorCoordinate P Q q ρ) ∧
      ∀ ρ, IsMirrorCoordinate P Q q ρ → ∃ a, HasDivisiblePart Q (bidifferentialPotential ρ) a ∧
        ∀ w : Fin 2 → ℕ+, -(Q : ℂ) ^ 2 * a (fun i => w i) =
          ∑ d ∈ Finset.range (Q * (w 0 + w 1) + 1),
            ((openInvariant P Q 0 d fun i => (w i : ℕ) : ℚ) : ℂ) * q ^ d := by
  obtain ⟨γ, δ, ε, hdet, hε, h⟩ := exists_mirrorInvariants hP hQ hPQ
  refine ⟨ε, hε, fun q hq0 hq => ?_⟩
  obtain ⟨hq1, hρ, ⟨l, hlq⟩, R, σ, ω, hω⟩ := h q hq0 hq
  refine ⟨hρ, fun ρ hρ => ?_⟩
  obtain ⟨a, ha, -, hw⟩ := exists_hasDivisiblePart_annulus hP hQ hlq hq1 hdet hω hρ
  exact ⟨a, ha, fun w => by rw [neg_mul, hw, ← sum_openInvariant hP hQ hPQ, Fin.sum_univ_two]⟩

end FurtherTheory.TorusKnotBrane
