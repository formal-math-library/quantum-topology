/-
The operators of Hitchin's explicit formula have the laws of the heat equation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Coordinates
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.FormulaGenusTwo
import Canon.Lemmas.QuantumRep.SUnCoprime

/-!
# Hitchin's explicit formula and the heat equation

Let `n` and `d` be coprime, or let `(g, n, d) = (2, 2, 0)`.  The operators that Hitchin's explicit
formula gives, out of his tensor and the Ricci potential, have the laws of the heat equation.

## Main result

* `FurtherNotions.HitchinOperator.hasHeatLaws`
-/

open FurtherTheory.Faithful FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn
open scoped MatrixGroups

namespace FurtherNotions.HitchinOperator

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- **Hitchin's formula has the laws of the heat equation.** -/
theorem hasHeatLaws (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0))
    (hu : Q.IsHitchinFormula k u) : HasHeatLaws Q k u := by
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  obtain hd | ⟨rfl, rfl, rfl⟩ := hd
  · exact hasHeatLaws_of_isHitchinFormula C (irreducibleModuli_eq_univ hd) rfl hu
  · obtain ⟨F, hF, hu⟩ := exists_isFormulaFamily hu
    obtain ⟨r, H, X, Y, W, φ, ψ, h⟩ := exists_isCoordinateFormula_genusTwo C k hF
    exact h.hasHeatLaws hu

end FurtherNotions.HitchinOperator
