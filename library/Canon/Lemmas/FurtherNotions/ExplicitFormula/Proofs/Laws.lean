/-
Hitchin's connection of the projectivised Verlinde bundle has the laws of the heat equation.
-/
import Canon.Lemmas.FurtherNotions.ExplicitFormula.HeatLaws
import Canon.Lemmas.FurtherNotions.HitchinFormula.Proofs.Existence
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.FormulaLaws
import Canon.Lemmas.QuantumRep.HitchinOperator
import Canon.Lemmas.FurtherNotions.ExplicitFormula.Proofs.Equivalence

/-!
# Hitchin's connection and the heat equation

The operators of Hitchin's connection of the projectivised Verlinde bundle have the laws of the heat
equation, and where there are operators with these laws the connection exists.

## Main results

* `QuantumRep.SUn.QuantumModuli.IsProjectiveHitchinConnection.hasHeatLaws`
* `FurtherNotions.ExplicitFormula.HasHeatLaws.exists_isProjectiveHitchinConnection`
-/

open FlatConnection FurtherNotions FurtherNotions.ExplicitFormula QuantumRep.SUn
open scoped MatrixGroups

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}

/-- **The operators of Hitchin's connection have the laws of the heat equation.** -/
theorem QuantumRep.SUn.QuantumModuli.IsProjectiveHitchinConnection.hasHeatLaws
    (hu : Q.IsProjectiveHitchinConnection k u) : HasHeatLaws Q k u := by
  by_cases h : HasSmoothModuli g n d
  · exact HitchinOperator.hasHeatLaws (h.imp_left And.right)
      ((FurtherNotions.ExplicitFormula.hasExplicitFormula_iff h).1 (hu.formula h))
  · exact ⟨hu.toIsConnectionForm, hu.solvesLocally h, hu.hasSymbol h, hu.isTwistInvariant h⟩

/-- **Hitchin's connection exists** where there are operators with the laws of the heat equation. -/
theorem FurtherNotions.ExplicitFormula.HasHeatLaws.exists_isProjectiveHitchinConnection
    (hu : HasHeatLaws Q k u) : ∃ u, Q.IsProjectiveHitchinConnection k u := by
  by_cases h : HasSmoothModuli g n d
  · obtain ⟨v, hv⟩ := HitchinFormula.exists_isHitchinFormula Q (h.imp_left And.right) k
    have hv' := (FurtherNotions.ExplicitFormula.hasExplicitFormula_iff h).2 hv
    exact ⟨v, QuantumModuli.isHitchinOperator_iff.2
      ⟨(HitchinOperator.hasHeatLaws (h.imp_left And.right) hv).toIsConnectionForm, fun _ => hv'⟩,
      fun _ => hv', fun h' => (h' h).elim, fun h' => (h' h).elim, fun h' => (h' h).elim⟩
  · exact ⟨u, QuantumModuli.isHitchinOperator_iff.2
      ⟨hu.toIsConnectionForm, fun h' => (h h').elim⟩, fun h' => (h h').elim,
      fun _ => hu.solves_locally, fun _ => hu.symbol, fun _ => hu.commutesWithTwists⟩
