/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.FlatLines.Proofs.Unique

/-!
# The covariantly constant sections through a vector

For coprime rank and degree, and for `(g, n, d) = (2, 2, 0)`, the covariantly constant sections of
the projectivised Verlinde bundle are the lines of any one of its fibres.

## Main results

* `FurtherNotions.FlatLines.exists_isCovariantConstant_apply_eq`: there is one through every non-zero
  vector, and it is determined by its line there.
-/

open FlatConnection FurtherTheory.Faithful QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.FlatLines

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}

/-- **The covariantly constant sections of the projectivised Verlinde bundle are the lines of a
fibre.** Through every non-zero vector `v` of the fibre over `h` passes a covariantly constant
section `S`, and another one has the line of `v` at `h` exactly when it has the lines of `S` at all
points of Teichmüller space. -/
theorem exists_isCovariantConstant_apply_eq
    (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)) (hu : Q.IsProjectiveHitchinConnection k u)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {v : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ} (hv : v ∈ Q.verlindeFibre k h hh)
    (hne : v ≠ 0) :
    ∃ S, Q.IsCovariantConstant k u hu.toIsHitchinOperator S ∧ S h = v ∧
      ∀ S', Q.IsCovariantConstant k u hu.toIsHitchinOperator S' →
        ((∃ a : ℂ, S' h = a • v) ↔ ∀ h', IsTeichmullerPoint h' → ∃ a : ℂ, S' h' = a • S h') := by
  obtain ⟨S, hS, rfl, -⟩ :=
    (hasFlatVerlindeBundles hd Q).hasSmoothFlatSections hu.hasHeatLaws h hh v hv hne
  exact ⟨S, hS, rfl, fun S' hS' =>
    ⟨fun h₀ _ hh' => exists_eq_smul hd hu hS hS' hh h₀ hh', fun H => H h hh⟩⟩

end FurtherNotions.FlatLines

end
