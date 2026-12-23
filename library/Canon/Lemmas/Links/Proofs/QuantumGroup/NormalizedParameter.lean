/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links.Proofs.QuantumGroup.FreeOrthogonalCup
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.QParameter
import Canon.Published.FreeOrthogonal.Normalize

/-!
# The normalised parameter of a free orthogonal quantum group

For an invertible matrix `F` with `F F̄ = c` the vector `t_F = ∑ i, e_i ⊗ F e_i`, divided by its
norm, solves the conjugate equations. `FreeOrth.CupData.ofAdmissible` gives the coefficients of this
unit vector and `Published.FreeOrthogonal.normalize` the multiple of `F` to which it belongs.

## Main results

* `Published.Links.NormalizedParameter.cupDataEquiv_ofAdmissible`: the two normalisations agree.
* `Published.Links.NormalizedParameter.isUnit_of_mul_map_star`: the matrices with `F F̄ = c ≠ 0`,
  to which the first normalisation applies, are invertible.
-/

namespace Published.Links.NormalizedParameter

open Matrix FreeOrth Published.FreeOrthogonal FreeOrthogonalCup

variable {n : ℕ}

/-- A matrix `F` with `F F̄ = c ≠ 0` is invertible. -/
theorem isUnit_of_mul_map_star {F : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (hc : c ≠ 0)
    (hF : F * F.map (starRingEnd ℂ) = (c : ℂ) • 1) : IsUnit F :=
  IsUnit.of_mul_eq_one ((c : ℂ)⁻¹ • F.map (starRingEnd ℂ)) <| by
    rw [Matrix.mul_smul, hF, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hc)]

/-- Under the correspondence of solutions of the conjugate equations and normalised parameters, the
data `FreeOrth.CupData.ofAdmissible` of an invertible matrix `F` with `F F̄ = c` are the normalised
parameter `Published.FreeOrthogonal.normalize F` with the constant `c / Tr (F* F)`. -/
theorem cupDataEquiv_ofAdmissible [NeZero n] {F : GL (Fin n) ℂ} {c : ℝ} (hc : c ≠ 0)
    (hF : IsAdmissibleParameter F c) :
    (cupDataEquiv n (CupData.ofAdmissible F.1 c hc hF)).1 =
      (normalize F, c / (F.1ᴴ * F.1).trace.re) :=
  Prod.ext (Units.ext rfl) rfl

end Published.Links.NormalizedParameter
