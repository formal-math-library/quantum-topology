/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.CompactStrata.Surjective
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.HighestState

/-!
# The overlap of highest weight vectors of length one

The product `(v, g v)` of a highest weight vector of length one with its image under an element of
the group is multiplicative in the weight.  Its absolute value is at most one, and it is one only
for the elements that keep the line of the vector.

## Main results

* `FurtherProofs.CoherentStates.IsHighestState.overlap_add`: it is multiplicative;
* `FurtherProofs.CoherentStates.IsHighestState.mulVec_eq_smul`: where its absolute value is one.
-/

open Module LieAlgebra LieAlgebra.IsKilling LieStrata Matrix NormedSpace KTheory
  KTheory.ConjugationTwisting QuantumGroup
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

noncomputable section

namespace FurtherProofs.CoherentStates

variable {ι : Type*} [Fintype ι] {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {n : Type*} [Fintype n] [DecidableEq n]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H}
  {τ : L →ₛₗ[starRingEnd ℂ] L} {C : CartanDatum ι} {c c' c'' : ι → ℕ} {k k' k'' : ℕ}
  {π : G →* Matrix (Fin k) (Fin k) ℂ} {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ} {v : Fin k → ℂ}
  {π' : G →* Matrix (Fin k') (Fin k') ℂ} {ρ' : L →ₗ[ℂ] Matrix (Fin k') (Fin k') ℂ}
  {v' : Fin k' → ℂ} {π'' : G →* Matrix (Fin k'') (Fin k'') ℂ}
  {ρ'' : L →ₗ[ℂ] Matrix (Fin k'') (Fin k'') ℂ} {v'' : Fin k'' → ℂ}

/-- **Every element is an exponential** of a fixed point of the conjugation. -/
theorem exists_toMatrix_eq_exp [DecidableEq ι] (hF : IsCompactFrame (matrixSubmonoid G) φ b τ)
    (g : G) : ∃ w, τ w = w ∧ toMatrix G g = exp (φ w) := by
  obtain ⟨a, ha, z, hz⟩ := hF.exists_conj_torusPoint (toMatrix_mem_matrixSubmonoid g)
  obtain ⟨e, he, heτ⟩ := hF.exists_adjoint ha
  refine ⟨e (((2 * Real.pi : ℝ) * Complex.I : ℂ) • cartanVec b z), ?_, ?_⟩
  · rw [heτ, hF.conj_smul_cartanVec]
  · rw [he, ← IsCompactFrame.torusDir_eq, ← hz, torusPoint]
    exact (Matrix.exp_units_conj
      ⟨a, a.adjugate, hF.mul_adjugate ha, hF.adjugate_mul ha⟩ (torusDir b φ z)).symm

namespace IsHighestState

variable (hF : IsCompactFrame (matrixSubmonoid G) φ b τ) (h : IsHighestState G φ b τ C c π ρ v)

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
include hF h in
/-- The differential is skew on the fixed points of the conjugation. -/
theorem conjTranspose_eq_neg {w : L} (hw : τ w = w) : (ρ w)ᴴ = -ρ w :=
  (Gauge.mem_lieAlgebra_unitaryGroup_iff _).1 fun t => by
    have hw' : τ ((t : ℂ) • w) = (t : ℂ) • w := by
      rw [LinearMap.map_smulₛₗ, Complex.conj_ofReal, hw]
    obtain ⟨g, hg⟩ := exists_toMatrix_eq (hF.exp_mem hw')
    have h1 := h.exp_eq _ hw' g hg
    rw [map_smul, Complex.coe_smul] at h1
    rw [← h1]
    exact h.unitary g

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
include hF h in
/-- The vector is a covector of its weight. -/
theorem isHighestPair : IsHighestPair b ρ (fun j => (c j : ℂ)) v (star v) where
  map_lie := h.map_lie
  weight := h.weight
  highest := h.highest
  coweight j := by
    have h1 : (ρ (b.h j))ᴴ = ρ (b.h j) := by
      have h2 := h.conjTranspose_eq_neg hF (w := Complex.I • b.h j)
        (by rw [LinearMap.map_smulₛₗ, hF.conj_h, Complex.conj_I, neg_smul_neg])
      rw [map_smul, conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul, neg_inj] at h2
      exact smul_right_injective _ Complex.I_ne_zero h2
    have h3 := congrArg star (h.weight j)
    rw [star_mulVec, h1, star_smul, Complex.star_def, Complex.conj_natCast] at h3
    exact h3
  dotProduct_eq_one := h.norm_eq_one

include hF in
/-- **The overlap is multiplicative in the weight.** -/
theorem overlap_add [DecidableEq ι] (h : IsHighestState G φ b τ C c π ρ v)
    (h' : IsHighestState G φ b τ C c' π' ρ' v')
    (h'' : IsHighestState G φ b τ C (c + c') π'' ρ'' v'') (g : G) :
    star v'' ⬝ᵥ π'' g *ᵥ v'' = (star v ⬝ᵥ π g *ᵥ v) * (star v' ⬝ᵥ π' g *ᵥ v') := by
  obtain ⟨w, hw, hg⟩ := exists_toMatrix_eq_exp hF g
  rw [h.exp_eq w hw g hg, h'.exp_eq w hw g hg, h''.exp_eq w hw g hg]
  refine dotProduct_exp_mulVec_add (h.isHighestPair hF) (h'.isHighestPair hF) ?_ w
  convert h''.isHighestPair hF using 1
  ext j
  simp

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The distance of an image of the vector to its multiple by the overlap. -/
theorem star_sub_dotProduct_sub (h : IsHighestState G φ b τ C c π ρ v) (g : G) :
    star (π g *ᵥ v - (star v ⬝ᵥ π g *ᵥ v) • v) ⬝ᵥ (π g *ᵥ v - (star v ⬝ᵥ π g *ᵥ v) • v) =
      1 - (‖star v ⬝ᵥ π g *ᵥ v‖ : ℂ) ^ 2 := by
  set a := star v ⬝ᵥ π g *ᵥ v with ha
  have h1 : star (π g *ᵥ v) ⬝ᵥ π g *ᵥ v = 1 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.1 (h.unitary g), one_mulVec, h.norm_eq_one]
  have h2 : star (π g *ᵥ v) ⬝ᵥ v = conj a := by
    rw [ha, ← Complex.star_def, star_dotProduct]
  rw [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, dotProduct_smul,
    h2, smul_dotProduct, smul_dotProduct, dotProduct_smul, h.norm_eq_one, ← ha, Complex.star_def,
    ← Complex.mul_conj']
  simp only [smul_eq_mul]
  ring

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **The overlap is at most one.** -/
theorem norm_overlap_le (h : IsHighestState G φ b τ C c π ρ v) (g : G) :
    ‖star v ⬝ᵥ π g *ᵥ v‖ ≤ 1 := by
  have h1 := h.star_sub_dotProduct_sub g
  have h2 := dotProduct_star_self_nonneg (π g *ᵥ v - (star v ⬝ᵥ π g *ᵥ v) • v)
  rw [h1] at h2
  have h3 : (0 : ℝ) ≤ 1 - ‖star v ⬝ᵥ π g *ᵥ v‖ ^ 2 := by exact_mod_cast h2
  nlinarith [norm_nonneg (star v ⬝ᵥ π g *ᵥ v)]

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **Where the overlap has absolute value one** the element keeps the line of the vector. -/
theorem mulVec_eq_smul (h : IsHighestState G φ b τ C c π ρ v) {g : G}
    (hg : ‖star v ⬝ᵥ π g *ᵥ v‖ = 1) : π g *ᵥ v = (star v ⬝ᵥ π g *ᵥ v) • v := by
  have h1 := h.star_sub_dotProduct_sub g
  rw [hg, Complex.ofReal_one, one_pow, sub_self] at h1
  exact sub_eq_zero.1 (dotProduct_star_self_eq_zero.1 h1)

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The inverse goes to the conjugate transpose. -/
theorem map_inv_eq_conjTranspose (h : IsHighestState G φ b τ C c π ρ v) (g : G) :
    π g⁻¹ = (π g)ᴴ :=
  (left_inv_eq_right_inv (Matrix.mem_unitaryGroup_iff'.1 (h.unitary g) : (π g)ᴴ * π g = 1)
    (by rw [← map_mul, mul_inv_cancel, map_one])).symm

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The overlap of the inverse. -/
theorem overlap_inv (h : IsHighestState G φ b τ C c π ρ v) (g : G) :
    star v ⬝ᵥ π g⁻¹ *ᵥ v = conj (star v ⬝ᵥ π g *ᵥ v) := by
  rw [h.map_inv_eq_conjTranspose, ← Complex.star_def, ← star_dotProduct, star_mulVec,
    ← dotProduct_mulVec]

end IsHighestState

end FurtherProofs.CoherentStates
