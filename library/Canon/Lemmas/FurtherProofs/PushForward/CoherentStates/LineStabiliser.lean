/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.CompactStrata.RootCoroots
import Canon.Lemmas.Lie.CompactStrata.Weights
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.Overlap

/-!
# The stabiliser of the line of a highest weight vector

For a regular dominant weight an element of the group that keeps the line of the highest weight
vector lies in the maximal torus: it commutes with the torus direction that represents the weight
in the Killing form.

## Main results

* `FurtherProofs.CoherentStates.IsHighestState.exists_eq_torusPoint`
-/

open Module LieAlgebra LieAlgebra.IsKilling LieStrata Matrix NormedSpace KTheory
  KTheory.ConjugationTwisting QuantumGroup
open scoped Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

namespace FurtherProofs.CoherentStates

variable {ι : Type*} [Fintype ι] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} {n : Type*} [Fintype n] [DecidableEq n]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H}
  {τ : L →ₛₗ[starRingEnd ℂ] L} {C : CartanDatum ι} {c : ι → ℕ} {k : ℕ}
  {π : G →* Matrix (Fin k) (Fin k) ℂ} {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ} {v : Fin k → ℂ}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b τ)

include hF in
/-- Linear maps that agree on the fixed points of the conjugation are equal. -/
theorem linearMap_ext_fixed {M : Type*} [AddCommGroup M] [Module ℂ M] {f g : L →ₗ[ℂ] M}
    (h : ∀ w, τ w = w → f w = g w) : f = g := by
  refine LinearMap.ext fun x => ?_
  have h1 : τ ((1 / 2 : ℂ) • (x + τ x)) = (1 / 2 : ℂ) • (x + τ x) := by
    rw [LinearMap.map_smulₛₗ, map_add, hF.conj_conj, add_comm, map_div₀, map_one, map_ofNat]
  have h2 : τ ((Complex.I / 2) • (τ x - x)) = (Complex.I / 2) • (τ x - x) := by
    rw [LinearMap.map_smulₛₗ, map_sub, hF.conj_conj, map_div₀, Complex.conj_I, map_ofNat,
      neg_div, neg_smul, ← smul_neg, neg_sub]
  have hx : x = (1 / 2 : ℂ) • (x + τ x) + Complex.I • ((Complex.I / 2) • (τ x - x)) := by
    rw [smul_smul, show Complex.I * (Complex.I / 2) = -(1 / 2) by
      rw [← mul_div_assoc, Complex.I_mul_I]; ring]
    module
  rw [hx, map_add, map_add, map_smul f Complex.I, map_smul g Complex.I, h _ h1, h _ h2]

namespace IsHighestState

variable (h : IsHighestState G φ b τ C c π ρ v)

include hF h in
/-- **The differential is equivariant.** -/
theorem map_adjoint {g : G} {e : L ≃ₗ⁅ℂ⁆ L}
    (he : ∀ y, φ (e y) = toMatrix G g * φ y * (toMatrix G g).adjugate)
    (heτ : ∀ y, τ (e y) = e (τ y)) (x : L) : ρ (e x) = π g * ρ x * π g⁻¹ := by
  let T : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    (LinearMap.mulRight ℂ (π g⁻¹)).comp (LinearMap.mulLeft ℂ (π g))
  refine LinearMap.congr_fun (linearMap_ext_fixed hF (f := ρ.comp e.toLinearEquiv.toLinearMap)
    (g := T.comp ρ) fun w hw => ?_) x
  show ρ (e w) = π g * ρ w * π g⁻¹
  have hinv : π g * π g⁻¹ = 1 ∧ π g⁻¹ * π g = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel, inv_mul_cancel, map_one]
    exact ⟨rfl, rfl⟩
  have key : ∀ t : ℝ, exp (t • ρ (e w)) = exp (t • (π g * ρ w * π g⁻¹)) := fun t => by
    have htw : τ ((t : ℂ) • w) = (t : ℂ) • w := by
      rw [LinearMap.map_smulₛₗ, Complex.conj_ofReal, hw]
    obtain ⟨a, ha⟩ := exists_toMatrix_eq (hF.exp_mem htw)
    have hgG := toMatrix_mem_matrixSubmonoid g
    have hconj : toMatrix G (g * a * g⁻¹) = exp (φ (e ((t : ℂ) • w))) := by
      rw [he, show toMatrix G (g * a * g⁻¹) = toMatrix G g * toMatrix G a * toMatrix G g⁻¹ from rfl,
        ha, ← hF.adjugate_toMatrix]
      exact (Matrix.exp_units_conj
        ⟨toMatrix G g, (toMatrix G g).adjugate, hF.mul_adjugate hgG, hF.adjugate_mul hgG⟩ _).symm
    have h1 := h.exp_eq _ (by rw [heτ, htw]) _ hconj
    rw [map_smul, map_smul, Complex.coe_smul] at h1
    rw [← h1, map_mul, map_mul, h.exp_eq _ htw a ha, map_smul, Complex.coe_smul,
      ← smul_mul_assoc, ← mul_smul_comm]
    exact (Matrix.exp_units_conj ⟨π g, π g⁻¹, hinv.1, hinv.2⟩ (t • ρ w)).symm
  have hA := hasDerivAt_exp_smul_const (ρ (e w)) (0 : ℝ)
  rw [funext key] at hA
  simpa using hA.unique (hasDerivAt_exp_smul_const (π g * ρ w * π g⁻¹) (0 : ℝ))

end IsHighestState

variable [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L]

/-- The vector of a weight represents it in the Killing form. -/
theorem killingForm_weightVec (y : ι → ℤ) (j : ι) :
    killingForm ℂ L (cartanVec b (hF.weightVec y)) (b.h j) = y j := by
  obtain ⟨r, -, hr⟩ := hF.killingForm_conj_eq_neg (b.sl2 j).e_ne_zero
  have hj : cartanVec b (Pi.single j 1) = b.h j := by
    simp [cartanVec, Pi.single_apply]
  have h1 := IsCompactFrame.killingForm_cartanVec_coroot (b.e_mem_weightSpace j)
    (hF.isSl2Triple_simple j) (hF.weightVec y)
  rw [hj, map_neg, hr, neg_neg, ← Complex.ofReal_mul] at h1
  have h2 := hF.form_weightVec y (Pi.single j 1)
  rw [weightForm_single, show hF.alcoveSystem.form (hF.weightVec y) (Pi.single j 1) =
    (killingForm ℂ L (cartanVec b (hF.weightVec y)) (cartanVec b (Pi.single j 1))).re from rfl, hj,
    h1, Complex.ofReal_re] at h2
  rw [h1, h2, Complex.ofReal_intCast]

/-- The vector of a weight that is positive at the simple coroots is regular. -/
theorem rootForm_weightVec_ne_zero {y : ι → ℤ} (hy : ∀ i, 0 < y i) {α : Dual ℝ (ι → ℝ)}
    (hα : α ∈ rootForms b) : α (hF.weightVec y) ≠ 0 := by
  have key : ∀ β : ι → ℤ, rootForm b β ∈ rootForms b → 0 ≤ β →
      rootForm b β (hF.weightVec y) ≠ 0 := fun β hβ hpos h0 => by
    have h1 := hF.alcoveSystem.form_coroot _ hβ (hF.weightVec y)
    rw [h0, mul_zero, hF.form_weightVec, weightForm_apply] at h1
    have hγ := hF.coroot_nonneg hβ hpos
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hγ i) (Int.cast_nonneg (hy i).le)).1 h1
    have hγ0 : hF.alcoveSystem.coroot (rootForm b β) = 0 := funext fun i =>
      (mul_eq_zero.1 (h2 i (Finset.mem_univ i))).resolve_right (Int.cast_ne_zero.2 (hy i).ne')
    have h3 := hF.alcoveSystem.apply_coroot _ hβ
    rw [hγ0, map_zero] at h3
    exact two_ne_zero h3.symm
  obtain ⟨β, -, hne, rfl⟩ := mem_rootForms.1 hα
  rcases b.nonneg_or_nonpos_of_weightSpace_ne_bot hne with hβ | hβ
  · exact key β hα hβ
  · have h1 := key (-β) (by rw [rootForm_neg]; exact hF.neg_mem_rootForms hα) (neg_nonneg.2 hβ)
    rw [rootForm_neg, LinearMap.neg_apply] at h1
    exact neg_ne_zero.1 h1

namespace IsHighestState

variable (h : IsHighestState G φ b τ C c π ρ v)

include hF h in
/-- The vector of the weight represents the matrix coefficient of the differential. -/
theorem killingForm_weightVec_eq (x : L) :
    killingForm ℂ L (cartanVec b (hF.weightVec fun i => (c i : ℤ))) x = star v ⬝ᵥ ρ x *ᵥ v := by
  have hP := h.isHighestPair hF
  have hx : x ∈ ⨆ β, b.weightSpace β := by rw [b.iSup_weightSpace]; exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem β x hx =>
    by_cases hβ : β = 0
    · subst hβ
      rw [b.weightSpace_zero] at hx
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
        (show x ∈ Submodule.span ℂ (Set.range b.h) by
          rwa [← b.coe_cartan_eq_span, LieSubalgebra.mem_toSubmodule])
      rw [map_sum, map_sum, sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, killingForm_weightVec hF, smul_mulVec, h.weight, dotProduct_smul,
        dotProduct_smul, h.norm_eq_one, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
        Int.cast_natCast]
    · have h0 : cartanVec b (hF.weightVec fun i => (c i : ℤ)) ∈ b.weightSpace 0 := by
        rw [b.weightSpace_zero]
        exact sum_mem fun j _ => H.smul_mem _ (b.h' j).2
      rw [b.killingForm_eq_zero_of_add_ne_zero (by rwa [zero_add]) h0 hx]
      by_contra hne
      refine hβ (b.eq_of_forall_sum_mul_eq fun j => ?_)
      have h1 : star v ⬝ᵥ ρ (b.h j) *ᵥ (ρ x *ᵥ v) = (c j : ℂ) * (star v ⬝ᵥ ρ x *ᵥ v) := by
        rw [dotProduct_mulVec, hP.coweight, smul_dotProduct, smul_eq_mul]
      rw [h.weight.map h.map_lie hx j, dotProduct_smul, smul_eq_mul] at h1
      have h2 := mul_right_cancel₀ (Ne.symm hne) h1
      rw [shiftWeight, add_eq_left] at h2
      simpa using (by exact_mod_cast h2 : ∑ i, β i * b.A i j = 0)
  | zero => rw [map_zero, map_zero, zero_mulVec, dotProduct_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, add_mulVec, dotProduct_add, hx, hy]

include hF h in
/-- **An element that keeps the line of the vector lies in the torus**, if the weight is regular. -/
theorem exists_eq_torusPoint (hc : ∀ i, 0 < c i) {g : G}
    (hg : ‖star v ⬝ᵥ π g *ᵥ v‖ = 1) : ∃ z, toMatrix G g = torusPoint b φ z := by
  have hgG := toMatrix_mem_matrixSubmonoid g
  obtain ⟨e, he, heτ⟩ := hF.exists_adjoint hgG
  set t := cartanVec b (hF.weightVec fun i => (c i : ℤ)) with ht
  set a := star v ⬝ᵥ π g *ᵥ v with ha
  have hga : π g *ᵥ v = a • v := h.mulVec_eq_smul hg
  have ha1 : conj a * a = 1 := by rw [Complex.conj_mul', hg]; simp
  have hga' : π g⁻¹ *ᵥ v = conj a • v := by
    have h1 : π g⁻¹ *ᵥ (π g *ᵥ v) = v := by
      rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
    rw [hga, mulVec_smul] at h1
    rw [← one_smul ℂ (π g⁻¹ *ᵥ v), ← ha1, mul_smul, h1]
  have hga'' : star v ᵥ* π g = a • star v := by
    have h1 := congrArg star hga'
    rwa [h.map_inv_eq_conjTranspose, star_mulVec, conjTranspose_conjTranspose, star_smul,
      Complex.star_def, Complex.conj_conj] at h1
  have het : e t = t := by
    refine sub_eq_zero.1 ((killingForm_nondegenerate ℂ L).1 _ fun x => ?_)
    obtain ⟨y, rfl⟩ : ∃ y, e y = x := ⟨e.symm x, e.apply_symm_apply x⟩
    rw [map_sub, LinearMap.sub_apply, killingForm_of_equiv_apply, h.killingForm_weightVec_eq hF,
      h.killingForm_weightVec_eq hF, h.map_adjoint hF he heτ, ← mulVec_mulVec, ← mulVec_mulVec,
      hga', mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_mulVec _ (π g), hga'',
      smul_dotProduct, smul_smul, ha1, one_smul, sub_self]
  have hcomm : Commute (toMatrix G g) (torusDir b φ (hF.weightVec fun i => (c i : ℤ))) := by
    have h1 := he t
    rw [het] at h1
    have h2 : Commute (toMatrix G g) (φ t) := by
      show _ = _
      conv_rhs => rw [h1, mul_assoc, hF.adjugate_mul hgG, mul_one]
    rw [torusDir, map_smul]
    exact h2.smul_right _
  exact hF.exists_torusPoint_of_commute hgG (fun α hα => rootForm_weightVec_ne_zero hF
    (fun i => by exact_mod_cast hc i) hα) hcomm

end IsHighestState

end FurtherProofs.CoherentStates
