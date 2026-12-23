/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.ThetaBases.Step

/-!
# Theta functions over fields of characteristic zero

The theta functions of a cluster diagram over a field of characteristic zero are those over the
rational numbers.

## Main statements

* `FurtherTheorems.ThetaBases.algebraMap_lineSum`;
* `FurtherTheorems.ThetaBases.algebraMap_multiplierTheta`;
* `FurtherTheorems.ThetaBases.multiplierTheta_congr`.
-/

noncomputable section

namespace FurtherTheorems.ThetaBases

open Cluster Matrix Finset Cluster.ScatteringDiagram

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [Field k]
  [CharZero k] {d : ι → ℕ+}

/-- The series far along the exponent of a normal is rational. -/
theorem map_farSeries (d : ι → ℕ+) (n : ex →₀ ℕ) :
    PowerSeries.map (algebraMap ℚ k) (farSeries ℚ d n) = farSeries k d n := by
  classical
  by_cases h : ∃ i : ex, n = Finsupp.single i 1
  · obtain ⟨i, rfl⟩ := h
    rw [farSeries_single, farSeries_single]
    exact map_ratPower_one_add_X _ _ (multiplierLcm_ne_zero d)
  · push Not at h
    rw [farSeries_of_ne d h, farSeries_of_ne d h, map_one]

variable [DecidableEq ι] {𝔇₀ : ScatteringDiagram B ℚ} {𝔇 : ScatteringDiagram B k}

/-- The rescaled wall functions at the generic points are rational. -/
theorem algebraMap_coeff_rescale (h₀ : 𝔇₀.IsClusterDiagram d) (h : 𝔇.IsClusterDiagram d)
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y)
    (j : ℕ) :
    algebraMap ℚ k (PowerSeries.coeff j ((𝔇₀.rescale d).wallFunctionAt n y)) =
      PowerSeries.coeff j ((𝔇.rescale d).wallFunctionAt n y) := by
  have hB := h.skew
  have hid : Units.map (algebraMap ℚ k).toMonoidHom (1 : ℚˣ) = 1 := map_one _
  refine IsConsistentFamily.map_coeff_eq (algebraMap ℚ k) (h₀.isConsistentFamily_rescale hB)
    (hid.symm ▸ h.isConsistentFamily_rescale hB) (fun n => fun i => (wallExponent B n i : ℝ))
    (fun n => by rw [intPairing_intCast, dotProduct_comm, wallExponent_dotProduct_wallNormal hB,
      Int.cast_zero]) (fun n y hn _ j _ => ?_) hn hy j
  obtain ⟨T₁, hT₁⟩ := h₀.exists_coeff_rescale_eq_farSeries hB hn y j
  obtain ⟨T₂, hT₂⟩ := h.exists_coeff_rescale_eq_farSeries hB hn y j
  refine ⟨max T₁ T₂, fun T hT hgen => ?_⟩
  rw [hT₁ T ((le_max_left _ _).trans hT) hgen, hT₂ T ((le_max_right _ _).trans hT) hgen,
    ← map_farSeries (k := k), PowerSeries.coeff_map]

/-- The coefficients of bends at the generic points are rational. -/
theorem algebraMap_bendCoeff (h₀ : 𝔇₀.IsClusterDiagram d) (h : 𝔇.IsClusterDiagram d)
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y)
    (m : ι → ℤ) (j : ℕ) :
    algebraMap ℚ k ((𝔇₀.rescale d).bendCoeff 1 y n m j) = (𝔇.rescale d).bendCoeff 1 y n m j := by
  simp only [bendCoeff_eq_wallProductAt, one_zpow, Units.val_one, one_mul, wallFactor_one_eq_pow]
  rw [← PowerSeries.coeff_map, map_pow, ← sub_eq_zero, ← map_sub]
  refine PowerSeries.X_pow_dvd_iff.1 (dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ _)) j j.lt_succ_self
  refine PowerSeries.X_pow_dvd_iff.2 fun i hi => ?_
  have hle := Nat.mul_le_mul_right n.degree (Nat.lt_succ_iff.1 hi)
  rw [map_sub, PowerSeries.coeff_map, ← (𝔇₀.rescale d).coeff_wallFunctionAt hn hy hle,
    ← (𝔇.rescale d).coeff_wallFunctionAt hn hy hle, algebraMap_coeff_rescale h₀ h hn hy, sub_self]

/-- **The sums over broken lines are rational.** -/
theorem algebraMap_lineSum (h₀ : 𝔇₀.IsClusterDiagram d) (h : 𝔇.IsClusterDiagram d) {m : ι → ℤ} :
    ∀ (ν : ex →₀ ℕ) (y : ι → ℝ), IsArrivalPoint y (m + wallExponent B ν) →
      algebraMap ℚ k ((𝔇₀.rescale d).lineSum 1 m y ν) = (𝔇.rescale d).lineSum 1 m y ν := by
  classical
  intro ν
  induction hN : ν.degree using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
    subst hN
    intro y hy
    rw [lineSum, lineSum, map_add, map_sum]
    congr 1
    · split_ifs
      exacts [map_one _, map_zero _]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨⟨n, j⟩, hp⟩ := p
    dsimp only
    split_ifs with hc
    swap; · exact map_zero _
    obtain ⟨-, hn, hle⟩ := mem_bendDegrees.1 hp
    set r := m + wallExponent B ν with hr
    set x := bendPoint y r n with hx
    have hx0 : intPairing (wallNormal n) x = 0 := by
      rw [hx, bendPoint, intPairing_add_right, intPairing_smul_right, intPairing_intCast,
        dotProduct_comm, ← wallHeight, div_mul_cancel₀ _ (Int.cast_ne_zero.2 hc.1), add_neg_cancel]
    obtain ⟨a, ha, hna⟩ := hy
    have hgen : IsGenericOn (wallNormal n) x :=
      ha.add_smul hna (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)) hx0
    rw [map_mul, ih _ (degree_sub_lt_of_mem_bendDegrees hp) _ rfl x, algebraMap_bendCoeff h₀ h hn
      hgen]
    refine IsArrivalPoint.add_smul (e := r) ⟨a, ha, hna⟩ hx0 ?_
    rw [dotProduct_comm, ← wallHeight, ← wallHeight_add_nsmul h.skew n _ j, add_assoc,
      ← wallExponent_add, tsub_add_cancel_of_le hle]
    exact hc.1

/-- **Theta functions are rational** at the general points. -/
theorem algebraMap_multiplierTheta (h₀ : 𝔇₀.IsClusterDiagram d) (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) {m : ι → ℤ} (hm : IsMultiplierExponent d m)
    {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (a : ι → ℤ) :
    algebraMap ℚ k (𝔇₀.multiplierTheta d Q m a) = 𝔇.multiplierTheta d Q m a := by
  rw [multiplierTheta_eq_quantumTheta_rescale h₀.1 hm, multiplierTheta_eq_quantumTheta_rescale h.1
    hm]
  by_cases h0 : m = 0
  · simp only [quantumTheta, if_pos h0]
    split_ifs
    exacts [map_one _, map_zero _]
  by_cases ha : ∃ ν : ex →₀ ℕ, a = m + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [quantumTheta_eq_lineSum hinj hQ h0, quantumTheta_eq_lineSum hinj hQ h0,
      algebraMap_lineSum h₀ h ν Q (hQ.isArrivalPoint _)]
  · push Not at ha
    rw [quantumTheta_eq_zero h0 ha, quantumTheta_eq_zero h0 ha, map_zero]

/-- Theta functions agree at general points where the sums over broken lines agree. -/
theorem multiplierTheta_congr (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) {m : ι → ℤ} (hm : IsMultiplierExponent d m)
    {Q Q' : ι → ℝ} (hQ : IsGenericOn 0 Q) (hQ' : IsGenericOn 0 Q')
    (hline : ∀ ν, (𝔇.rescale d).lineSum 1 m Q ν = (𝔇.rescale d).lineSum 1 m Q' ν) (a : ι → ℤ) :
    𝔇.multiplierTheta d Q m a = 𝔇.multiplierTheta d Q' m a := by
  rw [multiplierTheta_eq_quantumTheta_rescale h.1 hm, multiplierTheta_eq_quantumTheta_rescale h.1
    hm]
  by_cases h0 : m = 0
  · simp only [quantumTheta, if_pos h0]
  by_cases ha : ∃ ν : ex →₀ ℕ, a = m + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [quantumTheta_eq_lineSum hinj hQ h0, quantumTheta_eq_lineSum hinj hQ' h0, hline]
  · push Not at ha
    rw [quantumTheta_eq_zero h0 ha, quantumTheta_eq_zero h0 ha]

end FurtherTheorems.ThetaBases
