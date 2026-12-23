/-
Stokes constants are not unique when the series of a family are dependent.
-/
import Canon.KnotResurgence.Stokes
import Mathlib.Analysis.Analytic.Constructions

/-!
# Proportional series make the Stokes constants ambiguous

If two members of a family have congruent exponents and proportional series, then the jumps do not
tell them apart: a multiple of one term may be traded for one of the other.  So some Stokes
constants of such a family are not integers, and integrality of all Stokes constants contains the
statement that no two members are proportional in this way.

* `FurtherProofs.StokesIntegrality.exists_isStokesData_not_int`: **a family with two proportional
  members has Stokes constants that are not integers**, if it has Stokes constants at all.
* `FurtherProofs.StokesIntegrality.eq_of_forall_isStokesData_int`: so **integrality of all Stokes
  constants separates the members**.
-/

namespace FurtherProofs.StokesIntegrality

open Complex Filter PowerSeries Resurgence ExponentialFamily

open scoped Real Topology

theorem borelSeries_smul (c : ℂ) (f : PowerSeries ℂ) : borelSeries (c • f) = c • borelSeries f := by
  ext n
  simp [borelSeries, borelTransform, FormalMultilinearSeries.ofScalars, mul_div_assoc, smul_smul]

/-- Borel sums are homogeneous. -/
theorem hasBorelSumAlong_smul (c : ℂ) {f : PowerSeries ℂ} {τ : ℂ} {θ : ℝ} {s : ℂ}
    (h : HasBorelSumAlong f τ θ s) : HasBorelSumAlong (c • f) τ θ (c * s) := by
  obtain ⟨g, hg, ha, ht⟩ := h
  refine ⟨c • g, ?_, fun t h0 => (ha t h0).const_smul, ?_⟩
  · rw [borelSeries_smul]
    exact hg.const_smul
  · refine (ht.const_mul c).congr fun R => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Lateral limits are homogeneous. -/
theorem hasLateralLimit_smul {c : ℂ} (hc : c ≠ 0) {f : PowerSeries ℂ} {τ : ℂ} {l : Filter ℝ}
    {s : ℂ} (h : HasLateralLimit f τ l s) : HasLateralLimit (c • f) τ l (c * s) := by
  refine ⟨h.1.mono fun θ hθ => hθ.imp' (c * ·) fun s' => hasBorelSumAlong_smul c, fun ε hε => ?_⟩
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  filter_upwards [h.2 (ε / ‖c‖) (div_pos hε hc')] with θ hθ s' hs'
  have h1 := hasBorelSumAlong_smul c⁻¹ hs'
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
  have h2 := hθ _ h1
  rw [lt_div_iff₀ hc', ← norm_mul, sub_mul, mul_right_comm, inv_mul_cancel₀ hc, one_mul] at h2
  rwa [mul_comm c s]

/-- Lateral limits are unique. -/
theorem eq_of_hasLateralLimit {f : PowerSeries ℂ} {τ : ℂ} {l : Filter ℝ} {s s' : ℂ}
    (h : HasLateralLimit f τ l s) (h' : HasLateralLimit f τ l s') : s = s' := by
  by_contra hne
  have hε : 0 < ‖s - s'‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  obtain ⟨θ, ⟨x, hx⟩, h1, h2⟩ := (h.1.and_eventually ((h.2 _ hε).and (h'.2 _ hε))).exists
  have h3 := norm_sub_le (x - s') (x - s)
  rw [sub_sub_sub_cancel_left] at h3
  linarith [h1 x hx, h2 x hx]

variable {J : Type*} (F : ExponentialFamily J)

theorem singularPoint_add {a b b' : J} {m : ℤ} (hm : F.singularPoint b b' m = 0) (k : ℤ) :
    F.singularPoint a b' (k + m) = F.singularPoint a b k := by
  rw [← add_zero (F.singularPoint a b k), ← hm]
  simp only [singularPoint]
  push_cast
  ring

open Classical in
/-- If two members of a family have congruent exponents and proportional series, then any multiple
of one term of a jump may be traded for one of the other. -/
theorem isStokesData_trade {S : J → J → ℤ → ℂ} (hS : F.IsStokesData S) {b b' : J} (hb : b ≠ b')
    {m : ℤ} (hm : F.singularPoint b b' m = 0) {c : ℂ} (hc : c ≠ 0)
    (hφ : F.series b' = c • F.series b) (a₀ : J) (k₀ : ℤ) (hk₀ : F.singularPoint a₀ b k₀ ≠ 0)
    (x : ℂ) :
    F.IsStokesData fun a j k => S a j k +
      if a = a₀ then (if (j, k) = (b, k₀) then x * c else 0) -
        if (j, k) = (b', k₀ + m) then x else 0
      else 0 := by
  refine ⟨hS.1, fun σ σ' k h => ?_, fun θ => ?_⟩
  · simp only [hS.2.1 σ σ' k h, zero_add]
    split_ifs with h1 h2 h3 h3
    · exact absurd ((Prod.ext_iff.1 h2).1.symm.trans (Prod.ext_iff.1 h3).1) hb
    · rw [Prod.mk.injEq] at h2
      rw [h2.1, h2.2, h1] at h
      exact absurd h hk₀
    · rw [Prod.mk.injEq] at h3
      rw [h3.1, h3.2, h1, singularPoint_add F hm] at h
      exact absurd h hk₀
    · simp
    · rfl
  obtain ⟨r, hr, H⟩ := hS.2.2 θ
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨upper, lower, hlim, hsum⟩ := H t ht
  refine ⟨upper, lower, hlim, fun σ => ?_⟩
  have hlow : lower b' = c * lower b := by
    refine eq_of_hasLateralLimit (hlim b').2 ?_
    rw [hφ]
    exact hasLateralLimit_smul hc (hlim b).2
  rw [← add_zero (upper σ - lower σ)]
  simp only [add_mul]
  refine (hsum σ).add ?_
  by_cases hσ : σ = a₀
  swap
  · simp only [if_neg hσ, zero_mul]
    exact hasSum_zero
  subst hσ
  simp only [if_true]
  by_cases hray : (b, k₀) ∈ F.onRay σ θ
  · have hray' : (b', k₀ + m) ∈ F.onRay σ θ := by
      obtain ⟨u, hu, h⟩ := hray
      exact ⟨u, hu, (singularPoint_add F hm k₀).trans h⟩
    have h3 := (hasSum_ite_eq (⟨_, hray⟩ : F.onRay σ θ)
      (x * c * exp (-F.singularPoint σ b k₀ / ((t : ℂ) * Circle.exp θ)) * lower b)).sub
      (hasSum_ite_eq (⟨_, hray'⟩ : F.onRay σ θ)
        (x * exp (-F.singularPoint σ b k₀ / ((t : ℂ) * Circle.exp θ)) * lower b'))
    rw [hlow, show ∀ E : ℂ, x * c * E * lower b - x * E * (c * lower b) = 0 from fun E => by ring]
      at h3
    refine h3.congr_fun fun p => ?_
    rw [sub_mul, sub_mul]
    congr 1
    · by_cases hp : p = ⟨_, hray⟩
      · subst hp
        simp
      · rw [if_neg hp, if_neg fun h => hp (Subtype.ext h), zero_mul, zero_mul]
    · by_cases hp : p = ⟨_, hray'⟩
      · subst hp
        simp [singularPoint_add F hm, hlow]
      · rw [if_neg hp, if_neg fun h => hp (Subtype.ext h), zero_mul, zero_mul]
  · refine (hasSum_zero (β := F.onRay σ θ)).congr_fun fun p => ?_
    have h1 : (p.1.1, p.1.2) ≠ (b, k₀) := fun h => hray (h ▸ p.2)
    have h2 : (p.1.1, p.1.2) ≠ (b', k₀ + m) := by
      intro h
      obtain ⟨u, hu, hp⟩ := (h ▸ p.2 : (b', k₀ + m) ∈ F.onRay σ θ)
      exact hray ⟨u, hu, (singularPoint_add F hm k₀).symm.trans hp⟩
    rw [if_neg h1, if_neg h2, sub_zero, zero_mul, zero_mul]

/-- **A family with two proportional members has Stokes constants that are not integers**, if it
has Stokes constants at all. -/
theorem exists_isStokesData_not_int {S : J → J → ℤ → ℂ} (hS : F.IsStokesData S) {b b' : J}
    (hb : b ≠ b') {m : ℤ} (hm : F.singularPoint b b' m = 0) {c : ℂ} (hc : c ≠ 0)
    (hφ : F.series b' = c • F.series b) :
    ∃ S', F.IsStokesData S' ∧ ¬ ∀ i j k, ∃ z : ℤ, S' i j k = z := by
  classical
  have hk₀ : F.singularPoint b b 1 ≠ 0 := by simp [singularPoint, Real.pi_ne_zero]
  refine ⟨_, isStokesData_trade F hS hb hm hc hφ b 1 hk₀ ((1 / 2 - S b b 1) / c), fun h => ?_⟩
  obtain ⟨z, hz⟩ := h b b 1
  have h1 : ¬ ((b, (1 : ℤ)) = (b', 1 + m)) := fun h => hb (Prod.ext_iff.1 h).1
  simp only [if_true, if_neg h1, sub_zero, div_mul_cancel₀ _ hc, add_sub_cancel] at hz
  have h2 : ((1 : ℤ) : ℂ) = ((2 * z : ℤ) : ℂ) := by
    push_cast
    rw [← hz]
    norm_num
  have h3 := Int.cast_injective h2
  omega

/-- If all Stokes constants of a resurgent family are integers, then members with congruent
exponents and proportional series are equal. -/
theorem eq_of_forall_isStokesData_int (hF : ∃ S, F.IsStokesData S)
    (hint : ∀ S, F.IsStokesData S → ∀ i j k, ∃ z : ℤ, S i j k = z) {b b' : J} {m : ℤ}
    (hm : F.singularPoint b b' m = 0) {c : ℂ} (hc : c ≠ 0) (hφ : F.series b' = c • F.series b) :
    b = b' := by
  by_contra hb
  obtain ⟨S, hS⟩ := hF
  obtain ⟨S', hS', h⟩ := exists_isStokesData_not_int F hS hb hm hc hφ
  exact h (hint S' hS')

end FurtherProofs.StokesIntegrality
