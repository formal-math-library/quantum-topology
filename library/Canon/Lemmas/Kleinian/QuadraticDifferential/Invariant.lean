/-
Invariant quadratic differentials and coefficients of a tiling.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.Theta
import Canon.Lemmas.Kleinian.QuadraticDifferential.FiniteDimensional
import Canon.Lemmas.MeasureTheory.L1Dual

/-!
# Invariant differentials and the coefficients representing their functionals

Let a countable group tile an open set `U` by the fundamental set `F`.  The invariant holomorphic
differentials on `U` integrable on `F` form a space, on which the mass on `F` vanishes only at
zero.  A coefficient on
`F` spreads to an invariant one with the same bound; hence, as `L∞` is the dual of `L¹`, a
functional on that space of norm at most `c` is the pairing with an invariant coefficient bounded
by `c`, whatever the dimension.

## Main definitions

* `Kleinian.QuadraticDifferential.invariantDifferentials`: the space.

## Main results

* `Kleinian.QuadraticDifferential.exists_invariant_extension`: spreading a coefficient.
* `Kleinian.QuadraticDifferential.exists_invariant_coefficient_of_norm_le`: the representative.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate
open Kleinian.PoincareSeries

noncomputable section

namespace Kleinian.QuadraticDifferential

variable {Γ : Type*} [Group Γ] {T : Γ → ℂ → ℂ} {U F : Set ℂ}

/-- The invariant holomorphic differentials on `U` integrable on `F`, extended by zero. -/
def invariantDifferentials (T : Γ → ℂ → ℂ) (U F : Set ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {φ | DifferentiableOn ℂ φ U ∧ IntegrableOn φ F volume ∧
    (∀ a, ∀ z ∈ U, pullback (T a) φ z = φ z) ∧ ∀ z ∉ U, φ z = 0}
  zero_mem' := ⟨differentiableOn_const 0, integrableOn_zero, fun a z _ => by simp [pullback],
    fun z _ => rfl⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
    fun a z hz => by
      rw [Pi.add_apply, ← hf.2.2.1 a z hz, ← hg.2.2.1 a z hz]
      simp [pullback, add_mul],
    fun z hz => by simp [hf.2.2.2 z hz, hg.2.2.2 z hz]⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, hf.2.1.smul c,
    fun a z hz => by
      rw [Pi.smul_apply, ← hf.2.2.1 a z hz]
      simp [pullback, mul_assoc],
    fun z hz => by simp [hf.2.2.2 z hz]⟩

/-- An invariant differential integrable on `F`, cut off outside `U`, is a member. -/
theorem indicator_mem_invariantDifferentials (h : IsTiling T U F) {ψ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ ψ U) (hi : IntegrableOn ψ F)
    (hinv : ∀ a, ∀ z ∈ U, pullback (T a) ψ z = ψ z) :
    U.indicator ψ ∈ invariantDifferentials T U F :=
  ⟨hd.congr fun z hz => indicator_of_mem hz ψ,
    hi.congr_fun (fun z hz => (indicator_of_mem (h.subset hz) ψ).symm) h.measurableSet,
    fun a z hz => by
      simp only [pullback, indicator_of_mem hz, indicator_of_mem (h.mapsTo a hz)]
      exact hinv a z hz,
    fun z hz => indicator_of_notMem hz ψ⟩

/-- A pairing known on the space is known on all invariant differentials integrable on `F`. -/
theorem setIntegral_eq_of_forall_invariantDifferentials (h : IsTiling T U F) {ν μ : ℂ → ℂ}
    (hpair : ∀ φ ∈ invariantDifferentials T U F, ∫ z in F, ν z * φ z = ∫ z in F, μ z * φ z)
    {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ U) (hi : IntegrableOn ψ F)
    (hinv : ∀ a, ∀ z ∈ U, pullback (T a) ψ z = ψ z) :
    ∫ z in F, ν z * ψ z = ∫ z in F, μ z * ψ z := by
  have hc : ∀ τ : ℂ → ℂ, ∫ z in F, τ z * ψ z = ∫ z in F, τ z * U.indicator ψ z := fun τ =>
    setIntegral_congr_fun h.measurableSet fun z hz => by simp [indicator_of_mem (h.subset hz)]
  rw [hc, hc]
  exact hpair _ (indicator_mem_invariantDifferentials h hd hi hinv)

variable [Countable Γ]

/-- An invariant differential without mass on the fundamental set vanishes. -/
theorem eq_zero_of_mass_eq_zero (h : IsTiling T U F) {φ : ℂ → ℂ}
    (hφ : φ ∈ invariantDifferentials T U F) (h0 : mass φ F = 0) : φ = 0 := by
  have hT : ∀ a, ∀ᵐ z, z ∈ T a '' F → φ z = 0 := fun a => by
    have hi := integrableOn_norm_image h.isOpen (h.differentiableOn a) (h.injOn a) h.measurableSet
      h.subset (hφ.2.2.1 a) hφ.2.1.norm
    have hm : mass φ (T a '' F) = 0 :=
      (mass_image h.isOpen (h.differentiableOn a) (h.injOn a) h.measurableSet h.subset
        (hφ.2.2.1 a)).trans h0
    refine ((ae_restrict_iff' (h.measurableSet_image a h.measurableSet h.subset)).1
      ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z => norm_nonneg _) hi).1 hm)).mono
      fun z hz hzT => ?_
    simpa using hz hzT
  have hae : φ =ᵐ[volume.restrict U] 0 := by
    refine (ae_restrict_iff' h.isOpen.measurableSet).2 ?_
    filter_upwards [h.cover, ae_all_iff.2 hT] with z hz hall hzU
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hz hzU)
    exact hall a ha
  funext z
  by_cases hz : z ∈ U
  · exact Measure.eqOn_open_of_ae_eq hae h.isOpen hφ.1.continuousOn continuousOn_const hz
  · exact hφ.2.2.2 z hz

/-- **Spreading a coefficient**: a bounded coefficient on the fundamental set is almost everywhere
there that of an invariant coefficient with the same bound. -/
theorem exists_invariant_extension (h : IsTiling T U F) {ν : ℂ → ℂ} (hν : Measurable ν) {c : ℝ}
    (hc : 0 ≤ c) (hb : ∀ z, ‖ν z‖ ≤ c) :
    ∃ ν' : ℂ → ℂ, AEStronglyMeasurable ν' volume ∧ (∀ z, ‖ν' z‖ ≤ c) ∧ (∀ z ∉ U, ν' z = 0) ∧
      (∀ a, ∀ᵐ z, z ∈ U → ν' (T a z) * conj (deriv (T a) z) = ν' z * deriv (T a) z) ∧
      ν' =ᵐ[volume.restrict F] ν := by
  classical
  set D := fun a => T a '' F
  set O := fun a => ⋃ b ∈ {b | b ≠ a}, D b
  set E := fun a => D a \ O a
  have hEm : ∀ a, MeasurableSet (E a) := fun a =>
    (h.measurableSet_image a h.measurableSet h.subset).diff (MeasurableSet.biUnion
      (to_countable _) fun b _ => h.measurableSet_image b h.measurableSet h.subset)
  have hEU : ∀ a, E a ⊆ U := fun a =>
    sdiff_subset.trans ((image_mono h.subset).trans (h.mapsTo a).image_subset)
  have huniq : ∀ a b z, z ∈ E a → z ∈ D b → b = a := fun a b z hz hzb =>
    by_contra fun hne => hz.2 (mem_biUnion hne hzb)
  set g : Γ → ℂ → ℂ := fun a z => ν (U.piecewise (T a⁻¹) 0 z) *
    (conj (deriv (T a⁻¹) z) / deriv (T a⁻¹) z)
  have hg : ∀ a, Measurable (g a) := fun a =>
    (hν.comp ((h.differentiableOn a⁻¹).continuousOn.measurable_piecewise
      continuousOn_const h.isOpen.measurableSet)).mul
      ((Complex.continuous_conj.measurable.comp (measurable_deriv _)).div (measurable_deriv _))
  obtain ⟨f, hf, hfE⟩ := exists_measurable_piecewise E hEm g hg fun a b hab z hz =>
    absurd (huniq a b z hz.1 hz.2.1).symm hab
  set ν' := (⋃ a, E a).indicator f
  have heq : ∀ a z, z ∈ E a → ν' z = ν (T a⁻¹ z) *
      (conj (deriv (T a⁻¹) z) / deriv (T a⁻¹) z) := fun a z hz => by
    rw [show ν' z = f z from indicator_of_mem (mem_iUnion_of_mem a hz) f, hfE a hz]
    simp [g, indicator_of_mem (hEU a hz)]
  have hgood : ∀ᵐ z, z ∈ U → ∃ a, z ∈ E a := by
    have hsmall : ∀ᵐ z, ∀ a b, a ≠ b → ¬ z ∈ D a ∩ D b := by
      simp only [ae_all_iff]
      intro a b hab
      rw [ae_iff]
      simp only [not_not, ofPred_mem_eq]
      exact h.aedisjoint hab
    filter_upwards [h.cover, hsmall] with z hz hs hzU
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hz hzU)
    refine ⟨a, ha, fun hO => ?_⟩
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 hO
    exact hs b a hb ⟨hzb, ha⟩
  refine ⟨ν', (hf.indicator (MeasurableSet.iUnion hEm)).aestronglyMeasurable, fun z => ?_,
    fun z hz => indicator_of_notMem (fun hm => ?_) f, fun a => ?_, ?_⟩
  · by_cases hm : z ∈ ⋃ a, E a
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hm
      rw [heq a z ha, norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hb _)
      rw [norm_div, Complex.norm_conj]
      exact div_self_le_one _
    · simpa [ν', indicator_of_notMem hm] using hc
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    exact hz (hEU a ha)
  · filter_upwards [hgood] with z hz hzU
    obtain ⟨b, hzb⟩ := hz hzU
    have hTz : T a z ∈ E (a * b) := by
      obtain ⟨w, hw, rfl⟩ := hzb.1
      refine ⟨⟨w, hw, h.map_mul a b w (h.subset hw)⟩, fun hO => ?_⟩
      obtain ⟨e, he, v, hv, hve⟩ := mem_iUnion₂.1 hO
      refine he ?_
      rw [← mul_inv_cancel_left a e, huniq b (a⁻¹ * e) _ hzb ⟨v, hv, ?_⟩]
      rw [h.map_mul _ _ v (h.subset hv), hve, h.map_inv a hzU]
    have hda : ∀ c w, w ∈ U → DifferentiableAt ℂ (T c) w := fun c w hw =>
      (h.differentiableOn c).differentiableAt (h.isOpen.mem_nhds hw)
    have hchain : ∀ c, deriv (T (c * a)) z = deriv (T c) (T a z) * deriv (T a) z := fun c => by
      have hev : T (c * a) =ᶠ[𝓝 z] T c ∘ T a := by
        filter_upwards [h.isOpen.mem_nhds hzU] with w hw using h.map_mul c a w hw
      rw [hev.deriv_eq, deriv_comp z (hda c _ (h.mapsTo a hzU)) (hda a z hzU)]
    have hne : deriv (T a) z ≠ 0 := fun h0 => by
      have h1 := hchain a⁻¹
      rw [inv_mul_cancel, h0, mul_zero] at h1
      have hid : T 1 =ᶠ[𝓝 z] id := by
        filter_upwards [h.isOpen.mem_nhds hzU] with w hw using h.map_one w hw
      rw [hid.deriv_eq, deriv_id] at h1
      exact one_ne_zero h1
    have hb' : b⁻¹ = (a * b)⁻¹ * a := by group
    rw [heq _ _ hTz, heq b z hzb, hb', h.map_mul _ _ z hzU, hchain, map_mul]
    rcases eq_or_ne (deriv (T (a * b)⁻¹) (T a z)) 0 with h0 | h0
    · rw [h0]
      simp
    · field_simp
  · refine (ae_restrict_iff' h.measurableSet).2 ?_
    filter_upwards [hgood] with z hz hzF
    obtain ⟨a, ha⟩ := hz (h.subset hzF)
    obtain rfl : 1 = a := huniq a 1 z ha ⟨z, hzF, h.map_one z (h.subset hzF)⟩
    have hid : T 1 =ᶠ[𝓝 z] id := by
      filter_upwards [h.isOpen.mem_nhds (h.subset hzF)] with w hw using h.map_one w hw
    rw [heq 1 z ha, inv_one, hid.deriv_eq, hid.eq_of_nhds, deriv_id]
    simp

/-- **An invariant coefficient for a functional**: a functional of norm at most `c` on the
invariant differentials is the pairing with an invariant coefficient bounded by `c`. -/
theorem exists_invariant_coefficient_of_norm_le (h : IsTiling T U F)
    (ℓ : invariantDifferentials T U F →ₗ[ℂ] ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hℓ : ∀ φ, ‖ℓ φ‖ ≤ c * mass (φ : ℂ → ℂ) F) :
    ∃ ν : ℂ → ℂ, AEStronglyMeasurable ν volume ∧ (∀ z, ‖ν z‖ ≤ c) ∧ (∀ z ∉ U, ν z = 0) ∧
      (∀ a, ∀ᵐ z, z ∈ U → ν (T a z) * conj (deriv (T a) z) = ν z * deriv (T a) z) ∧
      ∀ φ : invariantDifferentials T U F, ∫ z in F, ν z * (φ : ℂ → ℂ) z = ℓ φ := by
  obtain ⟨μ, hμ, hμb, hμℓ⟩ := exists_bounded_density_of_norm_le _
    (fun f (hf : f ∈ invariantDifferentials T U F) => hf.2.1) ℓ hc hℓ
  obtain ⟨ν, hν, hνb, hν0, hinv, hνμ⟩ := exists_invariant_extension h hμ hc hμb
  exact ⟨ν, hν, hνb, hν0, hinv, fun φ =>
    (integral_congr_ae (hνμ.mono fun z hz => by simp [hz])).trans (hμℓ φ)⟩

end Kleinian.QuadraticDifferential
