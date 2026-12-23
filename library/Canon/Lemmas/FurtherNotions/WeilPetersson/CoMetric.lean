/-
The co-metric of quadratic differentials is positive definite.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.AxisWeight
import Canon.Lemmas.FurtherNotions.WeilPetersson.Bound

/-!
# The Petersson product of quadratic differentials

On a surface of finite area the Petersson product of two bounded quadratic differentials is
integrable, and the product is positive definite.

## Main results

* `FurtherNotions.WeilPetersson.integrableOn_petersson`: the integrand is integrable.
* `FurtherNotions.WeilPetersson.coMetric_self_pos`: the product is positive definite.
* `FurtherNotions.WeilPetersson.coMetric_self_pos_of_isPuncturedSurface`
-/

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups

namespace FurtherNotions.WeilPetersson

open Teichmuller

variable {S : Type*} {p : ℍ → S}

/-- The Petersson product of two quadratic differentials is a function on the surface. -/
theorem petersson_smul (φ ψ : QuadraticDifferential p) {γ : SL(2, ℝ)} (hγ : γ ∈ deckGroup p)
    (z : ℍ) : petersson 4 ψ φ (γ • z) = petersson 4 ψ φ z :=
  SlashInvariantFormClass.petersson_smul (Subgroup.mem_map_of_mem _ hγ)

variable [TopologicalSpace S]

/-- The Petersson product of bounded quadratic differentials is integrable. -/
theorem integrableOn_petersson (hp : IsFiniteAreaUniformization p) {φ ψ : QuadraticDifferential p}
    {A B : ℝ} (hA : ∀ z : ℍ, ‖φ z‖ * z.im ^ 2 ≤ A) (hB : ∀ z : ℍ, ‖ψ z‖ * z.im ^ 2 ≤ B) :
    IntegrableOn (petersson 4 ψ φ) (sheet p) := by
  refine Measure.integrableOn_of_bounded (M := B * A) (volume_sheet_lt_top hp).ne
    (petersson_continuous 4 ψ.holo'.continuous φ.holo'.continuous).aestronglyMeasurable
    (.of_forall fun z => le_of_eq_of_le ?_
      (mul_le_mul (hB z) (hA z) (by positivity) (le_trans (by positivity) (hB z))))
  simp only [petersson, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos z.im_pos]
  norm_cast
  ring

/-- **The Petersson product is positive definite.** -/
theorem coMetric_self_pos (hp : IsFiniteAreaUniformization p) {φ : QuadraticDifferential p} {C : ℝ}
    (hC : ∀ z : ℍ, ‖φ z‖ * z.im ^ 2 ≤ C) (hφ : φ ≠ 0) : 0 < (coMetric p φ φ).re := by
  have hre (z : ℍ) : RCLike.re (petersson 4 φ φ z) = ‖φ z‖ ^ 2 * z.im ^ 4 := by
    rw [petersson, Complex.conj_mul']
    norm_cast
  have hint := integrableOn_petersson hp hC hC
  change 0 < RCLike.re (coMetric p φ φ)
  rw [coMetric_eq, ← integral_re hint]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun z => ?_) hint.re).2 ?_
  · rw [hre]
    positivity
  -- otherwise the differential vanishes almost everywhere
  obtain ⟨Δ, hΔ⟩ := hp.1
  have hu := isUniformization_deckGroup hΔ
  have := hu.countable
  have : Countable (moebiusGroup (deckGroup p)) := (Set.countable_range _).to_subtype
  set U := Function.support fun z => RCLike.re (petersson 4 φ φ z)
  have hU (γ : SL(2, ℝ)) (hγ : γ ∈ deckGroup p) (z : ℍ) : γ • z ∈ U ↔ z ∈ U := by
    simp only [U, Function.mem_support, petersson_smul φ φ hγ]
  refine pos_iff_ne_zero.2 fun h0 => hφ (DFunLike.ext _ _ fun z => ?_)
  have h := (isFundamentalDomain hu (sheet_spec hΔ).1 (sheet_spec hΔ).2).measure_zero_of_invariant U
    (by
      rintro ⟨_, ⟨γ, rfl⟩⟩
      ext z
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      exact hU _ (inv_mem γ.2) z) h0
  have hUo : IsOpen U := (RCLike.continuous_re.comp
    (petersson_continuous 4 φ.holo'.continuous φ.holo'.continuous)).isOpen_support
  have hz : z ∉ U := by
    rw [(hUo.measure_eq_zero_iff volume).1 h]
    exact Set.notMem_empty z
  rw [Function.notMem_support, hre] at hz
  simpa [z.im_ne_zero] using hz

/-- **On a punctured surface the co-metric is positive definite**, and so it is not degenerate. -/
theorem coMetric_self_pos_of_isPuncturedSurface {Sbar : Type*} [TopologicalSpace Sbar]
    {ι : S → Sbar} {g n : ℕ} (hp : IsFiniteAreaUniformization p)
    (hι : Surface.IsPuncturedSurface ι g n) {φ : QuadraticDifferential p} (hφ : φ ≠ 0) :
    0 < (coMetric p φ φ).re :=
  (exists_bound hp hι φ).elim fun _ hC => coMetric_self_pos hp hC hφ

end FurtherNotions.WeilPetersson
