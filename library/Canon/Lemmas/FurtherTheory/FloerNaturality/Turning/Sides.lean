/-
Functions with the same lower side near a common regular zero.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Functions with the same lower side

Two smooth functions which are negative at the same points near a common zero, where neither has a
critical point, have the same signs there, and their differentials at the zero are positive
multiples of each other. A smooth curve on the unit sphere of a space of dimension at least three
misses a point of the sphere.

## Main results

* `FurtherTheory.FloerNaturality.eventually_sign_eq`: the signs;
* `FurtherTheory.FloerNaturality.exists_pos_smul_eq`: the differentials;
* `FurtherTheory.FloerNaturality.exists_unit_forall_ne`: the missed point.
-/

noncomputable section

open Set Filter Function Module
open scoped ContDiff Topology

namespace FurtherTheory.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}

/-- A function takes negative values arbitrarily near a zero which is not critical. -/
theorem frequently_neg (hf : f x = 0) (hd : fderiv ℝ f x ≠ 0) : ∃ᶠ y in 𝓝 x, f y < 0 := by
  intro h
  refine hd (IsLocalMin.fderiv_eq_zero (f := f) ?_)
  filter_upwards [h] with y hy
  rw [hf]
  exact not_lt.1 hy

/-- The derivative of a smooth function does not vanish near a point where it does not vanish. -/
theorem eventually_fderiv_ne (hf : ContDiffAt ℝ ∞ f x) (hd : fderiv ℝ f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ fderiv ℝ f y ≠ 0 := by
  have h1 : ContDiffAt ℝ 1 f x := hf.of_le (by simp)
  filter_upwards [h1.eventually (by simp),
    (h1.continuousAt_fderiv (by simp)).eventually_ne hd] with y hy hy'
  exact ⟨hy.continuousAt, hy'⟩

/-- **Two functions with the same lower side near a common regular zero have the same signs.** -/
theorem eventually_sign_eq (hf : ContDiffAt ℝ ∞ f x) (hfd : fderiv ℝ f x ≠ 0)
    (hg : ContDiffAt ℝ ∞ g x) (hgd : fderiv ℝ g x ≠ 0) (h : ∀ᶠ y in 𝓝 x, f y < 0 ↔ g y < 0) :
    ∀ᶠ y in 𝓝 x, SignType.sign (f y) = SignType.sign (g y) := by
  have key : ∀ {u v : E → ℝ} {y : E}, ContinuousAt v y → fderiv ℝ u y ≠ 0 →
      (∀ᶠ z in 𝓝 y, u z < 0 ↔ v z < 0) → u y = 0 → v y = 0 := fun {u v y} hv hu huv h0 => by
    refine le_antisymm (not_lt.1 fun hpos => ?_) (not_lt.1 fun hneg => ?_)
    · obtain ⟨z, h1, h2, h3⟩ := ((frequently_neg h0 hu).and_eventually
        (huv.and (hv.eventually (eventually_gt_nhds hpos)))).exists
      exact h3.asymm (h2.1 h1)
    · exact (huv.self_of_nhds.2 hneg).ne h0
  filter_upwards [eventually_fderiv_ne hf hfd, eventually_fderiv_ne hg hgd,
    h.eventually_nhds] with y h1 h2 h3
  rcases lt_trichotomy (f y) 0 with h4 | h4 | h4
  · rw [sign_neg h4, sign_neg (h3.self_of_nhds.1 h4)]
  · rw [h4, key h2.1 h1.2 h3 h4]
  · have h5 : ¬g y < 0 := fun h => (h3.self_of_nhds.2 h).asymm h4
    have h6 : g y ≠ 0 := fun h => h4.ne' (key h1.1 h2.2 (h3.mono fun z hz => hz.symm) h)
    rw [sign_pos h4, sign_pos (lt_of_le_of_ne (not_lt.1 h5) h6.symm)]

/-- **The differentials of two functions with the same signs near a common zero**, where the second
is not critical, are positive multiples of each other unless the first vanishes. -/
theorem exists_pos_smul_eq (hf : DifferentiableAt ℝ f x) (hfd : fderiv ℝ f x ≠ 0)
    (hg : DifferentiableAt ℝ g x) (hgd : fderiv ℝ g x ≠ 0) (hfx : f x = 0) (hgx : g x = 0)
    (h : ∀ᶠ y in 𝓝 x, SignType.sign (f y) = SignType.sign (g y)) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ f x = c • fderiv ℝ g x := by
  -- no direction leads to different signs
  have key : ∀ v, fderiv ℝ f x v < 0 → fderiv ℝ g x v ≤ 0 := fun v hv => by
    by_contra! hpos
    have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd : ∀ {u : E → ℝ}, DifferentiableAt ℝ u x →
        HasDerivAt (fun s : ℝ => u (x + s • v)) (fderiv ℝ u x v) 0 := fun hu =>
      hu.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have h1 := eventually_nhdsWithin_sign_eq_of_deriv_neg (x₀ := 0)
      (by rw [(hd hf).deriv]; exact hv) (by simpa using hfx)
    have h2 := eventually_nhdsWithin_sign_eq_of_deriv_pos (x₀ := 0)
      (by rw [(hd hg).deriv]; exact hpos) (by simpa using hgx)
    have hc : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
      simpa using hl.continuousAt.tendsto
    obtain ⟨s, ⟨h3, h4, h5⟩, hs⟩ := (((h1.and (h2.and (hc.eventually h))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    rw [h3, h4, zero_sub, sub_zero, sign_neg (neg_lt_zero.2 hs), sign_pos hs] at h5
    exact absurd h5 (by decide)
  obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ g x u = 1 := by
    obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ g x u ≠ 0 := by
      by_contra! h0
      exact hgd (ContinuousLinearMap.ext h0)
    exact ⟨(fderiv ℝ g x u)⁻¹ • u, by simp [hu]⟩
  have hker : ∀ v, fderiv ℝ g x v = 0 → ¬fderiv ℝ f x v < 0 := fun v hv hneg => by
    obtain ⟨ε, hε, h1⟩ : ∃ ε > 0, fderiv ℝ f x v + ε * fderiv ℝ f x u < 0 := by
      have hc : Continuous fun ε : ℝ => fderiv ℝ f x v + ε * fderiv ℝ f x u := by fun_prop
      obtain ⟨ε, h1, h2⟩ := (((hc.tendsto' 0 _ (by simp)).eventually
        (eventually_lt_nhds hneg)).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
      exact ⟨ε, h2, h1⟩
    have h2 := key (v + ε • u) (by simpa using h1)
    simp only [map_add, map_smul, hv, hu, smul_eq_mul] at h2
    linarith
  have hker' : ∀ v, fderiv ℝ g x v = 0 → fderiv ℝ f x v = 0 := fun v hv =>
    le_antisymm (by simpa using hker (-v) (by simp [hv])) (not_lt.1 (hker v hv))
  have heq : fderiv ℝ f x = fderiv ℝ f x u • fderiv ℝ g x := ContinuousLinearMap.ext fun v => by
    have h1 := hker' (v - fderiv ℝ g x v • u) (by simp [hu])
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
    simp [h1, mul_comm]
  refine ⟨_, lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun h0 => hfd ?_, heq⟩
  · have := key u hlt
    linarith
  · rw [heq, ← h0, zero_smul]

/-- A smooth curve on the unit sphere of a space of dimension at least three misses a point. -/
theorem exists_unit_forall_ne {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hF : 2 < finrank ℝ F) {ν : ℝ → F} (hν : ContDiff ℝ ∞ ν) :
    ∃ q : F, ‖q‖ = 1 ∧ ∀ t, ν t ≠ q := by
  have h1 : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 • ν p.2 :=
    (contDiff_fst.smul ((hν.of_le (by simp)).comp contDiff_snd))
  obtain ⟨q, hq⟩ := (h1.dense_compl_range_of_finrank_lt_finrank (by simpa using hF)).nonempty
  have hq0 : q ≠ 0 := fun h => hq ⟨(0, 0), by simp [h]⟩
  refine ⟨‖q‖⁻¹ • q, by simp [norm_smul, hq0], fun t ht => hq ⟨(‖q‖, t), ?_⟩⟩
  simp [ht, smul_smul, hq0]

end FurtherTheory.FloerNaturality

end
