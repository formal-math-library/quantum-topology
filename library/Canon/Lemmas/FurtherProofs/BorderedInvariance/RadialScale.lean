/-
Discs of the plane scaled along the rays.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.PlaneIsotopy.Bijective
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Scaling a disc along the rays

A closed ball is scaled by a factor at most one at the end of a family of diffeomorphisms that
move points along their rays, inside a given larger ball.

## Main results

* `FurtherProofs.BorderedGlue.exists_supportedFamily_scale`: the family.
-/

open Set Function Metric Manifold
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A map that stretches the rays by a factor which grows with the radius is bijective. -/
theorem bijective_stretch {a : ℝ → ℝ} (ha : Continuous a) (hm : Monotone a) {s : ℝ} (hs : 0 < s)
    (hsa : ∀ u, s ≤ a u) : Bijective fun z : E => a (‖z‖ ^ 2) • z := by
  have hpos : ∀ u, 0 < a u := fun u => hs.trans_le (hsa u)
  have hle : ∀ z w : E, a (‖z‖ ^ 2) • z = a (‖w‖ ^ 2) • w → ‖w‖ ≤ ‖z‖ := fun z w h => by
    by_contra hlt
    have h1 := congrArg norm h
    simp only [norm_smul, Real.norm_of_nonneg (hpos _).le] at h1
    have h2 := hm (pow_le_pow_left₀ (norm_nonneg z) (not_le.1 hlt).le 2)
    nlinarith [norm_nonneg z, hpos (‖w‖ ^ 2), not_le.1 hlt, mul_le_mul_of_nonneg_right h2
      (norm_nonneg z), mul_lt_mul_of_pos_left (not_le.1 hlt) (hpos (‖w‖ ^ 2))]
  refine ⟨fun z w h => ?_, fun y => ?_⟩
  · have he : ‖z‖ = ‖w‖ := le_antisymm (hle w z h.symm) (hle z w h)
    simp only [he] at h
    exact smul_right_injective E (hpos _).ne' h
  · have h0 : 0 ≤ ‖y‖ / s := by positivity
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc h0 (f := fun x => a (x ^ 2) * x)
      (by fun_prop) (show ‖y‖ ∈ Icc _ _ from ⟨by simp, by
        calc ‖y‖ = s * (‖y‖ / s) := (mul_div_cancel₀ _ hs.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (hsa _) h0⟩)
    have hz : ‖(a (x ^ 2))⁻¹ • y‖ = x := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hpos _).le, ← hxy,
        inv_mul_cancel_left₀ (hpos _).ne']
    refine ⟨(a (x ^ 2))⁻¹ • y, ?_⟩
    simp only [hz]
    exact smul_inv_smul₀ (hpos _).ne' y

/-- Its derivative is invertible. -/
theorem exists_hasFDerivAt_stretch [FiniteDimensional ℝ E] {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    (hm : Monotone a) (hpos : ∀ u, 0 < a u) (z : E) :
    ∃ f' : E ≃L[ℝ] E, HasFDerivAt (fun z : E => a (‖z‖ ^ 2) • z) (f' : E →L[ℝ] E) z := by
  have h1 : HasFDerivAt (fun z : E => a (‖z‖ ^ 2)) (deriv a (‖z‖ ^ 2) • (2 • innerSL ℝ z)) z :=
    (ha _).hasDerivAt.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 := h1.smul (hasFDerivAt_id z)
  set L : E →L[ℝ] E := a (‖z‖ ^ 2) • ContinuousLinearMap.id ℝ E +
    (deriv a (‖z‖ ^ 2) • (2 • innerSL ℝ z)).smulRight (id z)
  have hL : ∀ v, L v = a (‖z‖ ^ 2) • v + (deriv a (‖z‖ ^ 2) * (2 * ⟪z, v⟫_ℝ)) • z := fun v => by
    simp [L]
  have hinj : Injective (L : E →ₗ[ℝ] E) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : a (‖z‖ ^ 2) • v + (deriv a (‖z‖ ^ 2) * (2 * ⟪z, v⟫_ℝ)) • z = 0 :=
      (hL v).symm.trans hv
    have h3 := congrArg (fun w => ⟪z, w⟫_ℝ) hv'
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at h3
    have h4 : ⟪z, v⟫_ℝ * (a (‖z‖ ^ 2) + 2 * deriv a (‖z‖ ^ 2) * ‖z‖ ^ 2) = 0 := by linarith
    have h5 : 0 < a (‖z‖ ^ 2) + 2 * deriv a (‖z‖ ^ 2) * ‖z‖ ^ 2 := by
      have := hm.deriv_nonneg (x := ‖z‖ ^ 2)
      have := hpos (‖z‖ ^ 2)
      positivity
    rw [(mul_eq_zero.1 h4).resolve_right h5.ne', mul_zero, mul_zero, zero_smul, add_zero] at hv'
    exact (smul_eq_zero.1 hv').resolve_left (hpos _).ne'
  exact ⟨(LinearEquiv.ofInjectiveEndo (L : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv, h2⟩

/-- **Scaling a ball along the rays.**  The family is supported in the larger ball. -/
theorem exists_supportedFamily_scale [FiniteDimensional ℝ E] {s r R : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hr : 0 ≤ r) (hrR : r < R) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily (ball 0 R) Θ ∧ (∀ t z, ∃ c : ℝ, 0 < c ∧ Θ t z = c • z) ∧
      ∀ z, ‖z‖ ≤ r → Θ 1 z = s • z := by
  set m := (r + R) / 2
  have hrm : r < m := by simp only [m]; linarith
  have hmR : m < R := by simp only [m]; linarith
  have hd : 0 < m ^ 2 - r ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hrm hr two_ne_zero)
  set w : ℝ → ℝ := fun u => Real.smoothTransition ((u - r ^ 2) / (m ^ 2 - r ^ 2)) with hw
  set a : ℝ → ℝ → ℝ := fun t u => 1 - Real.smoothTransition t * (1 - s) * (1 - w u) with ha
  have hws : ContDiff ℝ ∞ w :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hw1 : ∀ u, m ^ 2 ≤ u → w u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))
  have hw0 : ∀ u ≤ r ^ 2, w u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have hmono : ∀ t, Monotone (a t) := fun t u v huv => by
    have h1 : w u ≤ w v := Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) hd.le)
    have h2 := mul_nonneg (Real.smoothTransition.nonneg t) hs1
    simp only [ha]
    nlinarith
  have hsa : ∀ t u, s ≤ a t u := fun t u => by
    have h1 : w u ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have h2 : Real.smoothTransition t * (1 - s) * (1 - w u) ≤ 1 * (1 - s) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one t) hs1)
        (by linarith [h1.1]) (by linarith [h1.2]) (by linarith)
    simp only [ha]
    linarith
  have hpos : ∀ t u, 0 < a t u := fun t u => hs.1.trans_le (hsa t u)
  have has : ContDiff ℝ ∞ (uncurry a) := contDiff_const.sub
    (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
      (contDiff_const.sub (hws.comp contDiff_snd)))
  have hat : ∀ t, ContDiff ℝ ∞ (a t) := fun t => has.comp (contDiff_const.prodMk contDiff_id)
  have hΘ : ContDiff ℝ ∞ (uncurry fun t (z : E) => a t (‖z‖ ^ 2) • z) :=
    (has.comp (contDiff_fst.prodMk ((contDiff_norm_sq ℝ).comp contDiff_snd))).smul contDiff_snd
  have hbij := fun t => bijective_stretch (E := E) (hat t).continuous (hmono t) hs.1 (hsa t)
  obtain ⟨G, hG⟩ := PlaneIsotopy.exists_isotopy_of_bijective hΘ hbij fun t =>
    exists_hasFDerivAt_stretch ((hat t).differentiable (by simp)) (hmono t) (hpos t)
  have hGs : ContDiff ℝ ∞ (uncurry fun t (z : E) => (G.symm (t, z)).2) := by
    obtain ⟨g', hg', hgs'⟩ : ∃ g', (G.symm : ℝ × E → ℝ × E) = g' ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ g' :=
      ⟨_, rfl, G.symm.contMDiff⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff, ← hg'] at hgs'
    exact contDiff_snd.comp hgs'
  have hinv : ∀ t (z : E), (G.symm (t, a t (‖z‖ ^ 2) • z)).2 = z := fun t z => by
    rw [← hG t z, Diffeomorph.symm_apply_apply]
  refine ⟨fun t z => a t (‖z‖ ^ 2) • z, ⟨hΘ, fun z => ?_, ⟨_, hGs, fun t z => ⟨hinv t z, ?_⟩⟩,
    closedBall 0 m, isCompact_closedBall 0 m, closedBall_subset_ball hmR, fun t z hz => ?_⟩,
    fun t z => ⟨_, hpos t _, rfl⟩, fun z hz => ?_⟩
  · simp [ha, Real.smoothTransition.zero]
  · obtain ⟨z, rfl⟩ := (hbij t).2 z
    exact congrArg (fun z : E => a t (‖z‖ ^ 2) • z) (hinv t z)
  · rw [mem_closedBall_zero_iff, not_le] at hz
    simp only [ha, hw1 _ (pow_le_pow_left₀ (hr.trans hrm.le) hz.le 2)]
    simp
  · simp only [ha, hw0 _ (pow_le_pow_left₀ (norm_nonneg z) hz 2), Real.smoothTransition.one]
    simp

end FurtherProofs.BorderedGlue

end
