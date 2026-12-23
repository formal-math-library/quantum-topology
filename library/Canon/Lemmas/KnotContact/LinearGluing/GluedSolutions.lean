/-
Solutions of the equation glued from two operators with one end.
-/
import Canon.Lemmas.KnotContact.LinearGluing.PartSolutions
import Canon.Lemmas.KnotContact.PositiveEquations
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OppositeNecks

/-!
# Solutions on the closed disc glued from two operators

Two operators with opposite ends are glued at a small scale to one on the closed disc, with
translation at the neck as an additional unknown.  Before the neck a solution of the glued equation
is near a solution of the first equation, and behind it, when the translation is added, near one of
the second equation: those on which the equations that frame the two operators have the same values.

## Main definitions

* `KnotContact.EndOperator.IsGluedSolution`: the solutions of the glued equation.
* `KnotContact.IsGluedFrom`: solutions near two given ones.

## Main result

* `KnotContact.EndOperator.IsOpposite.eventually_isGluedFrom`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {C C' : EndOperator} {r : Vec} {R R₀ ε v : ℝ} {u : ℂ → Vec}

/-- The section `u` over the closed disc and the translation by `v` at the neck, with the radius
`R`, solve the equation glued from `C` and `C'` at the scale `ε`. -/
structure EndOperator.IsGluedSolution (C C' : EndOperator) (r : Vec) (R ε : ℝ) (u : ℂ → Vec)
    (v : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ u upperHalf
  mem_range : ∀ s : ℝ, u s ∈ (closedFrame C C' ε s).range
  exists_turned : ∃ g, ContDiffOn ℝ ∞ g upperHalf ∧ g 0 ∈ (C'.frame 0).range ∧
    ∀ z ∈ upperHalf, z ≠ 0 → g z = u (invert z)
  eq_zero : ∀ z ∈ upperHalf, dbarOperator (Fin.elim0 : Fin 0 → ℝ) (closedPotential C C' ε) u z +
    v • invertForm (C'.operator (neckVariation r R)) z = 0

/-- Up to `η`, at the scale `ε` the section `u` is `ξ` before the neck.  Behind it `u` is `ξ'` after
translation by `v`. -/
def IsGluedFrom (r : Vec) (R ε η : ℝ) (ξ ξ' u : ℂ → Vec) (v : ℝ) : Prop :=
  (∀ z ∈ upperHalf, ‖z‖ ≤ √ε → ‖u z - ξ (z / ε)‖ ≤ η) ∧
    ∀ z ∈ upperHalf, √ε ≤ ‖z‖ →
      ‖u z + v • neckVariation r R (invert z) - ξ' (invert z)‖ ≤ η

namespace EndOperator.IsOpposite

variable (h : C.IsOpposite C' R₀) (hε : 0 < ε) (hεR : 2 * √ε * R₀ ≤ 1)
include h hε hεR

/-- Before the neck a solution of the glued equation solves the first equation. -/
theorem operator_scaled (hC' : C'.IsCap r) (hR : C'.IsStatic R)
    (hu : C.IsGluedSolution C' r R ε u v) {z : ℂ} (hz : z ∈ upperHalf) (h1 : ε * ‖z‖ * R₀ ≤ 1)
    (h2 : ε * ‖z‖ * (2 * R) < 1) : C.operator (fun z => u (ε * z)) z = 0 := by
  have hz' : (ε * z : ℂ) ∈ upperHalf := by
    rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
    exact mul_nonneg hε.le hz
  have hn : ‖(ε * z : ℂ)‖ = ε * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h3 := dbarOperator_comp_affine (α := ε) (β := 0) (x := Fin.elim0) (y := Fin.elim0) hε
    (fun i => i.elim0) (closedPotential C C' ε) u z
  have h4 : invertForm (C'.operator (neckVariation r R)) (ε * z) = 0 := by
    rcases eq_or_ne z 0 with rfl | h0
    · simp [invertForm]
    · rw [invertForm, hC'.operator_neckVariation hR, smul_zero]
      rw [norm_invert, hn, lt_inv_comm₀ (by have := hR.1; positivity)
        (mul_pos hε (norm_pos_iff.2 h0)), ← one_div, lt_div_iff₀ (by have := hR.1; positivity)]
      exact h2
  have h5 := hu.eq_zero _ hz'
  rw [h4, smul_zero, add_zero] at h5
  simp only [Complex.ofReal_zero, add_zero, h5, smul_zero] at h3
  rw [← h3, operator, dbarOperator_apply _ _ hz, dbarOperator_apply _ _ hz,
    h.closedPotential_of_le hε hεR hz' (by rwa [hn]), mul_div_cancel_left₀ _ hε',
    smul_inv_smul₀ hε.ne']

/-- Behind the neck a solution of the glued equation, after translation, solves the second
equation. -/
theorem operator_turned (hB : ContDiffOn ℝ ∞ C'.potential upperHalf) (hR : 0 < R)
    (hu : C.IsGluedSolution C' r R ε u v) {g : ℂ → Vec}
    (hg : ContDiffOn ℝ ∞ g upperHalf) (hgu : ∀ z ∈ upperHalf, z ≠ 0 → g z = u (invert z)) {z : ℂ}
    (hz : z ∈ upperHalf) (h1 : ε * R₀ * ‖z‖ < 1) :
    C'.operator (g + v • neckVariation r R) z = 0 := by
  have hw : ContDiffOn ℝ ∞ (neckVariation r R) upperHalf := (contDiff_neckVariation hR).contDiffOn
  have hw' : ContDiffOn ℝ ∞ (v • neckVariation r R) upperHalf := hw.const_smul v
  have key {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) (h1 : ε * R₀ * ‖z‖ < 1) :
      C'.operator (g + v • neckVariation r R) z = 0 := by
    have hi := invert_mem_upperHalf hz
    have h2 := invertForm_dbarOperator (B := closedPotential C C' ε) hz h0
      ((hu.contDiffOn _ hi).differentiableWithinAt (by simp))
    have h4 : invertForm (closedPotential C C' ε) z = C'.potential z := by
      rw [invertForm, h.closedPotential_of_ge hε hεR hi (by
        rw [norm_invert, ← one_div, le_div_iff₀ (norm_pos_iff.2 h0)]
        exact h1.le)]
      exact invertForm_invertForm C'.potential h0
    have h5 : C'.operator g z = -(v • C'.operator (neckVariation r R) z) := by
      have h6 : C'.operator g z = invertForm
          (dbarOperator (Fin.elim0 : Fin 0 → ℝ) (closedPotential C C' ε) u) z := by
        rw [h2, operator, dbarOperator_apply _ _ hz, dbarOperator_apply _ _ hz, h4,
          fderivWithin_congr_of_ne hgu hz h0, hgu z hz h0]
      rw [h6, invertForm, eq_neg_of_add_eq_zero_left (hu.eq_zero _ hi), smul_neg, smul_comm]
      exact congrArg (fun x => -(v • x)) (invertForm_invertForm _ h0)
    have h6 : C'.operator (g + v • neckVariation r R) =
        C'.operator g + v • C'.operator (neckVariation r R) := by
      rw [← puncturedHalf_elim0] at hg hw hw'
      rw [operator, dbarOperator_add hg hw', dbarOperator_smul hw]
    rw [h6, Pi.add_apply, Pi.smul_apply, h5, neg_add_cancel]
  rcases eq_or_ne z 0 with rfl | h0
  · have hs := hg.add hw'
    have h2 := hs.fderivWithin ScaledHalfPlane.uniqueDiffOn_upperHalf (m := ∞) (by simp)
    have h3 : ContinuousOn (C'.operator (g + v • neckVariation r R)) upperHalf :=
      ((((h2.clm_apply contDiffOn_const).add ((h2.clm_apply contDiffOn_const).const_smul _)).add
        (hB.clm_apply hs)).congr fun z hz => dbarOperator_apply _ _ hz).continuousOn
    have h4 : (𝓝[≠] (0 : ℂ) ⊓ 𝓟 upperHalf).NeBot :=
      (ScaledHalfPlane.uniqueDiffOn_upperHalf 0 hz).accPt
    refine tendsto_nhds_unique ((h3 0 hz).mono_left
      (inf_le_inf_right _ nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ⊓ 𝓟 upperHalf ≤ 𝓝[upperHalf] 0))
      (tendsto_const_nhds.congr' ?_)
    have h5 : ∀ᶠ z : ℂ in 𝓝 0, ε * R₀ * ‖z‖ < 1 :=
      (continuous_const.mul continuous_norm).continuousAt.eventually_lt_const (by simp)
    filter_upwards [mem_inf_of_right (mem_principal_self _), mem_inf_of_left self_mem_nhdsWithin,
      mem_inf_of_left (mem_nhdsWithin_of_mem_nhds h5)] with z hz h0 h1
    exact (key hz h0 h1).symm
  · exact key hz h0 h1

/-- Before the neck the boundary values are those of the first operator. -/
theorem mem_range_scaled (hu : C.IsGluedSolution C' r R ε u v) {s : ℝ} (h1 : ε * |s| * R₀ ≤ 1) :
    u (ε * s) ∈ (C.frame s).range := by
  have h2 := hu.mem_range (ε * s)
  rw [h.closedFrame_of_le hε hεR (by rwa [abs_mul, abs_of_pos hε]),
    mul_div_cancel_left₀ _ hε.ne'] at h2
  rwa [← Complex.ofReal_mul]

/-- Behind the neck the boundary values, after translation, are those of the second operator. -/
theorem mem_range_turned (hC' : C'.IsCap r) (hR : C'.IsStatic R)
    (hu : C.IsGluedSolution C' r R ε u v) {g : ℂ → Vec} (hg : g 0 ∈ (C'.frame 0).range)
    (hgu : ∀ z ∈ upperHalf, z ≠ 0 → g z = u (invert z)) {s : ℝ} (h1 : ε * R₀ * |s| ≤ 1) :
    (g + v • neckVariation r R) s ∈ (C'.frame s).range := by
  refine (C'.frame s).range.add_mem ?_ ((C'.frame s).range.smul_mem _ ?_)
  · rcases eq_or_ne s 0 with rfl | h0
    · exact_mod_cast hg
    · rw [hgu _ (by simp [upperHalf]) (by exact_mod_cast h0), invert_ofReal]
      have h2 := hu.mem_range (-1 / s)
      rwa [h.closedFrame_of_ge hε hεR (by
        rwa [abs_div, abs_neg, abs_one, le_div_iff₀ (abs_pos.2 h0)]),
        div_div_cancel₀ (neg_ne_zero.2 one_ne_zero)] at h2
  · rcases le_total |s| R with h2 | h2
    · rw [neckVariation_of_le hR.1 (by simpa using h2)]
      exact (C'.frame s).range.zero_mem
    · exact (C'.frame s).range.smul_mem _ (hC'.radial_mem_range hR h2)

end EndOperator.IsOpposite

theorem contDiffOn_of_mem_halfPlaneSolutions {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
    {B : ℂ → Vec →L[ℝ] Vec} {ξ : ℂ → Vec} (hξ : ξ ∈ halfPlaneSolutions F B r) :
    ContDiffOn ℝ ∞ ξ upperHalf :=
  puncturedHalf_elim0 ▸ (mem_halfPlaneSolutions.1 hξ).1.2.1

/-- A solution on a large part of the half plane is near the solution on all of it for which the
equations have the same values. -/
theorem EndOperator.IsCap.eventually_norm_sub_le (hC : C.IsCap r) {R q : ℝ} (hR : 0 < R)
    (hq : 0 < q) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {u ξ : ℂ → Vec} {T : ℝ}, ContDiffOn ℝ ∞ u upperHalf →
      (∀ s : ℝ, ε * |s| * R ≤ 1 → u s ∈ (C.frame s).range) →
      (∀ z ∈ upperHalf, ε * ‖z‖ * R ≤ 1 → C.operator u z = 0) →
      ξ ∈ halfPlaneSolutions C.frame C.potential r → (∀ i, C.forms i u = C.forms i ξ) →
      (∀ z ∈ upperHalf, 1 ≤ ε * ‖z‖ * (2 * R) → ε * ‖z‖ * R ≤ 1 → ‖u z - ξ z‖ ≤ T) →
        ∀ z ∈ upperHalf, ‖z‖ ≤ (√ε)⁻¹ → ‖u z - ξ z‖ ≤ q * T := by
  obtain ⟨δ, hδ, c, L₀, hc, hL₀, h⟩ := hC.exists_norm_le_part
  have h0 : Tendsto (fun ε : ℝ => 2 * R * (ε + √ε)) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun ε : ℝ => c * (2 * R * (ε + √ε)) ^ δ) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (h0.rpow_const (p := δ) (.inr hδ.1.le)).const_mul c
    rwa [Real.zero_rpow hδ.1.ne', mul_zero] at h1
  filter_upwards [self_mem_nhdsWithin, h0.eventually_le_const (by positivity : 0 < L₀⁻¹),
    h1.eventually_le_const hq] with ε hε h2 h3 u ξ T hu hF hD hξ hy hT z hz hzε
  replace hε : 0 < ε := hε
  have hs : 0 < √ε := Real.sqrt_pos.2 hε
  obtain ⟨hξ, hξ0⟩ := mem_halfPlaneSolutions.1 hξ
  have hL0 : 0 < L₀ := one_pos.trans_le hL₀
  have h4 {t : ℝ} (ht : t ≤ 2 * (2 * R * ε)⁻¹) : ε * t * R ≤ 1 := by
    calc ε * t * R ≤ ε * (2 * (2 * R * ε)⁻¹) * R := by gcongr
      _ = 1 := by field_simp
  have h5 {t : ℝ} (ht : (2 * R * ε)⁻¹ ≤ t) : 1 ≤ ε * t * (2 * R) := by
    calc 1 = ε * (2 * R * ε)⁻¹ * (2 * R) := by field_simp
      _ ≤ ε * t * (2 * R) := by gcongr
  have h6 : L₀ ≤ (2 * R * ε)⁻¹ := (le_inv_comm₀ hL0 (by positivity)).2
    (le_trans (by gcongr; linarith) h2)
  have h7 := h (u := u - ξ) (L := (2 * R * ε)⁻¹) (S := T) h6
    (hu.sub (puncturedHalf_elim0 ▸ hξ.2.1))
    (fun s hs => (C.frame s).range.sub_mem (hF s (h4 hs)) (hξ.2.2.1 s fun i => i.elim0))
    (fun z hz hzL => by
      rw [operator, dbarOperator_sub (puncturedHalf_elim0 ▸ hu) hξ.2.1, hξ0, sub_zero]
      exact hD z hz (h4 hzL))
    (fun i => by
      have hl : IsLinearMap ℝ (C.forms i) := isLinearMap_discForm (hC.isFramed.2.2.2.2.1 i)
      rw [hl.map_sub, hy, sub_self])
    (fun z hz h1 h2 => hT z hz (h5 h1) (h4 h2)) z hz
  have hsq : √ε * √ε = ε := Real.mul_self_sqrt hε.le
  have h8 : 2 * R * √ε ≤ 1 := by
    linarith [inv_le_one_of_one_le₀ hL₀, mul_pos hR hε]
  have hT0 : 0 ≤ T := by
    have h9 : ‖(((2 * R * ε)⁻¹ : ℝ) : ℂ)‖ = (2 * R * ε)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (norm_nonneg _).trans (hT ((2 * R * ε)⁻¹ : ℝ) (by simp [upperHalf]) (h5 h9.ge) (h4 (by
      rw [h9]
      linarith [inv_pos.2 (by positivity : 0 < 2 * R * ε)])))
  refine (h7 (hzε.trans (inv_anti₀ (by positivity) ?_))).trans (mul_le_mul_of_nonneg_right
    (le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hδ.1.le) hc) h3) hT0)
  · calc 2 * R * ε = 2 * R * √ε * √ε := by linear_combination (-(2 * R)) * hsq
      _ ≤ √ε := mul_le_of_le_one_left hs.le h8
  · calc (1 + ‖z‖) / (2 * R * ε)⁻¹ = 2 * R * (ε + ‖z‖ * ε) := by
          rw [div_inv_eq_mul]
          ring
      _ ≤ 2 * R * (ε + √ε) := by
        gcongr
        exact (mul_le_mul_of_nonneg_right hzε hε.le).trans_eq
          ((inv_mul_eq_iff_eq_mul₀ hs.ne').2 hsq.symm)

/-- Two sections that are small at distances up to `ε ^ (-1 / 2)` if they are bounded on an annulus
at the distance `1 / ε`, and that differ by a constant over the neck. -/
private theorem norm_le_of_neck {ε ρ q κ : ℝ} {V V' : ℂ → Vec} {m : Vec} (hε : 0 < ε) (hρ : 0 < ρ)
    (hερ : 2 * ρ * √ε ≤ 1) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 6) (hV : ContinuousOn V upperHalf)
    (hV' : ContinuousOn V' upperHalf)
    (B : ∀ {T : ℝ}, (∀ z ∈ upperHalf, 1 ≤ ε * ‖z‖ * (2 * ρ) → ε * ‖z‖ * ρ ≤ 1 → ‖V z‖ ≤ T) →
      ∀ z ∈ upperHalf, ‖z‖ ≤ (√ε)⁻¹ → ‖V z‖ ≤ q * T)
    (B' : ∀ {T : ℝ}, (∀ z ∈ upperHalf, 1 ≤ ε * ‖z‖ * (2 * ρ) → ε * ‖z‖ * ρ ≤ 1 → ‖V' z‖ ≤ T) →
      ∀ z ∈ upperHalf, ‖z‖ ≤ (√ε)⁻¹ → ‖V' z‖ ≤ q * T)
    (hm : ∀ x ∈ upperHalf, x ≠ 0 → ε * ‖x‖ * ρ ≤ 1 →
      ‖V x - V' (invert (ε * x)) + m‖ ≤ 2 * κ) {z : ℂ} (hz : z ∈ upperHalf)
    (hzε : ‖z‖ ≤ (√ε)⁻¹) : ‖V z‖ ≤ 16 * q * κ ∧ ‖V' z‖ ≤ 16 * q * κ := by
  have hs : 0 < √ε := Real.sqrt_pos.2 hε
  have hsq : √ε * √ε = ε := Real.mul_self_sqrt hε.le
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hA {V : ℂ → Vec} (hV : ContinuousOn V upperHalf) : ∃ a ∈ upperHalf, 1 ≤ ε * ‖a‖ * (2 * ρ) ∧
      ε * ‖a‖ * ρ ≤ 1 ∧ ∀ z ∈ upperHalf, 1 ≤ ε * ‖z‖ * (2 * ρ) → ε * ‖z‖ * ρ ≤ 1 →
        ‖V z‖ ≤ ‖V a‖ := by
    have h6 : IsCompact (upperHalf ∩ (Metric.closedBall (0 : ℂ) (ε * ρ)⁻¹ ∩
        {z | 1 ≤ ε * ‖z‖ * (2 * ρ)})) :=
      ((isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const (by fun_prop))).inter_left ScaledHalfPlane.isClosed_upperHalf
    have h7 {z : ℂ} : z ∈ Metric.closedBall (0 : ℂ) (ε * ρ)⁻¹ ↔ ε * ‖z‖ * ρ ≤ 1 := by
      rw [mem_closedBall_zero_iff, ← one_div, le_div_iff₀ (by positivity)]
      ring_nf
    have h8 : ‖(((ε * ρ)⁻¹ : ℝ) : ℂ)‖ = (ε * ρ)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    obtain ⟨a, ⟨ha, ha1, ha2⟩, h9⟩ := h6.exists_isMaxOn
      ⟨((ε * ρ)⁻¹ : ℝ), by simp [upperHalf], mem_closedBall_zero_iff.2 h8.le, by
        rw [mem_ofPred_eq, h8]
        field_simp
        norm_num⟩ (hV.norm.mono inter_subset_left)
    exact ⟨a, ha, ha2, h7.1 ha1, fun z hz h1 h2 => h9 ⟨hz, h7.2 h2, h1⟩⟩
  obtain ⟨a, ha, ha1, ha2, hT⟩ := hA hV
  obtain ⟨b, hb, hb1, hb2, hT'⟩ := hA hV'
  have htri {x y : ℂ} (h : ‖V x - V' y + m‖ ≤ 2 * κ) : ‖V x‖ ≤ ‖V' y‖ + ‖m‖ + 2 * κ ∧
      ‖V' y‖ ≤ ‖V x‖ + ‖m‖ + 2 * κ ∧ ‖m‖ ≤ ‖V x‖ + ‖V' y‖ + 2 * κ := by
    have h1 := norm_add_le (V' y - m) (V x - V' y + m)
    have h2 := norm_sub_le (V x + m) (V x - V' y + m)
    have h3 := norm_sub_le (V x - V' y + m) (V x - V' y)
    rw [show V' y - m + (V x - V' y + m) = V x by abel] at h1
    rw [show V x + m - (V x - V' y + m) = V' y by abel] at h2
    rw [show V x - V' y + m - (V x - V' y) = m by abel] at h3
    exact ⟨by linarith [norm_sub_le (V' y) m], by linarith [norm_add_le (V x) m],
      by linarith [norm_sub_le (V x) (V' y)]⟩
  -- the inversion exchanges the two sides of the neck
  have hturn {a : ℂ} (ha : a ∈ upperHalf) (ha1 : 1 ≤ ε * ‖a‖ * (2 * ρ)) : a ≠ 0 ∧
      invert (ε * a) ∈ upperHalf ∧ ‖invert (ε * a)‖ ≤ (√ε)⁻¹ := by
    have h1 : 1 ≤ √ε * ‖a‖ := by
      calc 1 ≤ √ε * ‖a‖ * (2 * ρ * √ε) := by
            linarith [congrArg (· * (‖a‖ * (2 * ρ))) hsq]
        _ ≤ √ε * ‖a‖ := mul_le_of_le_one_right (by positivity) hερ
    refine ⟨fun h => by simp [h] at h1; linarith, invert_mem_upperHalf ?_, ?_⟩
    · rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
      exact mul_nonneg hε.le ha
    · rw [norm_invert, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      refine inv_anti₀ hs ?_
      calc √ε ≤ √ε * (√ε * ‖a‖) := le_mul_of_one_le_right hs.le h1
        _ = ε * ‖a‖ := by rw [← mul_assoc, hsq]
  have hnear {x : ℂ} (hx : ‖x‖ ≤ (√ε)⁻¹) : ε * ‖x‖ * ρ ≤ 1 := by
    calc ε * ‖x‖ * ρ ≤ ε * (√ε)⁻¹ * ρ := by gcongr
      _ = √ε * ρ := by rw [mul_comm ε, (inv_mul_eq_iff_eq_mul₀ hs.ne').2 hsq.symm]
      _ ≤ 1 := by nlinarith
  have h1 : ‖V a‖ ≤ q * ‖V' b‖ + ‖m‖ + 2 * κ := by
    obtain ⟨h1, h2, h3⟩ := hturn ha ha1
    linarith [(htri (hm a ha h1 ha2)).1, B' hT' _ h2 h3]
  have h2 : ‖V' b‖ ≤ q * ‖V a‖ + ‖m‖ + 2 * κ := by
    obtain ⟨h1, h2, h3⟩ := hturn hb hb1
    have h4 := hm _ h2 (invert_ne_zero (mul_ne_zero hε0 h1)) (hnear h3)
    rw [show invert (ε * invert (ε * b)) = b by
      rw [invert, invert]
      field_simp] at h4
    linarith [(htri h4).2.1, B hT _ h2 h3]
  have h3 : ‖m‖ ≤ q * ‖V a‖ + q * ‖V' b‖ + 2 * κ := by
    set x : ℂ := ((√ε)⁻¹ : ℝ) * Complex.I
    have hx : ‖x‖ = (√ε)⁻¹ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hxu : x ∈ upperHalf := by
      rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      positivity
    have hx0 : x ≠ 0 := norm_pos_iff.1 (by rw [hx]; positivity)
    have h4 := hm x hxu hx0 (hnear hx.le)
    have h5 : (√ε)⁻¹ * ε * (√ε)⁻¹ = 1 := by
      rw [(inv_mul_eq_iff_eq_mul₀ hs.ne').2 hsq.symm, mul_inv_cancel₀ hs.ne']
    have h6 : (((√ε)⁻¹ : ℝ) : ℂ) * ε * ((√ε)⁻¹ : ℝ) = 1 := by exact_mod_cast h5
    rw [show invert (ε * x) = x from (div_eq_iff (mul_ne_zero hε0 hx0)).2 (by
      linear_combination (-Complex.I ^ 2) * h6 - Complex.I_sq)] at h4
    linarith [(htri h4).2.2, B hT x hxu hx.le, B' hT' x hxu hx.le]
  have h4 : q * ‖V a‖ ≤ 1 / 6 * ‖V a‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
  have h5 : q * ‖V' b‖ ≤ 1 / 6 * ‖V' b‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
  have h6 : ‖V a‖ + ‖V' b‖ ≤ 16 * κ := by linarith
  have h7 : q * (‖V a‖ + ‖V' b‖) ≤ q * (16 * κ) := mul_le_mul_of_nonneg_left h6 hq0
  constructor
  · nlinarith [B hT z hz hzε, norm_nonneg (V' b)]
  · nlinarith [B' hT' z hz hzε, norm_nonneg (V a)]

/-- **Solutions of the glued equation** are near solutions of the two equations, those on which the
equations that frame the operators have the same values. -/
theorem EndOperator.IsOpposite.eventually_isGluedFrom (h : C.IsOpposite C' R₀) (hC : C.IsCap r)
    (hC' : C'.IsCap r) (hf : ∀ i, C'.forms i ∈ discForms fun _ : Fin 1 => (0 : ℝ))
    (hR : C'.IsStatic R) {η : ℝ} (hη : 0 < η) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ {u ξ ξ' : ℂ → Vec} {v κ : ℝ}, C.IsGluedSolution C' r R ε u v →
        ξ ∈ halfPlaneSolutions C.frame C.potential r →
        ξ' ∈ halfPlaneSolutions C'.frame C'.potential r →
        (∀ i, C.forms i (fun z => u (ε * z)) = C.forms i ξ) →
        (∀ i, C'.forms i (fun z => u (invert z)) + v * C'.forms i (neckVariation r R) =
          C'.forms i ξ') →
        (∀ z ∈ upperHalf, ‖ξ z‖ ≤ κ) → (∀ z ∈ upperHalf, ‖ξ' z‖ ≤ κ) →
          IsGluedFrom r R ε (η * κ) ξ ξ' u v := by
  have hR₀ := h.isStatic.1
  have hR0 := hR.1
  set ρ := 4 * (R₀ + R) with hρdef
  have hρ : 0 < ρ := by positivity
  set q := min (1 / 6) (η / 16)
  have hq : 0 < q := by positivity
  have h0 : Tendsto (fun ε : ℝ => 2 * ρ * √ε) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h0.eventually_le_const one_pos,
    hC.eventually_norm_sub_le hρ hq, hC'.eventually_norm_sub_le hρ hq]
    with ε hε hερ B B' u ξ ξ' v κ hu hξ hξ' hy hy' hκ hκ'
  replace hε : 0 < ε := hε
  have hs : 0 < √ε := Real.sqrt_pos.2 hε
  have hsq : √ε * √ε = ε := Real.mul_self_sqrt hε.le
  have hεR : 2 * √ε * R₀ ≤ 1 := by nlinarith
  obtain ⟨g, hg, hg0, hgu⟩ := hu.exists_turned
  have hε' {z : ℂ} (hz : z ∈ upperHalf) : (ε * z : ℂ) ∈ upperHalf := by
    rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
    exact mul_nonneg hε.le hz
  have hle {t : ℝ} (ht0 : 0 ≤ t) (ht : ε * t * ρ ≤ 1) : ε * t * R₀ ≤ 1 / 4 ∧ ε * t * R ≤ 1 / 4 := by
    have : ε * t * ρ = 4 * (ε * t * R₀) + 4 * (ε * t * R) := by
      rw [hρdef]
      ring
    constructor <;> linarith [mul_nonneg (mul_nonneg hε.le ht0) hR₀.le,
      mul_nonneg (mul_nonneg hε.le ht0) hR0.le]
  have hus : ContDiffOn ℝ ∞ (fun z : ℂ => u (ε * z)) upperHalf :=
    hu.contDiffOn.comp (by fun_prop) fun z hz => hε' hz
  have hgs : ContDiffOn ℝ ∞ (g + v • neckVariation r R) upperHalf :=
    hg.add ((contDiff_neckVariation hR.1).contDiffOn.const_smul v)
  have key := @norm_le_of_neck ε ρ q κ (fun z => u (ε * z) - ξ z)
    (fun z => (g + v • neckVariation r R) z - ξ' z) (v • r) hε hρ hερ hq.le (min_le_left _ _)
    (hus.sub (contDiffOn_of_mem_halfPlaneSolutions hξ)).continuousOn
    (hgs.sub (contDiffOn_of_mem_halfPlaneSolutions hξ')).continuousOn
    (B hus (fun s hs => h.mem_range_scaled hε hεR hu (by linarith [(hle (abs_nonneg s) hs).1]))
      (fun z hz h1 => h.operator_scaled hε hεR hC' hR hu hz
        (by linarith [(hle (norm_nonneg z) h1).1])
        (by linarith [(hle (norm_nonneg z) h1).2])) hξ hy)
    (B' hgs (fun s hs => h.mem_range_turned hε hεR hC' hR hu hg0 hgu
        (by linarith [(hle (abs_nonneg s) hs).1]))
      (fun z hz h1 => h.operator_turned hε hεR hC'.isFramed.2.2.1 hR0 hu hg hgu hz
        (by linarith [(hle (norm_nonneg z) h1).1])) hξ' (fun i => ?_)) (fun x hx hx0 hx1 => ?_)
  · have h1 : 16 * q * κ ≤ η * κ := by
      have : 16 * q ≤ η := by linarith [min_le_right (1 / 6) (η / 16)]
      exact mul_le_mul_of_nonneg_right this ((norm_nonneg _).trans (hκ 0 (by simp [upperHalf])))
    refine ⟨fun z hz hzε => ?_, fun z hz hzε => ?_⟩
    · have h2 := (key (z := z / ε) (by
        rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im]
        exact div_nonneg hz hε.le) (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, div_le_iff₀ hε,
          (inv_mul_eq_iff_eq_mul₀ hs.ne').2 hsq.symm]
        exact hzε)).1
      simp only [mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 hε.ne')] at h2
      exact h2.trans h1
    · have h0 : z ≠ 0 := norm_pos_iff.1 (hs.trans_le hzε)
      have h2 := (key (invert_mem_upperHalf hz) (by
        rw [norm_invert]
        exact inv_anti₀ hs hzε)).2
      simp only [Pi.add_apply, Pi.smul_apply, hgu _ (invert_mem_upperHalf hz) (invert_ne_zero h0),
        invert_invert h0] at h2
      exact h2.trans h1
  · have hl : IsLinearMap ℝ (C'.forms i) := isLinearMap_discForm (hf i)
    rw [← hy', hl.map_add, hl.map_smul, smul_eq_mul]
    obtain ⟨l, hl, hlC⟩ := exists_finsupp_eq (hf i)
    rw [hlC]
    refine congrArg (· + _) (Finsupp.sum_congr fun z hz => congrArg _ ?_)
    exact hgu z (hl z hz).1 fun h0 => by simpa [h0] using (hl z hz).2 0
  · have h0 : (ε * x : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hε.ne') hx0
    have h1 := invert_mem_upperHalf (hε' hx)
    have h2 : 2 * R ≤ ‖invert (ε * x)‖ := by
      rw [norm_invert, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, ← one_div,
        le_div_iff₀ (mul_pos hε (norm_pos_iff.2 hx0))]
      linarith [(hle (norm_nonneg x) hx1).2]
    rw [Pi.add_apply, Pi.smul_apply, neckVariation_of_ge hR0 h2, hgu _ h1 (invert_ne_zero h0),
      invert_invert h0, show u (ε * x) - ξ x - (u (ε * x) + v • r - ξ' (invert (ε * x))) + v • r =
        ξ' (invert (ε * x)) - ξ x by abel]
    linarith [norm_sub_le (ξ' (invert (ε * x))) (ξ x), hκ x hx, hκ' _ h1]

end KnotContact

end
