/-
Connections with small curvature on the torus ends have bounded representatives.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndNear
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Bounded representatives

On the torus ends of a framed four-manifold a connection with small curvature has a transform, by a
gauge transformation of the whole manifold, which is near a flat model.  The model depends on the
connection, as its gauge may have a non-zero degree on the tori.

## Main results

* `FurtherProofs.PropertyP.IsFlatModel.exists_norm_le`: flat models are bounded.
* `FurtherProofs.PropertyP.IsTorusTime.exists_mem_gaugeGroup_near`: connections with small
  curvature on the ends.
* `FurtherProofs.PropertyP.IsTorusTime.exists_isFlatModel_exp`,
  `FurtherProofs.PropertyP.IsEndSystem.exists_isNear_isFlatModel`: connections of finite energy.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Gauge.CurvatureEstimates Gauge.RadialGauge

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G}

/-- **Flat models are bounded** on the ends. -/
theorem IsFlatModel.exists_norm_le [Finite κ] (h : IsTorusTime τ Φ) {σ : κ → Fin 3 ⊕ G → ℤˣ}
    {v : κ → Space 4 → ℍ[ℝ]} {B : Fin 4 → M → ℍ[ℝ]} (hB : IsFlatModel Φ he q σ v B) :
    ∃ C, ∀ i x, 1 ≤ τ x → ‖B i x‖ ≤ C := by
  have h1 : ∀ i, ∃ C, ∀ x, τ x = 1 → ‖B i x‖ ≤ C := fun i =>
    (h.isCompact_preimage isCompact_singleton
      (singleton_subset_iff.2 (mem_Ioi.2 one_pos))).exists_bound_of_continuousOn
        (hB.isConnection i).1.continuous.continuousOn
  choose C hC using h1
  refine ⟨∑ i, |C i|, fun i x hx => ?_⟩
  have h2 : C i ≤ ∑ i, |C i| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨k, y, hy, rfl⟩ := h.exists_coord_eq (x := x) (by linarith)
  set z := y + (1 - y 0) • basisVec 0 with hz
  have hz0 : z 0 = 1 := by simp [hz]
  have h3 : B i ((Φ k).coord y) = B i ((Φ k).coord z) := by
    rw [(Φ k).apply_coord_eq_sum (he := he) (A := B) (y := y) (by linarith),
      (Φ k).apply_coord_eq_sum (he := he) (A := B) (y := z) (by linarith)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h4 : (torusCoord (Φ k).length z).2 = (torusCoord (Φ k).length y).2 := by
      ext l
      simp [hz, torusCoord]
    have h5 : flatForm (v k) j z = flatForm (v k) j y := by
      have h6 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => (v k z)⁻¹) (x := y)
        ((1 - y 0) • basisVec 0)
      simp only [hB.add_time] at h6
      rw [flatForm, flatForm, hz, hB.add_time, h6]
    rw [h4, hB.form_eq k y j (by linarith), hB.form_eq k z j (by linarith), h5]
  rw [h3]
  exact (hC i _ (by rw [h.apply_coord k (by linarith), hz0])).trans h2

/-- A smooth function with values above `c` which is constant near `c` and the identity later. -/
theorem exists_time_change (c : ℝ) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, c < φ t) ∧
    (∀ t ≤ c + 1 / 2, φ t = c + 1 / 4) ∧ ∀ t, c + 3 / 4 ≤ t → φ t = t := by
  refine ⟨fun t => c + 1 / 4 + Real.smoothTransition (4 * (t - c) - 2) * (t - c - 1 / 4), ?_,
    fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact contDiff_const.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))
  · rcases le_total t (c + 1 / 2) with h | h
    · simp [Real.smoothTransition.zero_of_nonpos (show 4 * (t - c) - 2 ≤ 0 by linarith)]
    · have := mul_nonneg (Real.smoothTransition.nonneg (4 * (t - c) - 2))
        (show 0 ≤ t - c - 1 / 4 by linarith)
      dsimp only
      linarith
  · simp [Real.smoothTransition.zero_of_nonpos (show 4 * (t - c) - 2 ≤ 0 by linarith)]
  · dsimp only
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring

/-- **Bounded representatives.**  A connection with small curvature on the torus ends has a
transform near a flat model, by a gauge transformation of the whole manifold. -/
theorem IsTorusTime.exists_mem_gaugeGroup_near [BoundarylessManifold I M] [Finite κ]
    (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hq : HasNoInvariants q) : ∃ m > 0, ∃ C, ∀ (A : Fin 4 → M → ℍ[ℝ]) (c : ℝ) (ρ : ℝ → ℝ),
      IsConnection I q A → 0 < c →
      (∀ x, c < τ x → √(energyDensity he A x) ≤ m ∧ √(energyDensity he A x) ≤ ρ (τ x)) →
      ∃ σ v B, IsFlatModel Φ he q σ v B ∧ ∃ g ∈ gaugeGroup I q, (∀ x, τ x ≤ c → g x = 1) ∧
        ∀ x, c + 1 ≤ τ x → ∀ i, ‖gaugeTransform e g A i x - B i x‖ ≤ C * ρ (τ x) := by
  cases nonempty_fintype κ
  have hq0 : ∀ g, q g ≠ 0 := fun g => norm_ne_zero_iff.1 (by simp [ht.norm_eq_one g])
  choose m hm C hC using fun k => (Φ k).exists_isSignedGauge ht hq he
  obtain ⟨m', hm', hmk⟩ := Pi.exists_forall_pos_add_lt hm
  refine ⟨m', hm', 2 * ∑ k, |C k|, fun A c ρ hA hc hρ => ?_⟩
  have hτ : ∀ k, ∀ y ∈ slab (Ioi c), τ ((Φ k).coord y) = y 0 := fun k y hy =>
    h.apply_coord k (hc.trans hy)
  choose σ u hu hub using fun k => hC k A (Ioi c) hA isOpen_Ioi ordConnected_Ioi
    (Ioi_subset_Ioi hc.le) fun y hy => by
      have h1 := (hρ ((Φ k).coord y) (by rw [hτ k y hy]; exact hy)).1
      have h3 := hmk k
      linarith
  obtain ⟨φ, hφ, hφc, hφ1, hφ2⟩ := exists_time_change c
  set v : κ → Space 4 → ℍ[ℝ] := fun k y => u k (y + (c + 1 / 4 - y 0) • basisVec 0) with hv'
  have hv : ∀ k, (Φ k).IsSignedGauge q (σ k) univ (v k) := fun k =>
    (hu k).comp_time (φ := fun _ => c + 1 / 4) contDiff_const fun _ _ => by
      show c < c + 1 / 4
      linarith
  obtain ⟨B, hB⟩ := h.exists_isFlatModel ht he hv fun k y t => by
    simp only [hv']
    congr 1
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one]
    module
  have hu' : ∀ k, (Φ k).IsSignedGauge q (σ k) univ
      fun y => u k (y + (φ (y 0) - y 0) • basisVec 0) := fun k =>
    (hu k).comp_time hφ fun t _ => hφc t
  have hv1 : ∀ k y, ‖v k y‖ = 1 := fun k y => (hv k).norm_eq_one y (mem_univ _)
  have hvi : ∀ k, ContDiff ℝ ∞ fun y => (v k y)⁻¹ := fun k => contDiffOn_univ.1
    (contDiffOn_inv_of_norm_eq_one (hv k).contDiffOn (hv k).norm_eq_one)
  obtain ⟨g, hg1, hg2, hg3⟩ := h.exists_function he (J := fun _ => Ioi 0)
    (fun _ => ⟨isOpen_Ioi, subset_rfl⟩)
    (f := fun k y => u k (y + (φ (y 0) - y 0) • basisVec 0) * (v k y)⁻¹)
    (fun k => ((hu' k).contDiffOn.mono fun _ _ => mem_univ _).mul (hvi k).contDiffOn)
    (fun k => ((hu' k).mono (subset_univ _)).isTwistedOn ((hv k).mono (subset_univ _)) hq0)
    (F₀ := fun _ => 1) fun g x => by simp [hq0 g]
  -- the function is one up to the time `c + 1 / 2`
  have hg4 : ∀ x, τ x < c + 1 / 2 → g x = 1 := fun x hx => by
    by_cases hx0 : ∀ k, x ∉ (Φ k).coord '' slab (Ioi 0)
    · exact hg3 x hx0
    · push Not at hx0
      obtain ⟨k, y, hy, rfl⟩ := hx0
      have h1 : τ ((Φ k).coord y) = y 0 := h.apply_coord k hy
      rw [(hg2 k y hy).1, hφ1 _ (h1 ▸ hx.le)]
      exact mul_inv_cancel₀ (norm_ne_zero_iff.1 ((hv1 k y).trans_ne one_ne_zero))
  refine ⟨σ, v, B, hB, g, ⟨fun x => ?_, fun x => ?_, fun a x => ?_⟩,
    fun x hx => hg4 x (by linarith), fun x hx => ?_⟩
  · rcases lt_or_ge (τ x) (c + 1 / 2) with hx | hx
    · exact contMDiffAt_const.congr_of_eventuallyEq
        ((h.contMDiff.continuous.continuousAt.eventually_lt_const hx).mono hg4)
    · obtain ⟨k, y, hy, rfl⟩ := h.exists_coord_eq (x := x) (by linarith)
      exact (hg2 k y (show 0 < y 0 by linarith)).2
  · rcases lt_or_ge (τ x) (c + 1 / 2) with hx | hx
    · rw [hg4 x hx, norm_one]
    · obtain ⟨k, y, hy, rfl⟩ := h.exists_coord_eq (x := x) (by linarith)
      rw [(hg2 k y (show 0 < y 0 by linarith)).1, norm_mul, norm_inv, hv1,
        (hu' k).norm_eq_one y (mem_univ _), inv_one, mul_one]
  · rw [hg1 a x, inv_mul_cancel_right₀ (hq0 a)]
  · obtain ⟨k, y, hy, rfl⟩ := h.exists_coord_eq (x := x) (by linarith)
    have hy1 : c + 1 ≤ y 0 := hy ▸ hx
    have hyc : y ∈ slab (Ioi c) := show c < y 0 by linarith
    have hCk : C k ≤ ∑ k, |C k| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
    have hρz : ∀ z : Space 4, z 0 = y 0 → √(energyDensity he A ((Φ k).coord z)) ≤ ρ (y 0) :=
      fun z hz => by
        have h1 := hτ k z (show c < z 0 by linarith)
        have h2 := (hρ ((Φ k).coord z) (by linarith)).2
        rwa [h1, hz] at h2
    have hρ0 := (Real.sqrt_nonneg _).trans (hρz y rfl)
    rw [← hy]
    refine fun i => ((Φ k).norm_gaugeTransform_sub_le (he := he) (A := A) (u := u k) (v := v k)
      (by linarith) (hg2 k y (show 0 < y 0 by linarith)).2 ?_
      (fun i => hB.form_eq k y i (by linarith))
      (differentiableAt_of_contDiffOn (isOpen_slab isOpen_Ioi) (hu k).contDiffOn hyc)
      ((hvi k).differentiable (by simp) y) ((hu k).norm_eq_one y hyc) (hv1 k y)
      (c := (∑ k, |C k|) * ρ (y 0)) (fun i => ?_) i).trans_eq (by ring)
    · have h1 : slab (Ioi (c + 3 / 4)) ∈ 𝓝 y :=
        (isOpen_slab isOpen_Ioi).mem_nhds (show c + 3 / 4 < y 0 by linarith)
      filter_upwards [h1] with z hz
      have hz' : c + 3 / 4 < z 0 := hz
      rw [Function.comp_apply, (hg2 k z (show 0 < z 0 by linarith)).1, hφ2 _ hz'.le, sub_self,
        zero_smul, add_zero]
    · exact (hub k y hyc (ρ (y 0)) hρz i).trans (mul_le_mul_of_nonneg_right hCk hρ0)

section Near

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- Functions which decay exponentially on the ends are integrable. -/
theorem IsEndSystem.integrable_exp [Finite κ] (h : IsEndSystem τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => Real.exp (-r * τ x)) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hc : Continuous fun x => Real.exp (-r * τ x) :=
    Real.continuous_exp.comp (continuous_const.mul h.contMDiff.continuous)
  have h1 : ∀ k, IntegrableOn (fun x => Real.exp (-r * τ x)) (Φ k).region (frameVolume e) :=
    fun k => by
      refine ((Φ k).integrableOn_region_iff he hc.aestronglyMeasurable).2 ?_
      have h2 : IntegrableOn (fun p : ℝ × (Fin 3 → ℝ) => Real.exp (-r * p.1)) endCube := by
        rw [endCube, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        have h3 : IsFiniteMeasure (volume.restrict (univ.pi fun _ : Fin 3 => Ico (0 : ℝ) 1)) :=
          ⟨by simp [Real.volume_pi_Ico]⟩
        exact Integrable.comp_fst (exp_neg_integrableOn_Ioi 0 hr) _
      exact h2.congr_fun (fun p hp => by simp only [h.height k p.1 p.2 hp.1]) measurableSet_endCube
  rw [← integrableOn_univ]
  refine (((hc.continuousOn.integrableOn_compact (h.isCompact_le 0))).union
    (integrableOn_finite_iUnion.2 h1)).mono_set fun x _ => ?_
  rcases le_or_gt (τ x) 0 with h2 | h2
  · exact Or.inl h2
  · obtain ⟨k, y, hy⟩ := h.exists_eq x h2
    exact Or.inr (mem_iUnion.2 ⟨k, (τ x, y), h2, hy⟩)

/-- **Connections of finite energy** which are anti-self-dual on the ends have a transform which
tends exponentially to a flat model. -/
theorem IsTorusTime.exists_isFlatModel_exp [BoundarylessManifold I M] [Finite κ]
    (h : IsTorusTime τ Φ) (ht : IsTwist e q) (hq : HasNoInvariants q) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : IsConnection I q A) (hint : Integrable (energyDensity he A) (frameVolume e))
    (hA0 : ∃ R, ∀ x, R ≤ τ x → ∀ i, selfDualCurvature he A i x = 0) :
    ∃ σ v B, IsFlatModel Φ he q σ v B ∧ ∃ g ∈ gaugeGroup I q, (∀ x, τ x ≤ 0 → g x = 1) ∧
      ∃ t₀ C r : ℝ, 0 < r ∧ ∀ x, t₀ ≤ τ x → ∀ i,
        ‖gaugeTransform e g A i x - B i x‖ ≤ C * Real.exp (-r * τ x) := by
  obtain ⟨m, hm, C, hC⟩ := h.exists_mem_gaugeGroup_near he ht hq
  obtain ⟨ε, hε, r, hr, C', hC'⟩ := h.exists_energyDensity_le_exp he ht hq hm
  obtain ⟨R, hR⟩ := hA0
  obtain ⟨T, hT⟩ := h.exists_energy_le hint hε
  set t₀ : ℝ := max 5 (max (R + 4) (T + 2))
  have h1 : 5 ≤ t₀ := le_max_left _ _
  have h2 : R + 4 ≤ t₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : T + 2 ≤ t₀ := (le_max_right _ _).trans (le_max_right _ _)
  have h4 := hC' A t₀ hA (by linarith) (fun x hx => hR x (by linarith))
    fun t ht => hT t (by linarith)
  obtain ⟨σ, v, B, hB, g, hg, hg1, hgB⟩ := hC A t₀ (fun t => C' * Real.exp (-r * (t - t₀))) hA
    (by linarith) fun x hx => h4 x hx.le
  refine ⟨σ, v, B, hB, g, hg, fun x hx => hg1 x (by linarith), t₀ + 1, C * C' * Real.exp (r * t₀),
    r, hr, fun x hx i => (hgB x hx i).trans_eq ?_⟩
  rw [mul_assoc (C * C'), ← Real.exp_add, mul_assoc]
  ring_nf

/-- **Solutions have bounded representatives.**  A connection of finite energy which is
anti-self-dual on the ends has a transform near a flat model. -/
theorem IsEndSystem.exists_isNear_isFlatModel [BoundarylessManifold I M] [Finite κ]
    (h : IsEndSystem τ Φ) (ht : IsTwist e q) (hq : HasNoInvariants q) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : IsConnection I q A) (hint : Integrable (energyDensity he A) (frameVolume e))
    (hA0 : ∃ R, ∀ x, R ≤ τ x → ∀ i, selfDualCurvature he A i x = 0) :
    ∃ σ v B, IsFlatModel Φ he q σ v B ∧
      ∃ g ∈ gaugeGroup I q, IsNear e (gaugeTransform e g A) B := by
  obtain ⟨σ, v, B, hB, g, hg, -, t₀, C, r, hr, hgB⟩ := h.exists_isFlatModel_exp ht hq hA hint hA0
  refine ⟨σ, v, B, hB, g, hg, ?_⟩
  have hc : Continuous (toForm (gaugeTransform e g A - B)) := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i =>
      (hA.gaugeTransform ht he hg i).1.continuous.sub (hB.isConnection i).1.continuous)
  have h5 : ∀ x, t₀ ≤ τ x → ‖toForm (gaugeTransform e g A - B) x‖ ≤
      2 * (C * Real.exp (-r * τ x)) := fun x hx => by
    have h6 := hgB x hx
    have h7 := (norm_nonneg _).trans (h6 0)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2, mul_pow]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h6 i) 2).trans_eq ?_
    norm_num
  refine ⟨(memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_, ?_⟩
  · have := isLocallyFiniteMeasure_frameVolume he
    rw [← integrableOn_univ]
    refine (((hc.norm.pow 2).continuousOn.integrableOn_compact (h.isCompact_le t₀)).union
      (t := {x | t₀ ≤ τ x}) ?_).mono_set fun x _ => le_total (τ x) t₀
    refine (((h.integrable_exp he (mul_pos two_pos hr)).const_mul
      ((2 * C) ^ 2)).integrableOn).mono'
        (hc.norm.pow 2).aestronglyMeasurable (ae_restrict_of_forall_mem
          (isClosed_le continuous_const h.contMDiff.continuous).measurableSet fun x hx => ?_)
    rw [Pi.pow_apply, norm_pow, norm_norm]
    refine (pow_le_pow_left₀ (norm_nonneg _) (h5 x hx) 2).trans_eq ?_
    rw [show -(2 * r) * τ x = -r * τ x + -r * τ x by ring, Real.exp_add]
    ring
  · obtain ⟨D, hD⟩ := (h.isCompact_le t₀).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max D (2 * (|C| * Real.exp (-r * t₀))), fun x => ?_⟩
    rcases le_total (τ x) t₀ with hx | hx
    · exact (hD x hx).trans (le_max_left _ _)
    · refine (h5 x hx).trans (le_trans ?_ (le_max_right _ _))
      have h6 : Real.exp (-r * τ x) ≤ Real.exp (-r * t₀) := Real.exp_le_exp.2 (by nlinarith)
      refine mul_le_mul_of_nonneg_left ?_ two_pos.le
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left h6 (abs_nonneg _))

end Near

end FurtherProofs.PropertyP
