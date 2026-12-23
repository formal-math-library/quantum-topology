/-
The class of a connection is determined by its limits and its charge.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.PowerZero
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Close

/-!
# Classes of connections and the charge

Let two connections of finite energy on a connected four-manifold have the same limits: a twisted
function `u` with values in the unit quaternions, defined far out, brings them together there.  The
function extends to the manifold with at most one orbit of zeros, and if there are zeros, the
charges are different.  So connections with the same limits and the same charge are in one class.

## Main results

* `FurtherProofs.PropertyP.exists_isTwisted_eq_of_lt`: twisted functions defined far out.
* `FurtherProofs.PropertyP.exists_mem_gaugeGroup_eq_of_charge_eq`: if the charges are equal, `u`
  extends from far out to a gauge transformation.
* `FurtherProofs.PropertyP.inClass_of_charge_eq`: the classes are given by the limits and the
  charge.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Module Metric

noncomputable section

namespace FurtherProofs.PropertyP

/-- Bounded functions in `L²` are in `L⁴`. -/
theorem memLp_four_of_norm_le {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {f : X → V} (hf : MemLp f 2 μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    MemLp f 4 μ := by
  have h1 : MemLp (fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal) 2 μ := by
    refine (hf.norm.const_mul C).of_le (hf.1.norm.aemeasurable.pow_const _).aestronglyMeasurable
      (hC.mono fun x hx => ?_)
    have h2 := norm_nonneg (f x)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, norm_norm, norm_mul, norm_norm, sq]
    exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self C)) h2
  have h2 : (4 / 2 : ℝ≥0∞) = 2 := by
    rw [eq_comm, ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top]
    norm_num
  refine (memLp_norm_rpow_iff hf.1 two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rwa [h2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {G : Type*} [Group G] [MulAction G M] [Finite G] {q : G → ℍ[ℝ]}
  {A B : Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [Finite G] in
/-- **A twisted function which is defined far out** is there equal to one on the manifold. -/
theorem exists_isTwisted_eq_of_lt (ht : IsTwist e q) (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {u : M → ℍ[ℝ]} {R : ℝ}
    (hu : ∀ x, R < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ∀ g : G, u (g • x) * q g = q g * u x) :
    ∃ v : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v ∧ IsTwisted q v ∧ ∀ x, R + 2 < τ x → v x = u x := by
  let s : M → ℝ := fun x => Real.smoothTransition (τ x - R - 1)
  have hs0 : ∀ x, τ x < R + 1 → s x • u x = 0 := fun x hx => by
    rw [show s x = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  refine ⟨fun x => s x • u x, fun x => ?_, fun g x => ?_, fun x hx => ?_⟩
  · by_cases hx : R < τ x
    · exact ((Real.smoothTransition.contDiff.contMDiff.comp
        ((hτ.sub contMDiff_const).sub contMDiff_const)) x).smul (hu x hx).1
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hτ.continuous continuous_const).mem_nhds
        (show τ x < R + 1 by linarith)] with y hy using hs0 y hy
  · dsimp only
    by_cases hx : R < τ x
    · rw [(eq_mul_inv_iff_mul_eq₀ (ht.ne_zero g)).2 ((hu x hx).2 g), mul_smul_comm, smul_mul_assoc]
      simp only [s, hτG]
    · rw [hs0 x (by linarith), hs0 (g • x) (by rw [hτG]; linarith), mul_zero, zero_mul]
  · have h3 : s x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    dsimp only
    rw [h3, one_smul]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Transforms by functions which are equal far out. -/
private theorem toForm_gaugeTransform_sub_congr {L : Set M} (hL : IsCompact L) {z u : M → ℍ[ℝ]}
    (hz : ∀ x ∉ L, z x = u x) {x : M} (hx : x ∉ L) :
    toForm (gaugeTransform e z A - B) x = toForm (gaugeTransform e u A - B) x := by
  have h1 : z =ᶠ[𝓝 x] u := by
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with y hy using hz y hy
  ext i : 1
  simp only [toForm_apply, Pi.sub_apply, gaugeTransform_congr h1]

variable (ht : IsTwist e q) (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
  (hA : IsConnection I q A) (hB : IsConnection I q B)
  (hEA : Integrable (energyDensity he A) (frameVolume e))
  (hEB : Integrable (energyDensity he B) (frameVolume e)) {u : M → ℍ[ℝ]} {R : ℝ}
  (hu : ∀ x, R < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 ∧
    ∀ g : G, u (g • x) * q g = q g * u x)
  (h2 : MemLp (toForm (gaugeTransform e u A - B)) 2 ((frameVolume e).restrict {x | R < τ x}))
  (hb : ∃ C, ∀ x, R < τ x → ‖toForm (gaugeTransform e u A - B) x‖ ≤ C)
  (hc : charge he A = charge he B)
include ht hτ hτG hA hB hEA hEB hu h2 hb hc

/-- **Identifications of the limits extend** to gauge transformations if the charges are equal. -/
theorem exists_mem_gaugeGroup_eq_of_charge_eq :
    ∃ z ∈ gaugeGroup I q, ∃ L, IsCompact L ∧ ∀ x ∉ L, z x = u x := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, (gaugeGroup I q).one_mem, ∅, isCompact_empty, hM.elim⟩
  have hE : finrank ℝ E = 4 := (finrank_eq_card_basis (he.toBasisAt (mem_univ x₀))).trans (by simp)
  have : Nonempty M := ⟨x₀⟩
  obtain ⟨v₀, hv₀, hv₀t, hv₀u⟩ := exists_isTwisted_eq_of_lt ht hτ.contMDiff hτG fun x hx =>
    ⟨(hu x hx).1, (hu x hx).2.2⟩
  obtain ⟨w, j, n, hw, hwt, ⟨L₀, hL₀, hwL₀⟩, hj, h0, hwj, hw0⟩ :=
    ht.exists_isTwisted_eq_pow hE hv₀ hv₀t (hτ.isCompact_le (R + 2)) fun x hx h3 => by
      have hx' : R + 2 < τ x := not_le.1 hx
      have h4 := (hu x (by linarith)).2.1
      rw [← hv₀u x hx', h3, norm_zero] at h4
      exact zero_ne_one h4
  obtain ⟨L, hL, hLτ, hwu⟩ : ∃ L, IsCompact L ∧ (∀ x ∉ L, R < τ x) ∧ ∀ x ∉ L, w x = u x := by
    refine ⟨L₀ ∪ {x | τ x ≤ R + 2}, hL₀.union (hτ.isCompact_le _), fun x hx => ?_, fun x hx => ?_⟩
    · have : R + 2 < τ x := not_le.1 fun h3 => hx (Or.inr h3)
      linarith
    · rw [hwL₀ x fun h3 => hx (Or.inl h3), hv₀u x (not_le.1 fun h3 => hx (Or.inr h3))]
  have hwL : ∀ x ∉ L, ‖w x‖ = 1 := fun x hx => by rw [hwu x hx, (hu x (hLτ x hx)).2.1]
  have hmem : ∀ {p : ℝ≥0∞},
      MemLp (toForm (gaugeTransform e u A - B)) p ((frameVolume e).restrict {x | R < τ x}) →
        MemLp (toForm (gaugeTransform e w A - B)) p ((frameVolume e).restrict Lᶜ) := fun h3 =>
    (memLp_congr_ae (ae_restrict_of_forall_mem hL.measurableSet.compl fun x hx =>
      toForm_gaugeTransform_sub_congr hL hwu hx)).2
        (h3.mono_measure (Measure.restrict_mono hLτ le_rfl))
  obtain ⟨C, hC⟩ := hb
  have h4 : MemLp (toForm (gaugeTransform e u A - B)) 4 ((frameVolume e).restrict {x | R < τ x}) :=
    memLp_four_of_norm_le h2 (ae_restrict_of_forall_mem
      (isOpen_lt continuous_const hτ.contMDiff.continuous).measurableSet hC)
  have hn : n = 0 := by
    by_contra hn
    exact charge_ne_of_eq_pow he ht hτ (fun i => (hA i).1) (fun i => (hA i).2.1) (fun i => (hB i).1)
      (fun i => (hB i).2.1) hEA hEB hj h0 hn hw hwt hwj hw0 hL hwL
      (memLp_piLp_iff.1 (hmem h2)) (memLp_piLp_iff.1 (hmem h4)) hc
  subst hn
  have hw1 : ∀ x, w x ≠ 0 := fun x hx => by
    obtain ⟨g, hg⟩ := hw0 x hx
    have h3 := hwj _ (j.map_target h0)
    rw [← hg, hwt, hx, mul_zero, zero_mul, pow_zero] at h3
    exact zero_ne_one h3
  refine ⟨fun x => ‖w x‖⁻¹ • w x, ⟨fun x => (contMDiffOn_normalize hw).contMDiffAt
    ((isOpen_ne.preimage hw.continuous).mem_nhds (hw1 x)), fun x => norm_smul_inv_norm (hw1 x),
    fun g x => ?_⟩, L, hL, fun x hx => ?_⟩
  · dsimp only
    rw [hwt, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, inv_one, one_mul, mul_one,
      smul_mul_assoc, inv_mul_cancel_right₀ (ht.ne_zero g), mul_smul_comm]
  · dsimp only
    rw [hwL x hx, inv_one, one_smul, hwu x hx]

/-- **Connections with the same charge and the same limits are in one class.** -/
theorem inClass_of_charge_eq : InClass e q B A := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨z, hz, L₀, hL₀, hzu⟩ :=
    exists_mem_gaugeGroup_eq_of_charge_eq he ht hτ hτG hA hB hEA hEB hu h2 hb hc
  have hL := hL₀.union (hτ.isCompact_le R)
  set L := L₀ ∪ {x | τ x ≤ R}
  have hLτ : ∀ x ∉ L, R < τ x := fun x hx => not_le.1 fun h3 => hx (Or.inr h3)
  have hnear : ∀ x ∉ L,
      toForm (gaugeTransform e z A - B) x = toForm (gaugeTransform e u A - B) x := fun x hx =>
    toForm_gaugeTransform_sub_congr hL (fun y hy => hzu y fun h3 => hy (Or.inl h3)) hx
  have hcont := (hA.gaugeTransform ht he hz).continuous_toForm_sub hB
  obtain ⟨C, hC⟩ := hb
  obtain ⟨C', hC'⟩ := hL.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨z, hz, memLp_of_compl hcont hL (fun _ _ => rfl)
    ((memLp_congr_ae (ae_restrict_of_forall_mem hL.measurableSet.compl hnear)).2
      (h2.mono_measure (Measure.restrict_mono hLτ le_rfl))), max C C', fun x => ?_⟩
  by_cases hx : x ∈ L
  · exact (hC' x hx).trans (le_max_right _ _)
  · rw [hnear x hx]
    exact (hC x (hLτ x hx)).trans (le_max_left _ _)

end FurtherProofs.PropertyP
