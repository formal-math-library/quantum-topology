/-
Components of the spinors of pairs, turned by the phases of an atlas.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.EnergyLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.AtlasFunctions

/-!
# Components of spinors

The component of the spinor of a pair in one direction, turned by a phase of an atlas, is
continuous, and gauge transformations multiply it by a constant.  So the components at two points of
pairs that converge up to gauge transformations converge up to one common phase.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.phaseComponent`: the component.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.phaseComponent_gaugeField`: gauge transformations.
* `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_character_mul_phaseComponent`,
  `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_phaseComponent_mul`,
  `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_integral_norm_sq_spinor`: the components and the
  norms of the spinors of pairs that converge up to gauge transformations.
-/

open scoped ComplexConjugate ContDiff ENNReal Manifold NNReal Quaternion RealInnerProductSpace
  Topology
open Filter MeasureTheory Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

variable (D) in
/-- The component of the spinor at the point `y` in the direction of `ψ`, turned by the phase of the
set `k` of an atlas. Gauge transformations multiply it by a constant. -/
def phaseComponent (P : PhaseAtlas D.frame) (k : Fin P.card) (ψ : ℍ[ℝ])
    (c : MonopoleFloer.Field D.Slice) (y : D.Slice) : ℂ :=
  P.factor k c.1 y * spinorInner (direction D.isLocalFrameOn D.field y) (c.2 y) ψ

variable (P : PhaseAtlas D.frame) (k : Fin P.card) (ψ : ℍ[ℝ])

variable {P k} in
/-- **Gauge transformations** multiply the components by the character. -/
theorem phaseComponent_gaugeField {c : MonopoleFloer.Field D.Slice} (hc : IsSmoothField c)
    {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) {y : D.Slice} (hy : P.weight k y ≠ 0) :
    D.phaseComponent P k ψ (gaugeField D.isLocalFrameOn D.field g c) y =
      P.character g * D.phaseComponent P k ψ c y := by
  have h1 := (isBasepointFactor_inv_factor P hy).apply_gaugeField hc hg
  have h2 (a : D.Slice → Fin 3 → ℝ) : P.factor k a y ≠ 0 := Complex.exp_ne_zero _
  rw [inv_mul_eq_iff_eq_mul₀ (h2 _), ← mul_assoc, eq_mul_inv_iff_mul_eq₀ (h2 _)] at h1
  change _ * spinorInner _ (spinorSMul _ (g y) (c.2 y)) ψ = _
  rw [spinorInner_spinorSMul (direction_sq_add_sq_add_sq D.isLocalFrameOn D.field
    (D.field_ne_zero y)), ← mul_assoc, ← h1, mul_assoc, phaseComponent]

/-- The components are inner products. -/
theorem phaseComponent_eq (c : MonopoleFloer.Field D.Slice) (y : D.Slice) :
    D.phaseComponent P k ψ c y = ⟨⟪ψ, spinorSMul (direction D.isLocalFrameOn D.field y)
      (P.factor k c.1 y) (c.2 y)⟫, ⟪spinorSMul (direction D.isLocalFrameOn D.field y) Complex.I ψ,
        spinorSMul (direction D.isLocalFrameOn D.field y) (P.factor k c.1 y) (c.2 y)⟫⟩ := by
  rw [phaseComponent, ← spinorInner_spinorSMul (direction_sq_add_sq_add_sq D.isLocalFrameOn D.field
    (D.field_ne_zero y))]
  exact Complex.ext (real_inner_comm ψ _) (real_inner_comm (spinorSMul _ Complex.I ψ) _)

/-- The components are continuous along smooth families. -/
theorem continuous_phaseComponent {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) :
    Continuous fun q : ℝ × D.Slice => D.phaseComponent P k ψ (z q.1) q.2 := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have h1 := (P.isSmoothFunctionFamily_spinorSMul D.isLocalFrameOn hn k (a := fun t => (z t).1) hz.1
    (Φ := fun t => (z t).2) hz.2).continuous
  have h2 : Continuous fun y => spinorSMul (direction D.isLocalFrameOn D.field y) Complex.I ψ :=
    PhaseAtlas.continuous_spinorSMul (he := D.isLocalFrameOn)
      ⟨D.contMDiff_field, D.field_ne_zero⟩ continuous_const Complex.I
  simp only [phaseComponent_eq]
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.inner h1).prodMk ((h2.comp continuous_snd).inner h1))

/-- The components are continuous functions of the point. -/
theorem continuous_phaseComponent_apply {c : MonopoleFloer.Field D.Slice} (hc : IsSmoothField c) :
    Continuous (D.phaseComponent P k ψ c) :=
  (continuous_phaseComponent P k ψ (z := fun _ => c) ⟨isSmoothFunctionFamily_const hc.1,
    isSmoothFunctionFamily_const hc.2⟩).comp (.prodMk_right (0 : ℝ))

/-- The phases are bounded by the supremum of the form. -/
private theorem exists_norm_phase_le : ∃ C : ℝ≥0, ∀ a : D.Slice → Fin 3 → ℝ,
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → ∀ {r : ℝ}, (∀ y, ‖a y‖ ≤ r) → ∀ y,
      ‖P.phase k a y‖ ≤ C * r := by
  have : IsFiniteMeasure (frameVolume D.frame) := isFiniteMeasure_frameVolume D.isLocalFrameOn
  obtain ⟨C, hC⟩ := (P.isSmoothing_phase k).exists_pow_le D.isLocalFrameOn
  set V := (frameVolume D.frame univ).toNNReal
  have hV : frameVolume D.frame univ = V := (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm
  refine ⟨1 + C * V, fun a ha r hr y => ?_⟩
  lift r to ℝ≥0 using (norm_nonneg _).trans (hr y)
  have h1 : ‖P.phase k a y‖ₑ ^ 4 ≤ ((1 + C * V) * r : ℝ≥0) ^ 4 := by
    calc _ ≤ C * ∫⁻ _, (r : ℝ≥0∞) ^ 4 ∂frameVolume D.frame :=
          ((hC a ha).1 y).trans (by gcongr with x; exact enorm_le_coe.2 (hr x))
      _ = (C * V * r ^ 4 : ℝ≥0) := by
          rw [lintegral_const, hV]
          push_cast
          ring
      _ ≤ _ := by
          rw [← ENNReal.coe_pow, ENNReal.coe_le_coe, mul_pow]
          gcongr
          exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by simp) (by simp))
  exact enorm_le_coe.1 ((ENNReal.pow_le_pow_left_iff (by simp)).1 h1)

/-- The components of pairs that converge uniformly. -/
private theorem tendsto_phaseComponent {c : ℕ → MonopoleFloer.Field D.Slice}
    {c₀ : MonopoleFloer.Field D.Slice} (hc : ∀ n, IsSmoothField (c n)) (hc₀ : IsSmoothField c₀)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ n y, ‖(c n - c₀).1 y‖ ≤ b n ∧ ‖(c n - c₀).2 y‖ ≤ b n) {y : ℕ → D.Slice} {y₀ : D.Slice}
    (hy : Tendsto y atTop (𝓝 y₀)) : Tendsto (fun n => D.phaseComponent P k ψ (c n) (y n)) atTop
      (𝓝 (D.phaseComponent P k ψ c₀ y₀)) := by
  obtain ⟨C, hC⟩ := exists_norm_phase_le P k
  have h1 : Tendsto (fun n => (c n).2 (y n)) atTop (𝓝 (c₀.2 y₀)) := by
    simpa using (squeeze_zero_norm (fun n => (h n (y n)).2) hb).add
      ((hc₀.2.continuous.tendsto y₀).comp hy)
  have h2 : Tendsto (fun n => P.phase k (c n).1 (y n)) atTop (𝓝 (P.phase k c₀.1 y₀)) := by
    have hP := P.isSmoothing_phase k
    have h3 (n : ℕ) := hC _ ((hc n).1.sub hc₀.1) (fun y => (h n y).1) (y n)
    refine (zero_add (P.phase k c₀.1 y₀) ▸
      (squeeze_zero_norm h3 (by simpa using hb.const_mul (C : ℝ))).add
        (((hP.contMDiff D.isLocalFrameOn hc₀.1).continuous.tendsto y₀).comp hy)).congr fun n => ?_
    exact (congrArg (· + _) (congrFun (hP.map_sub D.isLocalFrameOn (hc n).1 hc₀.1) (y n))).trans
      (sub_add_cancel _ _)
  have h3 : Continuous fun y => spinorSMul (direction D.isLocalFrameOn D.field y) Complex.I ψ :=
    PhaseAtlas.continuous_spinorSMul (he := D.isLocalFrameOn)
      ⟨D.contMDiff_field, D.field_ne_zero⟩ continuous_const Complex.I
  have h4 : Continuous fun s : ℝ => Complex.exp ((s / 2 : ℝ) * Complex.I) := by fun_prop
  exact ((h4.tendsto _).comp h2).mul ((Complex.equivRealProdCLM.symm.continuous.tendsto _).comp
    ((h1.inner tendsto_const_nhds).prodMk_nhds (h1.inner ((h3.tendsto y₀).comp hy))))

section Limits

variable {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} {v : ℝ → MonopoleFloer.Field D.Slice}
  {g : ℕ → D.Slice → ℂ} (hz : ∀ n, IsSmoothFamily (z n)) (hv : IsSmoothFamily v)
  (hg : ∀ n, g n ∈ gaugeGroup D.Slice)
  (h : TendsToPath D.frame univ (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z n t)) v)
include hz hv hg h

/-- The pairs at the time zero converge uniformly. -/
private theorem exists_tendsto_norm_le : ∃ (c : ℕ → MonopoleFloer.Field D.Slice) (b : ℕ → ℝ),
    (∀ n, c n = gaugeField D.isLocalFrameOn D.field (g n) (z n 0) ∧ IsSmoothField (c n)) ∧
      Tendsto b atTop (𝓝 0) ∧ ∀ n y, ‖(c n - v 0).1 y‖ ≤ b n ∧ ‖(c n - v 0).2 y‖ ≤ b n := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have hc (n : ℕ) := isSmoothField_gaugeField hn (hg n) (isSmoothField_slice (hz n) 0)
  have h1 : TendsToPath D.frame univ
      (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z n ((0 : ℕ → ℝ) n + t))) v := by
    simpa using h
  have h2 := h1.tendsto_fieldNorm_gaugeField D.isLocalFrameOn D.contMDiff_field D.field_ne_zero hg
    hz hv (mem_univ 0) (mem_univ 1) (by simp) (left_mem_Icc.2 zero_le_one) 2
  obtain ⟨C, -, h3⟩ := exists_norm_le_fieldNorm D.isLocalFrameOn
  exact ⟨_, _, fun n => ⟨rfl, hc n⟩, by simpa using h2.const_mul C, fun n y =>
    h3 _ ⟨(hc n).1.sub (isSmoothField_slice hv 0).1, (hc n).2.sub (isSmoothField_slice hv 0).2⟩ y⟩

/-- **The values of spinors converge**, up to the characters of the gauge transformations. -/
theorem tendsto_character_mul_phaseComponent (P : PhaseAtlas D.frame) {k : Fin P.card} (ψ : ℍ[ℝ])
    {y : ℕ → D.Slice} {y₀ : D.Slice} (hy : Tendsto y atTop (𝓝 y₀)) (hk : P.weight k y₀ ≠ 0) :
    Tendsto (fun n => P.character (g n) * D.phaseComponent P k ψ (z n 0) (y n)) atTop
      (𝓝 (D.phaseComponent P k ψ (v 0) y₀)) := by
  obtain ⟨c, b, hc, hb, h1⟩ := exists_tendsto_norm_le hz hv hg h
  refine (tendsto_phaseComponent P k ψ (fun n => (hc n).2) (isSmoothField_slice hv 0) hb h1
    hy).congr' ?_
  filter_upwards [hy.eventually ((P.contMDiff_weight k).continuous.continuousAt.eventually_ne hk)]
    with n hn
  rw [(hc n).1, phaseComponent_gaugeField ψ (isSmoothField_slice (hz n) 0) (hg n) hn]

/-- Products of the values of spinors converge. -/
theorem tendsto_phaseComponent_mul (P : PhaseAtlas D.frame) {k k₁ : Fin P.card} (ψ ψ₁ : ℍ[ℝ])
    {y : ℕ → D.Slice} {y₀ y₁ : D.Slice} (hy : Tendsto y atTop (𝓝 y₀)) (hk : P.weight k y₀ ≠ 0)
    (hk₁ : P.weight k₁ y₁ ≠ 0) :
    Tendsto (fun n => D.phaseComponent P k ψ (z n 0) (y n) *
      conj (D.phaseComponent P k₁ ψ₁ (z n 0) y₁)) atTop
        (𝓝 (D.phaseComponent P k ψ (v 0) y₀ * conj (D.phaseComponent P k₁ ψ₁ (v 0) y₁))) := by
  refine ((tendsto_character_mul_phaseComponent hz hv hg h P ψ hy hk).mul
    ((Complex.continuous_conj.tendsto _).comp (tendsto_character_mul_phaseComponent hz hv hg h P ψ₁
      (y := fun _ => y₁) tendsto_const_nhds hk₁))).congr fun n => ?_
  have h3 : P.character (g n) * conj (P.character (g n)) = 1 := by
    rw [Complex.mul_conj', P.norm_character (hg n)]
    norm_num
  rw [Function.comp_apply, map_mul, mul_mul_mul_comm, h3, one_mul]

/-- The norms of the spinors converge. -/
theorem tendsto_integral_norm_sq_spinor :
    Tendsto (fun n => ∫ y, ‖(z n 0).2 y‖ ^ 2 ∂frameVolume D.frame) atTop
      (𝓝 (∫ y, ‖(v 0).2 y‖ ^ 2 ∂frameVolume D.frame)) := by
  have : IsFiniteMeasure (frameVolume D.frame) := isFiniteMeasure_frameVolume D.isLocalFrameOn
  obtain ⟨c, b, hc, hb, h1⟩ := exists_tendsto_norm_le hz hv hg h
  have h2 (n : ℕ) (y : D.Slice) : ‖(c n).2 y‖ = ‖(z n 0).2 y‖ := by
    rw [(hc n).1]
    exact norm_spinorSMul
      (direction_sq_add_sq_add_sq D.isLocalFrameOn D.field (D.field_ne_zero y)) ((hg n).2 y) _
  simp only [← h2]
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (isSmoothField_slice hv 0).2.continuous.continuousOn
  refine tendsto_integral_filter_of_norm_le_const
    (.of_forall fun n => ((hc n).2.2.continuous.norm.pow 2).aestronglyMeasurable)
    ⟨(1 + B) ^ 2, ?_⟩ (ae_of_all _ fun y => (tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h1 n y).2) hb)).norm.pow 2)
  filter_upwards [hb.eventually_le_const one_pos] with n hn
  refine ae_of_all _ fun y => ?_
  rw [norm_pow, norm_norm, ← sub_add_cancel ((c n).2 y) ((v 0).2 y)]
  gcongr
  exact norm_add_le_of_le ((h1 n y).2.trans hn) (hB y (mem_univ y))

end Limits

end FurtherProofs.MonopoleKnot.SliceDatum
