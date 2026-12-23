/-
Higgs fields on the half space that are singular along its axis like a power of the distance.
-/
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceModel
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.ExtensionChange
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Singular Higgs fields on the half space

On the half space, with `R` the distance from the axis `x¹ = x² = y = 0`, the quaternionic one-form
`yᵃ Rᵇ i dx⁰` is a Higgs field.  The term of order zero of its operator `y L` is made of `y¹⁺ᵃ Rᵇ`.

## Main definitions

* `ComparisonTheorems.IteratedEdge.axisSet`: the axis, a closed subset of the boundary.
* `ComparisonTheorems.IteratedEdge.powerFields a b`: the fields.

## Main results

* `ComparisonTheorems.IteratedEdge.hasExtension_powerFields`: they are as regular in every chart as
  `y¹⁺ᵃ Rᵇ`.
* `ComparisonTheorems.IteratedEdge.scaledLinearization_powerFields`: a value of their operator.
-/

open Set Filter KapustinWitten HalfSpace
open scoped Manifold ContDiff Topology Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComparisonTheorems.IteratedEdge

/-- The distance `R` from the axis `x¹ = x² = y = 0`. -/
def radius (z : Coord) : ℝ :=
  √(z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)

/-- The distance from the axis is nonnegative. -/
theorem radius_nonneg (z : Coord) : 0 ≤ radius z :=
  Real.sqrt_nonneg _

/-- It is positive where `y > 0`. -/
theorem radius_pos {z : Coord} (hz : 0 < z 3) : 0 < radius z :=
  Real.sqrt_pos.2 (by positivity)

/-- The axis `x¹ = x² = y = 0` of the half space, a line in its boundary. -/
def axisSet : Set Half :=
  {x | coords chart x 1 = 0 ∧ coords chart x 2 = 0 ∧ coords chart x 3 = 0}

/-- It is closed. -/
theorem isClosed_axisSet : IsClosed axisSet := by
  have hc : Continuous fun x : Half => coords chart x :=
    reorder.symm.continuous.comp (𝓡∂ 4).continuous
  have h : ∀ μ : Fin 4, IsClosed {x : Half | coords chart x μ = 0} := fun μ =>
    isClosed_eq ((continuous_apply μ).comp hc) continuous_const
  exact (h 1).inter ((h 2).inter (h 3))

/-- Where `y > 0` the powers of `y` and `R` are smooth. -/
theorem contDiffOn_powers (a b : ℝ) :
    ContDiffOn ℝ ∞ (fun z : Coord => z 3 ^ a * radius z ^ b) {z | 0 < z 3} := fun z hz => by
  have h3 : ContDiffAt ℝ ∞ (fun z : Coord => z 3) z := (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt
  have hr : ContDiffAt ℝ ∞ radius z := ContDiffAt.sqrt (by fun_prop)
    (Real.sqrt_pos.1 (radius_pos hz)).ne'
  exact ((h3.rpow_const_of_ne (ne_of_gt hz)).mul
    (hr.rpow_const_of_ne (radius_pos hz).ne')).contDiffWithinAt

/-- Every quaternion lies in the Lie algebra of the group of the examples. -/
theorem mem_span_top (x : ℍ[ℝ]) :
    x ∈ Submodule.span ℝ (Gauge.lieAlgebra (⊤ : Submonoid ℍ[ℝ])) :=
  Submodule.subset_span fun _ => trivial

/-- The unit `i`. -/
def unitI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The unit `j`. -/
def unitJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- The fields with connection zero and the one-form `yᵃ Rᵇ i dx⁰`. -/
def powerFields (a b : ℝ) : Fields (bundle (⊤ : Submonoid ℍ[ℝ])) :=
  fields (fun z => (z 3 ^ a * radius z ^ b) • Pi.single 0 unitI)
    ((contDiffOn_powers a b).smul contDiffOn_const) fun _ _ => mem_span_top _

/-- In another chart `y A` and `y Φ` extend as regularly as `y¹⁺ᵃ Rᵇ` does on its points. -/
theorem hasExtension_powerFields {a b : ℝ} {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half) {k : ℕ∞ω} (hk : k ≤ ∞)
    (i : (bundle (⊤ : Submonoid ℍ[ℝ])).ι) {f : Coord → ℝ}
    (hf : ContDiffOn ℝ k f (domain chart ∩ param chart ⁻¹' φ.source))
    (he : ∀ z, 0 < z 3 → f z = z 3 * (z 3 ^ a * radius z ^ b)) :
    HasExtension (powerFields a b) φ i k id (domain φ) := by
  have h : HasExtension (powerFields a b) chart PUnit.unit k id
      (domain chart ∩ param chart ⁻¹' φ.source) :=
    ⟨0, fun z => f z • Pi.single 0 unitI, contDiffOn_const, hf.smul contDiffOn_const,
      fun z _ hz => by
        simp only [id_eq] at hz ⊢
        rw [powerFields, connectionIn_fields, higgsIn_fields hz, smul_zero, smul_smul, he z hz]
        exact ⟨rfl, rfl⟩⟩
  refine h.change (τ := coords chart ∘ param φ) hk hφ chart_mem_maximalAtlas (subset_univ _)
    (subset_univ _) contDiff_id (mapsTo_id _) ?_ fun z hz => ⟨mem_source_chart (param φ z), ?_, rfl⟩
  · exact (contDiffOn_coords_param hφ chart_mem_maximalAtlas).mono fun z hz =>
      ⟨hz, mem_source_chart (param φ z)⟩
  · refine ⟨coords_mem_domain (mem_source_chart (param φ z)), ?_⟩
    rw [mem_preimage, Function.comp_apply, param_coords (mem_source_chart (param φ z))]
    exact param_mem_source hz

/-- For `Rᵇ i dx⁰` they are smooth in the charts that miss the axis. -/
theorem hasExtension_powerFields_of_disjoint (b : ℝ)
    {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half) (hd : Disjoint φ.source axisSet)
    (i : (bundle (⊤ : Submonoid ℍ[ℝ])).ι) :
    HasExtension (powerFields 0 b) φ i ∞ id (domain φ) := by
  refine hasExtension_powerFields hφ le_rfl i (f := fun z => z 3 * radius z ^ b) (fun z hz => ?_)
    fun z hz => by simp
  have hr : radius z ≠ 0 := fun h => disjoint_left.1 hd hz.2 (by
    have h0 := (Real.sqrt_eq_zero (by positivity)).1 h
    show coords chart (param chart z) 1 = 0 ∧ coords chart (param chart z) 2 = 0 ∧
      coords chart (param chart z) 3 = 0
    rw [coords_param hz.1]
    exact ⟨by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)],
      by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)],
      by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]⟩)
  have hs : ContDiffAt ℝ ∞ radius z := ContDiffAt.sqrt (by fun_prop) fun h => hr (by
    rw [radius, h, Real.sqrt_zero])
  exact ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.mul
    (hs.rpow_const_of_ne hr)).contDiffWithinAt

/-- For `yⁿ i dx⁰` they are smooth in all charts. -/
theorem hasExtension_powerFields_nat (n : ℕ) {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half) (i : (bundle (⊤ : Submonoid ℍ[ℝ])).ι) :
    HasExtension (powerFields n 0) φ i ∞ id (domain φ) :=
  hasExtension_powerFields hφ le_rfl i (f := fun z => z 3 * z 3 ^ n)
    (ContDiff.contDiffOn (by fun_prop)) fun z _ => by simp

/-- For `y^{-1/2} i dx⁰` they are continuous in all charts. -/
theorem hasExtension_powerFields_sqrt {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half) (i : (bundle (⊤ : Submonoid ℍ[ℝ])).ι) :
    HasExtension (powerFields (-1 / 2) 0) φ i 0 id (domain φ) := by
  refine hasExtension_powerFields hφ (by simp) i (f := fun z => √(z 3))
    (contDiffOn_zero.2 (continuous_apply 3).sqrt.continuousOn) fun z hz => ?_
  rw [Real.rpow_zero, mul_one, Real.sqrt_eq_rpow]
  conv_rhs => rw [← Real.rpow_one (z 3), ← Real.rpow_mul hz.le, ← Real.rpow_add hz]
  norm_num

/-- For `R^{-1/2} i dx⁰` too. -/
theorem hasExtension_powerFields_radius {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half) (i : (bundle (⊤ : Submonoid ℍ[ℝ])).ι) :
    HasExtension (powerFields 0 (-1 / 2)) φ i 0 id (domain φ) := by
  refine hasExtension_powerFields hφ (by simp) i (f := fun z => z 3 * radius z ^ (-1 / 2 : ℝ))
    (contDiffOn_zero.2 fun z hz => ?_) fun z hz => by simp
  have hc : Continuous radius := by unfold radius; fun_prop
  by_cases hr : radius z = 0
  · have hle : ∀ w : Coord, |w 3| ≤ radius w := fun w => by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)])
    have h0 : z 3 = 0 := by simpa [hr] using hle z
    have hb : ∀ w : Coord, ‖w 3 * radius w ^ (-1 / 2 : ℝ)‖ ≤ √(radius w) := fun w => by
      rcases (radius_nonneg w).eq_or_lt with h | h
      · rw [← h, Real.zero_rpow (by norm_num)]; simp
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg h.le _)]
        refine (mul_le_mul_of_nonneg_right (hle w) (Real.rpow_nonneg h.le _)).trans_eq ?_
        rw [Real.sqrt_eq_rpow]
        conv_lhs => rw [← Real.rpow_one (radius w), ← Real.rpow_mul h.le, ← Real.rpow_add h]
        norm_num
    rw [ContinuousWithinAt, h0, zero_mul]
    exact (squeeze_zero_norm hb (hc.sqrt.tendsto' z 0 (by simp [hr]))).mono_left nhdsWithin_le_nhds
  · exact ((continuous_apply 3).continuousAt.mul
      (hc.continuousAt.rpow_const (Or.inl hr))).continuousWithinAt

/-- The pair `a = 0`, `ϕ = j dx⁰`. -/
def testPair : fieldValues (⊤ : Submonoid ℍ[ℝ]) :=
  ⟨(0, Pi.single 0 unitJ), fun _ => ⟨mem_span_top _, mem_span_top _⟩⟩

/-- The component along `k` of the gauge condition. -/
def gaugePart : equationValues (⊤ : Submonoid ℍ[ℝ]) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.1.2.2.imK
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- On this pair the component of `y L` is `-2 y¹⁺ᵃ Rᵇ`. -/
theorem scaledLinearization_powerFields (a b : ℝ) {z : Coord} (hz : 0 < z 3) :
    (scaledLinearization metric (powerFields a b) chart PUnit.unit (fun _ => testPair) z).2.2.imK =
      -2 * (z 3 * (z 3 ^ a * radius z ^ b)) := by
  have h1 : (unitI * unitJ).imK = 1 := by rw [Quaternion.imK_mul]; simp [unitI, unitJ]
  have h2 : (unitJ * unitI).imK = -1 := by rw [Quaternion.imK_mul]; simp [unitI, unitJ]
  simp [scaledLinearization, hz, linearization, powerFields, higgsIn_fields hz, connectionIn_fields,
    jetLinearization, divergence, testPair, gram_chart hz.le, Matrix.one_apply, Fin.sum_univ_four,
    h1, h2]
  ring

end ComparisonTheorems.IteratedEdge

end
