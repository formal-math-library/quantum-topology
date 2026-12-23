/-
Cut-off functions between half planes with different marked points.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Compactness
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.MultiplierMap

/-!
# Cut-off functions

A smooth function that is constant near infinity multiplies the sections for one set of marked
points to sections for another one, if both sets agree where the function is not zero.  It commutes
with the operators up to a compact one when their terms of order zero agree near infinity and the
marked points of its support.

## Main definitions

* `ScaledHalfPlane.IsCutoff`: the functions.
* `ScaledHalfPlane.IsTerm`, `ScaledHalfPlane.IsSmall`: terms of order zero that are bounded, or tend
  to zero, at the scale.

## Main results

* `ScaledHalfPlane.IsTerm.isCompactOperator_sub`: terms that tend to each other give operators
  with a compact difference.
* `ScaledHalfPlane.IsCutoff.exists_maps`: the commutator of a cut-off function is compact.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X X' : Finset ℂ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- On a closed set where the marked points of `X'` are marked points of `X`, the scale of `X` is
bounded by that of `X'`. -/
theorem exists_scale_le (hX : X.Nonempty) (hX' : X'.Nonempty) {S : Set ℂ} (hS : IsClosed S)
    (h : ∀ x ∈ S, x ∈ X' → x ∈ X) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ S, z ∉ X → z ∉ X' → scale X z ≤ c * scale X' z := by
  obtain ⟨x₀, hx₀⟩ := hX
  have h1 (x') (hx' : x' ∈ X') :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ S, z ∉ X → scale X z ≤ c * ‖z - x'‖ := by
    by_cases hxS : x' ∈ S
    · exact ⟨1, zero_le_one, fun z hz hzX => (one_mul ‖z - x'‖).symm ▸
        scale_le (h x' hxS hx') fun hh => hzX (hh ▸ h x' hxS hx')⟩
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hS.isOpen_compl x' hxS
      refine ⟨1 + ‖x' - x₀‖ / ε, by positivity, fun z hz hzX => ?_⟩
      have h2 : ε ≤ ‖z - x'‖ := by
        by_contra hlt
        exact hb (mem_ball_iff_norm.2 (not_le.1 hlt)) hz
      have h3 := scale_le hx₀ (z := z) fun hh => hzX (hh ▸ hx₀)
      have h4 : ‖z - x₀‖ ≤ ‖z - x'‖ + ‖x' - x₀‖ := norm_sub_le_norm_sub_add_norm_sub z x' x₀
      have h5 : ‖x' - x₀‖ ≤ ‖x' - x₀‖ / ε * ‖z - x'‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]
        exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      linarith
  choose! c hc h2 using h1
  refine ⟨(∑ x ∈ X', c x) * √X'.card, mul_nonneg (Finset.sum_nonneg hc) (Real.sqrt_nonneg _),
    fun z hz hzX hzX' => ?_⟩
  obtain ⟨a, ha, h3⟩ := exists_norm_sub_le hX' hzX'
  calc scale X z ≤ c a * ‖z - a‖ := h2 a ha z hz hzX
    _ ≤ (∑ x ∈ X', c x) * (√X'.card * scale X' z) :=
        mul_le_mul (Finset.single_le_sum hc ha) h3 (norm_nonneg _) (Finset.sum_nonneg hc)
    _ = _ := by ring

/-- The multiplication by a real function. -/
def scalarField (χ : ℂ → ℝ) (z : ℂ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  χ z • ContinuousLinearMap.id ℝ (Fin d → ℂ)

theorem scalarField_apply (χ : ℂ → ℝ) (z : ℂ) (v : Fin d → ℂ) : scalarField χ z v = χ z • v := rfl

theorem norm_scalarField_le (χ : ℂ → ℝ) (z : ℂ) :
    ‖(scalarField χ z : (Fin d → ℂ) →L[ℝ] Fin d → ℂ)‖ ≤ |χ z| := by
  rw [scalarField, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le

theorem scalarField_eq_zero {χ : ℂ → ℝ} {z : ℂ} (h : χ z = 0) :
    (scalarField χ z : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) = 0 := by
  ext v : 1
  rw [scalarField_apply, h, zero_smul, zero_apply]

theorem contDiff_scalarField {χ : ℂ → ℝ} (h : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (scalarField χ : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) :=
  h.smul contDiff_const

theorem fderivWithin_scalarField {χ : ℂ → ℝ} (h : ContDiff ℝ ∞ χ) {z : ℂ} (hz : z ∈ upperHalf) :
    fderivWithin ℝ (scalarField χ : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) upperHalf z =
      (fderiv ℝ χ z).smulRight (ContinuousLinearMap.id ℝ (Fin d → ℂ)) :=
  ((h.differentiable (by simp) z).hasFDerivAt.smul_const
    (ContinuousLinearMap.id ℝ (Fin d → ℂ))).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_upperHalf z hz)

/-- A smooth function that is constant near infinity and such that the marked points of `X` and `X'`
agree where it is not zero. -/
structure IsCutoff (X X' : Finset ℂ) (χ : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  exists_const : ∃ c : ℝ, HasCompactSupport fun z => χ z - c
  mem_iff : ∀ z ∈ tsupport χ, z ∈ upperHalf → (z ∈ X ↔ z ∈ X')

namespace IsCutoff

variable {χ : ℂ → ℝ} (h : IsCutoff X X' χ)

include h

theorem symm : IsCutoff X' X χ :=
  ⟨h.contDiff, h.exists_const, fun z hz hz' => (h.mem_iff z hz hz').symm⟩

theorem exists_norm_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ z, |χ z| ≤ c := by
  obtain ⟨a, ha⟩ := h.exists_const
  obtain ⟨b, hb⟩ := ha.exists_bound_of_continuous (h.contDiff.continuous.sub continuous_const)
  refine ⟨b + |a|, add_nonneg ((norm_nonneg _).trans (hb 0)) (abs_nonneg a), fun z => ?_⟩
  have := hb z
  rw [Real.norm_eq_abs] at this
  have h2 : |χ z| ≤ |χ z - a| + |a| := by simpa using abs_add_le (χ z - a) a
  linarith

theorem hasCompactSupport_fderiv : HasCompactSupport (fderiv ℝ χ) := by
  obtain ⟨a, ha⟩ := h.exists_const
  have h1 : fderiv ℝ (fun z => χ z - a) = fderiv ℝ χ := funext fun z => fderiv_sub_const a
  exact h1 ▸ ha.fderiv (𝕜 := ℝ)

theorem exists_norm_fderiv_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ z, ‖fderiv ℝ χ z‖ ≤ c := by
  obtain ⟨c, hc⟩ := h.hasCompactSupport_fderiv.exists_bound_of_continuous
    (h.contDiff.continuous_fderiv (by simp))
  exact ⟨c, (norm_nonneg _).trans (hc 0), hc⟩

/-- The derivative is bounded at the scale. -/
theorem exists_scale_mul_norm_fderiv_le (hX : X.Nonempty) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z, z ∉ X → scale X z * ‖fderiv ℝ χ z‖ ≤ c := by
  obtain ⟨x₀, hx₀⟩ := hX
  have h1 : HasCompactSupport fun z => ‖z - x₀‖ * ‖fderiv ℝ χ z‖ :=
    h.hasCompactSupport_fderiv.norm.mul_left
  have h2 : Continuous fun z => ‖z - x₀‖ * ‖fderiv ℝ χ z‖ :=
    (continuous_id.sub continuous_const).norm.mul (h.contDiff.continuous_fderiv (by simp)).norm
  obtain ⟨c, hc⟩ := h1.exists_bound_of_continuous h2
  refine ⟨c, (norm_nonneg _).trans (hc 0), fun z hz => ?_⟩
  have h3 : scale X z ≤ ‖z - x₀‖ := scale_le hx₀ fun hh => hz (hh ▸ hx₀)
  exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans ((le_abs_self _).trans (hc z))

theorem isMultiplier (hX : IsMarking X) (hX' : IsMarking X') (F : ℝ → Submodule ℝ (Fin d → ℂ)) :
    ∃ c, IsMultiplier X (fun _ => 1) F X' (fun _ => 1) F c (scalarField χ) := by
  obtain ⟨a, ha, h1⟩ := h.exists_norm_le
  obtain ⟨b, hb, h2⟩ := h.exists_scale_mul_norm_fderiv_le hX.1
  have hS : IsClosed (tsupport χ ∩ upperHalf) := (isClosed_tsupport χ).inter isClosed_upperHalf
  obtain ⟨c, hc, h3⟩ := exists_scale_le hX.1 hX'.1 hS fun x hx => (h.mem_iff x hx.1 hx.2).2
  obtain ⟨c', hc', h4⟩ := exists_scale_le hX'.1 hX.1 hS fun x hx => (h.mem_iff x hx.1 hx.2).1
  have hu : ∀ z ∈ upperHalf \ (X ∪ X' : Finset ℂ), z ∉ X ∧ z ∉ X' := fun z hz => by
    simpa using hz.2
  refine ⟨1 + a + b + c + c', by linarith, (contDiff_scalarField h.contDiff).contDiffOn,
    fun s _ x hx => (F s).smul_mem _ hx, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [one_mul, mul_one]
    linarith [norm_scalarField_le (d := d) χ z, h1 z]
  · rw [fderivWithin_scalarField h.contDiff hz.1, one_mul, mul_one,
      ContinuousLinearMap.norm_smulRight_apply, ← mul_assoc]
    have h5 := mul_le_of_le_one_right (mul_nonneg (scale_pos hX.1 (hu z hz).1).le
      (norm_nonneg (fderiv ℝ χ z))) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Fin d → ℂ))
    linarith [h2 z (hu z hz).1]
  · by_cases hz' : z ∈ tsupport χ
    · have h7 := scale_pos hX.1 (hu z hz).1
      have h8 := scale_pos hX'.1 (hu z hz).2
      exact .inr ⟨(h3 z ⟨hz', hz.1⟩ (hu z hz).1 (hu z hz).2).trans
        (mul_le_mul_of_nonneg_right (by linarith) h8.le),
        (h4 z ⟨hz', hz.1⟩ (hu z hz).2 (hu z hz).1).trans
        (mul_le_mul_of_nonneg_right (by linarith) h7.le)⟩
    · refine .inl (eventually_nhdsWithin_of_eventually_nhds ?_)
      exact (notMem_tsupport_iff_eventuallyEq.1 hz').mono fun y hy => scalarField_eq_zero hy

end IsCutoff

/-- A term of order zero that is measurable and bounded at the scale. -/
structure IsTerm (X : Finset ℂ) (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable B (volume.restrict upperHalf)
  exists_bound : ∃ M, ∀ z ∈ upperHalf \ X, scale X z * ‖B z‖ ≤ M

/-- A term of order zero that tends to zero at the scale near infinity and the marked points. -/
def IsSmall (X : Finset ℂ) (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) : Prop :=
  ∀ ε > 0, ∃ K ⊆ upperHalf \ X, IsCompact K ∧ ∀ z ∈ upperHalf \ X, z ∉ K → scale X z * ‖B z‖ ≤ ε

variable {B B' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {C : ℝ} {w : ℂ → ℝ}

theorem scale_nonneg (X : Finset ℂ) (z : ℂ) : 0 ≤ scale X z :=
  inv_nonneg.2 (Real.sqrt_nonneg _)

/-- Almost every point of the half plane is not marked. -/
theorem ae_notMem (X : Finset ℂ) : ∀ᵐ z ∂volume.restrict upperHalf, z ∉ X :=
  ae_restrict_of_ae (compl_mem_ae_iff.2 (X.finite_toSet.measure_zero volume))

theorem measurable_scale (X : Finset ℂ) : Measurable (scale X) := by
  unfold scale density
  fun_prop

theorem IsTerm.isBoundedField (hB : IsTerm X B) (w : ℂ → ℝ) :
    GLUA.IsBoundedField (area X w) (symbol X B) := by
  obtain ⟨M, hM⟩ := hB.exists_bound
  let K := (ContinuousLinearMap.id ℝ (Fin d → ℂ)).coprod
    (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ))
  have hK : ∀ z, symbol X B z = (scale X z • B z).comp (.fst ℝ _ _) + K.comp (.snd ℝ _ _) :=
    fun z => rfl
  refine ⟨?_, M * ‖ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))‖ +
    ‖K.comp (.snd ℝ (Fin d → ℂ) _)‖, ?_⟩
  · have h1 : AEStronglyMeasurable (fun z => scale X z • B z) (area X w) :=
      ((measurable_scale X).aestronglyMeasurable.smul hB.aestronglyMeasurable).mono_ac
        (area_absolutelyContinuous X w)
    have h2 : Continuous fun L : (Fin d → ℂ) →L[ℝ] Fin d → ℂ =>
        L.comp (.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))) + K.comp (.snd ℝ _ _) :=
      (continuous_id.clm_comp continuous_const).add continuous_const
    exact h2.comp_aestronglyMeasurable h1
  · filter_upwards [ae_mem_area X w] with z hz
    rw [hK]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg (scale_nonneg X z)]
    exact hM z hz

/-- The operator at almost every point. -/
theorem IsTerm.operator_ae_eq (hB : IsTerm X B) (hX : IsMarking X) (hw : IsWeight X C w)
    (ξ : sections X w F) : (operator X w F B ξ : ℂ → _) =ᵐ[volume.restrict upperHalf]
      fun z => symbol X B z (ξ.1 z) := by
  refine (ae_area_iff hX hw).1 ?_
  rw [operator, dif_pos (hB.isBoundedField w)]
  exact GLUA.coeFn_pointwiseOperator _ (hB.isBoundedField w) _

/-- Operators with terms that tend to each other differ by a compact one. -/
theorem IsTerm.isCompactOperator_sub (hB : IsTerm X B) (hB' : IsTerm X B') (hX : IsMarking X)
    (hw : IsWeight X C w) (h : IsSmall X fun z => B z - B' z) :
    IsCompactOperator (operator X w F B - operator X w F B') := by
  obtain ⟨M, hM⟩ := hB.exists_bound
  obtain ⟨M', hM'⟩ := hB'.exists_bound
  refine ScaledHalfPlane.isCompactOperator_sub hX hw F (hB.isBoundedField w)
    (hB'.isBoundedField w) h ⟨M + M', fun z hz => ?_⟩
  have := mul_le_mul_of_nonneg_left (norm_sub_le (B z) (B' z)) (scale_pos hX.1 hz.2).le
  linarith [hM z hz, hM' z hz]

/-- The term of order zero of the commutator with the multiplication by a function. -/
def commutator (χ : ℂ → ℝ) (B B' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (z : ℂ) :
    (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  fderiv ℝ χ z 1 • ContinuousLinearMap.id ℝ (Fin d → ℂ) +
    fderiv ℝ χ z Complex.I • Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ) +
      χ z • (B' z - B z)

theorem symbol_scalarField {χ : ℂ → ℝ} (h : ContDiff ℝ ∞ χ) (hX : X.Nonempty) {z : ℂ}
    (hz : z ∈ upperHalf \ X) (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    symbol X' B' z (productRule X X' (scalarField χ) z j) =
      (scale X' z / scale X z * χ z) • symbol X B z j + scale X' z • commutator χ B B' z j.1 := by
  rw [symbol_productRule (fun v => smul_comm (χ z) Complex.I v) hz.2 hX B,
    fderivWithin_scalarField h hz.1, mul_smul]
  congr 2
  change fderiv ℝ χ z 1 • j.1 + Complex.I • fderiv ℝ χ z Complex.I • j.1 + B' z (χ z • j.1) -
    χ z • B z j.1 = fderiv ℝ χ z 1 • j.1 + fderiv ℝ χ z Complex.I • Complex.I • j.1 +
      χ z • (B' z j.1 - B z j.1)
  rw [map_smul, smul_sub, add_sub_assoc, smul_comm Complex.I]

theorem symbol_sub_symbol_zero (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (z : ℂ)
    (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    symbol X B z j - symbol X 0 z j = scale X z • B z j.1 := by
  change scale X z • B z j.1 + (j.2.1 + Complex.I • j.2.2) -
    (scale X z • (0 : Fin d → ℂ) + (j.2.1 + Complex.I • j.2.2)) = _
  rw [smul_zero, zero_add, add_sub_cancel_right]

theorem norm_commutator_le (χ : ℂ → ℝ) (z : ℂ) :
    ‖commutator χ B B' z‖ ≤ 2 * ‖fderiv ℝ χ z‖ + ‖χ z • (B' z - B z)‖ := by
  have hid : ‖ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h1 : ‖fderiv ℝ χ z 1 • ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤ ‖fderiv ℝ χ z‖ := by
    rw [norm_smul]
    have := (fderiv ℝ χ z).le_opNorm 1
    rw [norm_one, mul_one] at this
    nlinarith [norm_nonneg (fderiv ℝ χ z 1), norm_nonneg (fderiv ℝ χ z)]
  have h2 : ‖fderiv ℝ χ z Complex.I • Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤
      ‖fderiv ℝ χ z‖ := by
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul]
    have := (fderiv ℝ χ z).le_opNorm Complex.I
    rw [Complex.norm_I, mul_one] at this
    nlinarith [norm_nonneg (fderiv ℝ χ z Complex.I), norm_nonneg (fderiv ℝ χ z)]
  refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
  linarith

namespace IsCutoff

variable {χ : ℂ → ℝ} (h : IsCutoff X X' χ)

include h

/-- The derivative of a cut-off function tends to zero at the scale. -/
theorem exists_scale_mul_norm_fderiv_le_of_pos (hX : IsMarking X) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ upperHalf \ X, IsCompact K ∧ ∀ z ∈ upperHalf \ X, z ∉ K →
      scale X z * ‖fderiv ℝ χ z‖ ≤ ε := by
  obtain ⟨c, hc, h1⟩ := h.exists_norm_fderiv_le
  obtain ⟨x₀, hx₀⟩ := hX.1
  obtain ⟨R, hR⟩ := h.hasCompactSupport_fderiv.isCompact.isBounded.subset_closedBall x₀
  refine ⟨{z ∈ upperHalf \ X | ε / (c + 1) ≤ scale X z ∧ scale X z ≤ R}, fun z hz => hz.1,
    isCompact_scale hX (by positivity) R, fun z hz hzK => ?_⟩
  by_cases h2 : ε / (c + 1) ≤ scale X z
  · have h4 : scale X z ≤ ‖z - x₀‖ := scale_le hx₀ fun hh => hz.2 (hh ▸ hx₀)
    have h3 : z ∉ tsupport (fderiv ℝ χ) := fun h5 =>
      hzK ⟨hz, h2, h4.trans (mem_closedBall_iff_norm.1 (hR h5))⟩
    rw [image_eq_zero_of_notMem_tsupport h3, norm_zero, mul_zero]
    exact hε.le
  · have h3 := (not_le.1 h2).le
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith [h1 z, scale_nonneg X z]

theorem isTerm_commutator (hX : IsMarking X) (hX' : IsMarking X') (hB : IsTerm X B)
    (hB' : IsTerm X' B') : IsTerm X (commutator χ B B') := by
  obtain ⟨b, hb, hχ⟩ := h.exists_norm_le
  obtain ⟨b', hb', hχ'⟩ := h.exists_scale_mul_norm_fderiv_le hX.1
  have hS : IsClosed (tsupport χ ∩ upperHalf) := (isClosed_tsupport χ).inter isClosed_upperHalf
  obtain ⟨a, ha, h1⟩ := exists_scale_le hX.1 hX'.1 hS fun x hx => (h.mem_iff x hx.1 hx.2).2
  obtain ⟨M, hM⟩ := hB.exists_bound
  obtain ⟨M', hM'⟩ := hB'.exists_bound
  have hd := (h.contDiff.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (1 : ℂ)))
  have hd' := (h.contDiff.continuous_fderiv (by simp)).clm_apply (continuous_const (y := Complex.I))
  refine ⟨((hd.aestronglyMeasurable.smul_const _).add (hd'.aestronglyMeasurable.smul_const _)).add
    (h.contDiff.continuous.aestronglyMeasurable.smul
      (hB'.aestronglyMeasurable.sub hB.aestronglyMeasurable)), 2 * b' + b * (a * |M'| + |M|),
      fun z hz => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_commutator_le χ z) (scale_nonneg X z)).trans ?_
  have h3 : scale X z * ‖χ z • (B' z - B z)‖ ≤ b * (a * |M'| + |M|) := by
    by_cases hzS : z ∈ tsupport χ
    · have hz' : z ∉ X' := fun h5 => hz.2 ((h.mem_iff z hzS hz.1).2 h5)
      have h4 : scale X z * ‖B' z‖ ≤ a * |M'| := by
        refine (mul_le_mul_of_nonneg_right (h1 z ⟨hzS, hz.1⟩ hz.2 hz') (norm_nonneg _)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hM' z ⟨hz.1, hz'⟩).trans (le_abs_self _)) ha
      have h5 : scale X z * ‖B' z - B z‖ ≤ a * |M'| + |M| := by
        have := mul_le_mul_of_nonneg_left (norm_sub_le (B' z) (B z)) (scale_nonneg X z)
        linarith [hM z hz, le_abs_self M]
      rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
      exact mul_le_mul (hχ z) h5 (mul_nonneg (scale_nonneg X z) (norm_nonneg _)) hb
    · rw [image_eq_zero_of_notMem_tsupport hzS, norm_smul, norm_zero, zero_mul, mul_zero]
      positivity
  linarith [hχ' z hz.2]

theorem isSmall_commutator (hX : IsMarking X) (hBs : IsSmall X fun z => χ z • (B' z - B z)) :
    IsSmall X (commutator χ B B') := fun ε hε => by
  obtain ⟨K, hK, hKc, h1⟩ :=
    h.exists_scale_mul_norm_fderiv_le_of_pos hX (ε := ε / 4) (by positivity)
  obtain ⟨K', hK', hKc', h2⟩ := hBs (ε / 2) (by positivity)
  refine ⟨K ∪ K', union_subset hK hK', hKc.union hKc', fun z hz hzK => ?_⟩
  have h3 := mul_le_mul_of_nonneg_left (norm_commutator_le (B := B) (B' := B') χ z)
    (scale_nonneg X z)
  linarith [h1 z hz fun h => hzK (.inl h), h2 z hz fun h => hzK (.inr h)]

/-- Right-hand sides are multiplied by the function and the quotient of the scales. -/
theorem exists_targetMap (hX : IsMarking X) (hX' : IsMarking X') {g : ℂ → ℝ} {b : ℝ}
    (hg : Measurable g) (hb : 0 ≤ b) (hgb : ∀ z, |g z| ≤ b) :
    ∃ N : Lp (Fin d → ℂ) 4 (area X fun _ => 1) →L[ℝ] Lp (Fin d → ℂ) 4 (area X' fun _ => 1),
      ∀ f, (N f : ℂ → _) =ᵐ[volume.restrict upperHalf]
        fun z => (tsupport χ).indicator (fun z => scale X' z / scale X z * g z) z • f z := by
  have hS : IsClosed (tsupport χ ∩ upperHalf) := (isClosed_tsupport χ).inter isClosed_upperHalf
  obtain ⟨a, ha, h1⟩ := exists_scale_le hX.1 hX'.1 hS fun x hx => (h.mem_iff x hx.1 hx.2).2
  obtain ⟨a', ha', h2⟩ := exists_scale_le hX'.1 hX.1 hS fun x hx => (h.mem_iff x hx.1 hx.2).1
  let ρ : ℂ → ℝ := (tsupport χ).indicator fun z => scale X' z / scale X z * g z
  have hρ : Measurable ρ := (((measurable_scale X').div (measurable_scale X)).mul hg).indicator
    (isClosed_tsupport χ).measurableSet
  obtain ⟨N, -, hN⟩ := ScaledHalfPlane.exists_targetMap (c := 1 + a + a' * b) hX hX' isWeight_one
    isWeight_one (by nlinarith [mul_nonneg ha' hb]) (m := scalarField ρ)
    (hρ.aestronglyMeasurable.smul_const _) (by
      filter_upwards [ae_restrict_mem isClosed_upperHalf.measurableSet, ae_notMem X, ae_notMem X']
        with z hz hzX hzX'
      by_cases hzS : z ∈ tsupport χ
      · have h3 := scale_pos hX.1 hzX
        have h4 := scale_pos hX'.1 hzX'
        refine .inr ⟨?_, (h1 z ⟨hzS, hz⟩ hzX hzX').trans
          (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg ha' hb]) h4.le)⟩
        have h5 : scale X' z / scale X z ≤ a' := (div_le_iff₀ h3).2 (h2 z ⟨hzS, hz⟩ hzX' hzX)
        have h6 : |ρ z| ≤ a' * b := by
          rw [show ρ z = scale X' z / scale X z * g z from indicator_of_mem hzS _, abs_mul,
            abs_of_nonneg (by positivity)]
          exact mul_le_mul h5 (hgb z) (abs_nonneg _) ha'
        linarith [norm_scalarField_le (d := d) ρ z]
      · exact .inl (scalarField_eq_zero (indicator_of_notMem hzS _)))
  exact ⟨N, hN⟩

/-- **The commutator** of a cut-off function with the operators is compact. -/
theorem exists_maps (hX : IsMarking X) (hX' : IsMarking X') (F : ℝ → Submodule ℝ (Fin d → ℂ)) :
    ∃ (M : sections X (fun _ => 1) F →L[ℝ] sections X' (fun _ => 1) F)
      (N : Lp (Fin d → ℂ) 4 (area X fun _ => 1) →L[ℝ] Lp (Fin d → ℂ) 4 (area X' fun _ => 1)),
      (∀ ξ, ((M ξ).1 : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z =>
        productRule X X' (scalarField χ) z (ξ.1 z)) ∧
      (∀ f, (N f : ℂ → _) =ᵐ[volume.restrict upperHalf]
        fun z => (scale X' z / scale X z * χ z) • f z) ∧
      ∀ {B B'}, IsTerm X B → IsTerm X' B' → IsSmall X (fun z => χ z • (B' z - B z)) →
        IsCompactOperator
          (operator X' (fun _ => 1) F B' ∘L M - N ∘L operator X (fun _ => 1) F B) := by
  obtain ⟨c, hc⟩ := h.isMultiplier hX hX' F
  obtain ⟨M, -, hM⟩ := hc.exists_map hX hX' isWeight_one isWeight_one
  obtain ⟨b, hb, hχ⟩ := h.exists_norm_le
  obtain ⟨N, hN⟩ := h.exists_targetMap (d := d) hX hX' h.contDiff.continuous.measurable hb hχ
  rw [indicator_eq_self.2 fun z hz => subset_tsupport χ (right_ne_zero_of_mul hz)] at hN
  refine ⟨M, N, hM, hN, fun {B B'} hB hB' hBs => ?_⟩
  obtain ⟨N', hN'⟩ := h.exists_targetMap (d := d) hX hX' (g := fun _ => 1) measurable_const
    zero_le_one fun _ => abs_one.le
  have hq : IsTerm X (commutator χ B B') := h.isTerm_commutator hX hX' hB hB'
  have h0 : IsTerm X (0 : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) :=
    ⟨aestronglyMeasurable_zero, 0, fun z _ => by simp⟩
  refine (congrArg IsCompactOperator (funext fun (ξ : sections X (fun _ => 1) F) => ?_)).mp
    ((hq.isCompactOperator_sub (F := F) h0 hX isWeight_one
      (by simpa using h.isSmall_commutator hX hBs)).clm_comp N')
  refine (Lp.ext ((ae_area_iff hX' isWeight_one).2 ?_)).symm
  let D := operator X (fun _ => 1) F B ξ
  let E := operator X (fun _ => 1) F (commutator χ B B') ξ
  let E₀ := operator X (fun _ => 1) F 0 ξ
  filter_upwards [ae_restrict_mem isClosed_upperHalf.measurableSet, ae_notMem X,
    (ae_area_iff hX' isWeight_one).1 (Lp.coeFn_sub (operator X' (fun _ => 1) F B' (M ξ)) (N D)),
    hB'.operator_ae_eq hX' isWeight_one (M ξ), hM ξ, hN D, hB.operator_ae_eq hX isWeight_one ξ,
    hN' (E - E₀), (ae_area_iff hX isWeight_one).1 (Lp.coeFn_sub E E₀),
    hq.operator_ae_eq hX isWeight_one ξ, h0.operator_ae_eq hX isWeight_one ξ]
    with z hz hzX e1 e2 e3 e4 e5 e6 e7 e8 e9
  refine (e1.trans ?_).trans e6.symm
  rw [Pi.sub_apply, e2, e3, e4, e5, e7, Pi.sub_apply, e8, e9, symbol_sub_symbol_zero,
    symbol_scalarField h.contDiff hX.1 ⟨hz, hzX⟩, add_sub_cancel_left]
  by_cases h1 : z ∈ tsupport χ
  · rw [indicator_of_mem h1, mul_one, smul_smul, div_mul_cancel₀ _ (scale_pos hX.1 hzX).ne']
  · have h2 : commutator χ B B' z = 0 := by
      have h3 := norm_commutator_le (B := B) (B' := B') χ z
      rw [image_eq_zero_of_notMem_tsupport h1, norm_smul, norm_zero, zero_mul, add_zero,
        image_eq_zero_of_notMem_tsupport fun h4 => h1 (tsupport_fderiv_subset ℝ h4), norm_zero,
        mul_zero] at h3
      exact norm_le_zero_iff.1 h3
    rw [h2, zero_apply, smul_zero, smul_zero, smul_zero]

end IsCutoff

end ScaledHalfPlane

end
