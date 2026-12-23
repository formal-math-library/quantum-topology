/-
The gradient field of a family of folds for a Kähler metric.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FibreField
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.Fold

/-!
# The gradient field of a family of folds

One-forms `η (p, ·)` on the vector space are primitives of Kähler forms.  Half the gradient of the
quadratic function of a fold along the submanifolds is a smooth field near the critical set, on
which it vanishes.

## Main definitions and results

* `FurtherProofs.SeidelSmith.kahlerForm`
* `FurtherProofs.SeidelSmith.IsKahlerPrimitive`
* `FurtherProofs.SeidelSmith.IsFoldGradient`
* `FurtherProofs.SeidelSmith.IsFold.exists_isFoldGradient`
-/

open Filter Function Set SeidelSmith SeidelSmith.Transport Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {P E W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The exterior derivatives of the one-forms `η (p, ·)`. -/
def kahlerForm (η : P × E → E →L[ℝ] ℝ) (z : P × E) (v w : E) : ℝ :=
  fderiv ℝ η z (0, v) w - fderiv ℝ η z (0, w) v

/-- The smooth one-forms `η (p, ·)` are primitives of forms that are invariant under the complex
structure, and positive at the points of `K`. -/
structure IsKahlerPrimitive (η : P × E → E →L[ℝ] ℝ) (K : Set (P × E)) : Prop where
  contDiff : ContDiff ℝ ∞ η
  invariant : ∀ z v w, kahlerForm η z (Complex.I • v) (Complex.I • w) = kahlerForm η z v w
  pos : ∀ z ∈ K, ∀ v ≠ 0, 0 < kahlerForm η z v (Complex.I • v)

/-- On the open set `U` the field `Y` is, along the submanifolds `g (p, ·) = 0`, half the gradient
of the quadratic function for the Kähler metric whose form has the primitive `η (p, ·)`. -/
structure IsFoldGradient (g : P × E → W) (B : P → E →L[ℂ] E →L[ℂ] ℂ) (o : P → E)
    (η : P × E → E →L[ℝ] ℝ) (Y : P × E → E) (U : Set (P × E)) : Prop
    extends IsKahlerPrimitive η U where
  isOpen : IsOpen U
  surjective : ∀ z ∈ U, Surjective (slope g z)
  contDiffOn : ContDiffOn ℝ ∞ Y U
  slope_eq : ∀ z ∈ U, slope g z (Y z) = 0
  form_eq : ∀ z ∈ U, ∀ v, slope g z v = 0 → kahlerForm η z (Y z) v = (B z.1 (z.2 - o z.1) v).im

variable {η : P × E → E →L[ℝ] ℝ} {g : P × E → W} {B : P → E →L[ℂ] E →L[ℂ] ℂ} {o : P → E}
  {ρ : P → ℝ} {κ : P × E → E} {N : P × E → E →L[ℂ] Fin 3 → ℂ} {K U : Set (P × E)} {Y : P × E → E}

theorem kahlerForm_swap (η : P × E → E →L[ℝ] ℝ) (z : P × E) (v w : E) :
    kahlerForm η z w v = -kahlerForm η z v w := by
  rw [kahlerForm, kahlerForm, neg_sub]

/-- The derivative of the quadratic function along a curve. -/
theorem hasDerivAt_form {b : E →L[ℂ] E →L[ℂ] ℂ} (hb : ∀ v w, b v w = b w v) {x : ℝ → E} {x' c : E}
    {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun t => b (x t - c) (x t - c)) (2 * b (x t - c) x') t := by
  have h1 : HasFDerivAt (fun y => b (y - c) (y - c)) _ (x t) :=
    (b.hasFDerivAt.comp (x t) ((hasFDerivAt_id (x t)).sub_const c)).clm_apply
      ((hasFDerivAt_id (x t)).sub_const c)
  refine ((h1.restrictScalars ℝ).comp_hasDerivAt t hx).congr_deriv ?_
  simp [hb x', two_mul]

/-- The derivative of the quadratic function is smooth. -/
theorem IsFold.contDiff_slopeForm (h : IsFold g B o ρ κ N K) :
    ContDiff ℝ ∞ fun z : P × E => B z.1 (z.2 - o z.1) :=
  contDiff_apply_complex.comp ((h.contDiff_form.comp contDiff_fst).prodMk
    (contDiff_snd.sub (h.contDiff_centre.comp contDiff_fst)))

variable [FiniteDimensional ℂ E]

/-- The forms as a smooth family of bilinear forms. -/
theorem exists_kahlerForm_eq (hη : ContDiff ℝ ∞ η) : ∃ Ω : P × E → E →L[ℝ] E →L[ℝ] ℝ,
    ContDiff ℝ ∞ Ω ∧ ∀ z v w, Ω z v w = kahlerForm η z v w := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let D : P × E → E →L[ℝ] E →L[ℝ] ℝ := fun z => (fderiv ℝ η z).comp (ContinuousLinearMap.inr ℝ P E)
  have hD : ContDiff ℝ ∞ D := (hη.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  have h1 : ∀ v w, ContDiff ℝ ∞ fun z => D z v w := fun v w =>
    (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact ⟨fun z => D z - (D z).flip, contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2
    fun w => (h1 v w).sub (h1 w v), fun z v w => rfl⟩

/-- The forms are positive near a point where they are. -/
theorem IsKahlerPrimitive.eventually_pos (hη : IsKahlerPrimitive η K) {z₀ : P × E} (hz₀ : z₀ ∈ K) :
    ∀ᶠ z in 𝓝 z₀, ∀ v ≠ 0, 0 < kahlerForm η z v (Complex.I • v) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have := FiniteDimensional.proper_real E
  obtain ⟨Ω, hΩ, hΩη⟩ := exists_kahlerForm_eq hη.contDiff
  have hc : Continuous fun q : (P × E) × E => Ω q.1 q.2 (Complex.I • q.2) :=
    ((hΩ.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply
      (continuous_snd.const_smul _)
  have h1 := (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually (x₀ := z₀)
    (P := fun z v => 0 < Ω z v (Complex.I • v)) fun v hv =>
      (hc.tendsto (z₀, v)).eventually (lt_mem_nhds ((hη.pos z₀ hz₀ v
        (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)).trans_eq (hΩη z₀ v _).symm))
  filter_upwards [h1] with z hz v hv
  have h2 := hz (‖v‖⁻¹ • v) (by simp [norm_smul, norm_ne_zero_iff.2 hv])
  have h3 : Ω z (‖v‖⁻¹ • v) (Complex.I • ‖v‖⁻¹ • v) =
      ‖v‖⁻¹ ^ 2 * Ω z v (Complex.I • v) := by
    rw [smul_comm]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [h3, hΩη] at h2
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h2

/-- **The gradient field of a fold** exists near the critical set. -/
theorem IsFold.exists_isFoldGradient [FiniteDimensional ℂ W] (h : IsFold g B o ρ κ N K)
    (hη : IsKahlerPrimitive η K) :
    ∃ (Y : P × E → E) (U : Set (P × E)), K ⊆ U ∧ IsFoldGradient g B o η Y U := by
  obtain ⟨Ω, hΩ, hΩη⟩ := exists_kahlerForm_eq hη.contDiff
  have hA : ContDiff ℝ ∞ (slope g) := contDiff_slope h.contDiff h.differentiable
  let ℓ : P × E → E →L[ℝ] ℝ := fun z =>
    Complex.imCLM.comp ((B z.1 (z.2 - o z.1)).restrictScalars ℝ)
  have hℓ : ContDiff ℝ ∞ ℓ := contDiff_const.clm_comp
    ((ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ).contDiff.comp h.contDiff_slopeForm)
  obtain ⟨U, Y, hU, hKU, hY, hUY⟩ := exists_fibreField hA hΩ hℓ h.surjective
    fun z hz v _ hv => hΩη z v _ ▸ hη.pos z hz v hv
  let V : Set (P × E) := U ∩ {z | Surjective (slope g z)} ∩
    interior {z | ∀ v ≠ 0, 0 < kahlerForm η z v (Complex.I • v)}
  refine ⟨Y, V, fun z hz => ⟨⟨hKU hz, h.surjective z hz⟩,
    mem_interior_iff_mem_nhds.2 (hη.eventually_pos hz)⟩, ⟨hη.contDiff, hη.invariant,
      fun z hz => interior_subset hz.2⟩, ?_, fun z hz => hz.1.2,
      hY.mono fun z hz => hz.1.1, fun z hz => (hUY z hz.1.1).1, fun z hz v hv => ?_⟩
  · exact (hU.inter ((SeidelSmith.isOpen_setOf_surjective (E := E) (W := W)).preimage
      hA.continuous)).inter isOpen_interior
  · rw [← hΩη]
    exact (hUY z hz.1.1).2 v hv

namespace IsFoldGradient

variable (hY : IsFoldGradient g B o η Y U)
include hY

omit [FiniteDimensional ℂ E] in
/-- The real part of the derivative of the quadratic function. -/
theorem form_I_smul {z : P × E} (hz : z ∈ U) {v : E} (hv : slope g z v = 0) :
    kahlerForm η z (Y z) (Complex.I • v) = (B z.1 (z.2 - o z.1) v).re := by
  rw [hY.form_eq z hz _ (by rw [map_smul, hv, smul_zero]), map_smul]
  simp

omit [FiniteDimensional ℂ E] in
/-- Along the field the quadratic function has a real derivative. -/
theorem im_form {z : P × E} (hz : z ∈ U) : (B z.1 (z.2 - o z.1) (Y z)).im = 0 := by
  rw [← hY.form_eq z hz _ (hY.slope_eq z hz), kahlerForm, sub_self]

omit [FiniteDimensional ℂ E] in
/-- The field vanishes at the critical points. -/
theorem eq_zero {z : P × E} (hz : z ∈ U) (h0 : B z.1 (z.2 - o z.1) = 0) : Y z = 0 := by
  by_contra h1
  have h2 := hY.pos z hz _ h1
  rw [hY.form_I_smul hz (hY.slope_eq z hz), h0] at h2
  simp at h2

omit [FiniteDimensional ℂ E] in
/-- The field vanishes at the limits near a critical point. -/
theorem eventually_retract_eq_zero (h : IsFold g B o ρ κ N K) {z : P × E} (hz : z ∈ K)
    (hzU : z ∈ U) : ∀ᶠ y in 𝓝 z, Y (y.1, κ y) = 0 := by
  have h1 : Tendsto (fun y : P × E => (y.1, κ y)) (𝓝 z) (𝓝 z) := by
    have h2 : Continuous fun y : P × E => (y.1, κ y) :=
      continuous_fst.prodMk h.contDiff_retract.continuous
    exact h2.tendsto' _ _ (by rw [h.retract_eq z hz])
  filter_upwards [h1 (hY.isOpen.mem_nhds hzU)] with y hy
  exact hY.eq_zero hy (h.form_retract y)

/-- Near a compact set the metric is comparable with that of the vector space. -/
theorem exists_bounds [FiniteDimensional ℝ P] (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C > 0, ∃ r > 0, ∀ z ∈ K, ∀ y, ‖y - z.2‖ < r → (z.1, y) ∈ U ∧
      (∀ v, ‖v‖ ^ 2 ≤ C * kahlerForm η (z.1, y) v (Complex.I • v)) ∧
        ∀ v w, |kahlerForm η (z.1, y) v w| ≤ C * ‖v‖ * ‖w‖ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have := FiniteDimensional.proper_real (P × E)
  have := FiniteDimensional.proper_real E
  obtain ⟨Ω, hΩ, hΩη⟩ := exists_kahlerForm_eq hY.contDiff
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hY.isOpen hKU
  have hK' : IsCompact (Metric.cthickening r K) := hK.cthickening
  have hc : Continuous fun q : (P × E) × E => Ω q.1 q.2 (Complex.I • q.2) :=
    ((hΩ.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply
      (continuous_snd.const_smul _)
  obtain ⟨c, hc0, hc⟩ := (hK'.prod (isCompact_sphere (0 : E) 1)).exists_forall_le' hc.continuousOn
    (a := 0) fun q hq => by
      rw [hΩη]
      exact hY.pos _ (hrU hq.1) _ (ne_zero_of_mem_unit_sphere ⟨q.2, hq.2⟩)
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn (f := Ω) hΩ.continuous.continuousOn
  refine ⟨max c⁻¹ M, by positivity, r, hr, fun z hz y hy => ?_⟩
  have hzy : (z.1, y) ∈ Metric.cthickening r K := Metric.mem_cthickening_of_dist_le _ z r K hz (by
    rw [dist_eq_norm, Prod.norm_def]
    simpa using hy.le)
  have hpos : ∀ v, ‖v‖ ^ 2 ≤ c⁻¹ * kahlerForm η (z.1, y) v (Complex.I • v) := fun v => by
    rw [← div_eq_inv_mul, le_div_iff₀ hc0]
    rcases eq_or_ne v 0 with rfl | hv
    · simp [← hΩη]
    have h1 := hc ((z.1, y), ‖v‖⁻¹ • v) ⟨hzy, by simp [norm_smul, norm_ne_zero_iff.2 hv]⟩
    have h2 : Ω (z.1, y) (‖v‖⁻¹ • v) (Complex.I • ‖v‖⁻¹ • v) =
        ‖v‖⁻¹ ^ 2 * Ω (z.1, y) v (Complex.I • v) := by
      rw [smul_comm]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [h2, hΩη, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨hrU hzy, fun v => ?_, fun v w => ?_⟩
  · refine (hpos v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact (mul_nonneg_iff_of_pos_left (inv_pos.2 hc0)).1 ((sq_nonneg _).trans (hpos v))
  · rw [← hΩη, ← Real.norm_eq_abs]
    refine ((Ω (z.1, y)).le_opNorm₂ v w).trans ?_
    gcongr
    exact (hM _ hzy).trans (le_max_right _ _)

end IsFoldGradient

end FurtherProofs.SeidelSmith

end
