/-
The covectors of curves for a cylindrical structure along half circles.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Stokes

/-!
# Half circles in curves for a cylindrical structure

For half circles about a real point, the logarithm of the length of the covector, integrated over
the half circle, changes by the action; and the contact part of the velocity along the half circle
is bounded by the energy density.

## Main results

* `KnotContact.IsCylindrical.integral_log_sub`: the growth of the covectors.
* `KnotContact.IsCylindrical.contactPart_le_density`: the contact part of the velocity.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

namespace Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {S D : Set ℂ} {u : ℂ → Phase}

/-- At the points of norm at most `R` the energy of a vector for `J` is at least `c` times the
square of its contact part. -/
def IsContactBound (J : Phase → Phase →L[ℝ] Phase) (R c : ℝ) : Prop :=
  ∀ x : Phase, x.2 ≠ 0 → ‖x.1‖ ≤ R → ∀ v, c * ‖contactPart x v‖ ^ 2 ≤
    liouvillePairing (contactPart x v) (contactPart x (J x v))

private theorem map_eq_re_add_im (A : ℂ →L[ℝ] Phase) (w : ℂ) :
    A w = w.re • A 1 + w.im • A Complex.I := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  apply Complex.ext <;> simp

/-- A curve turns the multiplication by `i` into the structure. -/
theorem IsCurve.fderivWithin_apply (hu : IsCurve J L S D u)
    (hJ : ∀ x ∈ punctured, ∀ v, J x (J x v) = -v) {z : ℂ} (hz : z ∈ D ∩ S) (w : ℂ) :
    fderivWithin ℝ u S z w = -J (u z) (fderivWithin ℝ u S z (w * Complex.I)) := by
  have h1 := eq_neg_of_add_eq_zero_left (hu.holomorphic z hz)
  have h2 : J (u z) (fderivWithin ℝ u S z 1) = fderivWithin ℝ u S z Complex.I := by
    rw [h1, map_neg, hJ _ (hu.mapsTo hz), neg_neg]
  rw [map_eq_re_add_im _ w, map_eq_re_add_im _ (w * Complex.I)]
  simp only [map_add, map_smul, h2, Complex.mul_I_re, Complex.mul_I_im]
  rw [h1]
  module

theorem IsCurve.hasFDerivAt (hu : IsCurve J L upperHalf D u) {z : ℂ} (hz : z ∈ D) (h : 0 < z.im) :
    HasFDerivAt u (fderivWithin ℝ u upperHalf z) z := by
  rw [fderivWithin_upperHalf h]
  exact ((hu.contDiffOn.contDiffAt (inter_mem (hu.isOpen.mem_nhds hz)
    (upperHalf_mem_nhds h))).differentiableAt (by simp)).hasFDerivAt

theorem hasDerivAt_log_norm_snd {γ : ℝ → Phase} {v : Phase} {t : ℝ} (h : HasDerivAt γ v t)
    (h0 : (γ t).2 ≠ 0) :
    HasDerivAt (fun t => Real.log ‖(γ t).2‖) (‖(γ t).2‖⁻¹ ^ 2 * ⟪(γ t).2, v.2⟫) t := by
  have h1 := ((hasFDerivAt_norm_snd h0).comp_hasDerivAt t h).log (norm_ne_zero_iff.2 h0)
  refine h1.congr_deriv ?_
  simp
  ring

section Energy

variable {𝒯 : Set Target} (h : IsFamily 𝒯) (hL : IsLagrangianCone L) {T : Target} (hT : T ∈ 𝒯)
  (hu : IsCurve T.acs L upperHalf D u) {x s r : ℝ} (hs : 0 < s) (hsr : s < r)
  (hD : ∀ z ∈ upperHalf, s ≤ ‖z - x‖ → ‖z - x‖ ≤ r → z ∈ D)
include h hL hT hu hs hsr hD

private theorem energy_halfAnnulus : T.halfAction u x s ≤ T.halfAction u x r ∧
    T.energy upperHalf (ball (x : ℂ) r \ ⋃ _ : Unit, closedBall (x : ℂ) s) u =
      ENNReal.ofReal (T.halfAction u x r - T.halfAction u x s) := by
  have key := h.energy_eq hL hT hu (κ := Unit) (x := x) (r := r) (p := fun _ => x) (s := fun _ => s)
    (hs.trans hsr) (fun _ => hs) (fun _ => by simpa using hsr) (fun i j hij => (hij rfl).elim)
    fun z hz => hD z hz.2 (by simpa [dist_eq_norm] using hz.1.2) (by
      simpa [dist_eq_norm] using hz.1.1)
  simpa only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] using key

/-- The energy between two half circles in polar coordinates. -/
theorem IsFamily.integral_density :
    IntervalIntegrable (fun ρ => ∫ t in (0 : ℝ)..Real.pi,
      ρ * T.density upperHalf u (x + ρ * Complex.exp (t * Complex.I))) volume s r ∧
    ∫ ρ in s..r, ∫ t in (0 : ℝ)..Real.pi,
      ρ * T.density upperHalf u (x + ρ * Complex.exp (t * Complex.I)) ≤
        T.halfAction u x r - T.halfAction u x s := by
  have key := energy_halfAnnulus h hL hT hu hs hsr hD
  have hπ := Real.pi_pos
  have hS : UniqueDiffOn ℝ upperHalf := fun z hz => uniqueDiffWithinAt_upper hz
  have hdc : ContinuousOn (T.density upperHalf u) (D ∩ upperHalf) :=
    Target.continuousOn_density (h.contDiffOn_weight T hT) hu.contDiffOn hu.isOpen hS hu.mapsTo
  set P : ℝ × ℝ → ℂ := fun q => x + q.1 * Complex.exp (q.2 * Complex.I) with hP
  have hF : IntegrableOn (fun q : ℝ × ℝ => q.1 * T.density upperHalf u (P q))
      (Ioo s r ×ˢ Ioo 0 Real.pi) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (continuousOn_fst.mul (hdc.comp (by fun_prop) fun q hq => ?_))).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have h1 := halfCircle_mem (hs.le.trans hq.1.1) hq.2 x
    have h2 : ‖P q - x‖ = q.1 := by
      simpa [hP, Complex.norm_exp_ofReal_mul_I] using hs.le.trans hq.1.1
    exact ⟨hD _ h1 (hq.1.1.trans_eq h2.symm) (h2.trans_le hq.1.2), h1⟩
  have h3 (ρ : ℝ) : ∫ t in (0 : ℝ)..Real.pi, ρ * T.density upperHalf u (P (ρ, t)) =
      ∫ t in Ioo 0 Real.pi, ρ * T.density upperHalf u (P (ρ, t)) := by
    rw [intervalIntegral.integral_of_le hπ.le, integral_Ioc_eq_integral_Ioo]
  change IntervalIntegrable (fun ρ => ∫ t in (0 : ℝ)..Real.pi, ρ * T.density upperHalf u (P (ρ, t)))
    volume s r ∧ (∫ ρ in s..r, ∫ t in (0 : ℝ)..Real.pi, ρ * T.density upperHalf u (P (ρ, t))) ≤ _
  simp only [h3]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hsr.le]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF
    exact hF.integral_prod_left
  set W : Set ℂ := {z : ℂ | 0 < z.im ∧ s < ‖z - x‖ ∧ ‖z - x‖ < r} with hW
  have hWo : IsOpen W := (isOpen_lt continuous_const Complex.continuous_im).and
    ((isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt (by fun_prop) continuous_const))
  have hWD : W ⊆ D ∩ upperHalf := fun z hz => ⟨hD z hz.1.le hz.2.1.le hz.2.2.le, hz.1.le⟩
  have h4 := setIntegral_polar (x := x) hWo.measurableSet (measurableSet_Ioo.prod measurableSet_Ioo)
    (Q := Ioo s r ×ˢ Ioo 0 Real.pi) (fun q hq => ⟨hs.trans hq.1.1,
      by linarith [hq.2.1, Real.pi_pos], hq.2.2⟩) (fun q hq => by
        have h0 : 0 < q.1 := hq.1
        have h3 : 0 < Real.sin q.2 ↔ 0 < q.2 := ⟨fun h => not_le.1 fun h' =>
          h.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h' hq.2.1.le),
          fun h => Real.sin_pos_of_pos_of_lt_pi h hq.2.2⟩
        simp [hW, Complex.exp_ofReal_mul_I_im, Complex.norm_exp_ofReal_mul_I, abs_of_pos h0, h0, h3,
          hq.2.2]
        tauto) (T.density upperHalf u)
  rw [intervalIntegral.integral_of_le hsr.le, integral_Ioc_eq_integral_Ioo,
    ← setIntegral_prod _ hF, ← Measure.volume_eq_prod, ← h4,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem hWo.measurableSet fun z hz =>
      h.density_nonneg hT hu (hWD hz)) ((hdc.mono hWD).aestronglyMeasurable hWo.measurableSet)]
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 key.1) (le_trans ?_ key.2.le)
  refine lintegral_mono_set fun z hz => ⟨?_, hz.1.le⟩
  simpa [dist_eq_norm] using hz.2.symm

omit hsr in
/-- The action does not decrease with the radius. -/
theorem IsFamily.halfAction_le (hsr : s ≤ r) : T.halfAction u x s ≤ T.halfAction u x r := by
  rcases hsr.eq_or_lt with rfl | hsr
  · exact le_rfl
  · exact (energy_halfAnnulus h hL hT hu hs hsr hD).1

end Energy

end Compactness

open Compactness

namespace IsCylindrical

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {D : Set ℂ} {u : ℂ → Phase} {T : Target}
  {x s r : ℝ} (hJ : IsCylindrical J) (hT : T ∈ cylindricalTargets J)
  (hu : IsCurve T.acs L upperHalf D u)
include hJ hT hu

theorem apply_eq {z : ℂ} (hz : z ∈ D ∩ upperHalf) (w : ℂ) : fderivWithin ℝ u upperHalf z w =
    -J (u z) (fderivWithin ℝ u upperHalf z (w * Complex.I)) := by
  rw [← hT.1 (hu.mapsTo hz)]
  exact hu.fderivWithin_apply ((isFamily_cylindricalTargets hJ).apply_apply T hT) hz w

/-- The derivative of the logarithm of the covector in the direction `w` is the form on `i w`. -/
theorem inner_fderivWithin {z : ℂ} (hz : z ∈ D ∩ upperHalf) (w : ℂ) :
    ‖(u z).2‖⁻¹ ^ 2 * ⟪(u z).2, (fderivWithin ℝ u upperHalf z w).2⟫ =
      T.form (u z) (fderivWithin ℝ u upperHalf z (w * Complex.I)) := by
  have h0 : (u z).2 ≠ 0 := hu.mapsTo hz
  have h1 : ‖(u z).2‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [hJ.apply_eq hT hu hz w, Target.form, hT.2 h0, Prod.snd_neg, inner_neg_right,
    hJ.inner_apply_snd h0]
  field_simp

/-- **The growth of the covectors.**  The integral over half circles of the logarithm of the length
of the covector changes by the action. -/
theorem integral_log_sub (hs : 0 < s) (hsr : s ≤ r)
    (hD : ∀ z ∈ upperHalf, s ≤ ‖z - x‖ → ‖z - x‖ ≤ r → z ∈ D) :
    (∫ t in (0 : ℝ)..Real.pi, Real.log ‖(u (x + r * Complex.exp (t * Complex.I))).2‖) -
      ∫ t in (0 : ℝ)..Real.pi, Real.log ‖(u (x + s * Complex.exp (t * Complex.I))).2‖ =
        ∫ ρ in s..r, ρ⁻¹ * T.halfAction u x ρ := by
  have hπ := Real.pi_pos
  set P : ℝ → ℝ → ℂ := fun ρ t => x + ρ * Complex.exp (t * Complex.I) with hP
  set F : ℝ → ℝ → ℝ := fun ρ t => T.form (u (P ρ t)) (fderivWithin ℝ u upperHalf (P ρ t)
    (Complex.exp (t * Complex.I) * Complex.I)) with hF
  have hm {ρ t : ℝ} (hρ : ρ ∈ Icc s r) (ht : t ∈ Icc 0 Real.pi) : P ρ t ∈ D ∩ upperHalf := by
    have h1 := halfCircle_mem (hs.le.trans hρ.1) ht x
    have h2 : ‖P ρ t - x‖ = ρ := by
      simpa [hP, Complex.norm_exp_ofReal_mul_I] using hs.le.trans hρ.1
    exact ⟨hD _ h1 (hρ.1.trans_eq h2.symm) (h2.trans_le hρ.2), h1⟩
  have hPc : Continuous fun q : ℝ × ℝ => P q.1 q.2 := by fun_prop
  have hFc : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc s r ×ˢ Icc 0 Real.pi) := by
    have h1 : MapsTo (fun q : ℝ × ℝ => P q.1 q.2) (Icc s r ×ˢ Icc 0 Real.pi) (D ∩ upperHalf) :=
      fun q hq => hm hq.1 hq.2
    have h2 := hu.contDiffOn.continuousOn.comp hPc.continuousOn h1
    have h3 := (continuousOn_fderivWithin hu.contDiffOn hu.isOpen
      fun z hz => uniqueDiffWithinAt_upper hz).comp hPc.continuousOn h1
    have h4 := ((isFamily_cylindricalTargets hJ).contDiffOn_weight T hT).continuousOn.comp h2
      fun q hq => hu.mapsTo (h1 hq)
    exact h4.mul (h2.snd.inner (h3.clm_apply (by fun_prop)).fst)
  have hlog {ρ : ℝ} (hρ : ρ ∈ Icc s r) : ContinuousOn (fun t : ℝ => Real.log ‖(u (P ρ t)).2‖)
      (Icc 0 Real.pi) :=
    ((hu.contDiffOn.continuousOn.comp (by fun_prop) fun t ht => hm hρ ht).snd.norm).log
      fun t ht => norm_ne_zero_iff.2 (hu.mapsTo (hm hρ ht))
  have h1 (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) : Real.log ‖(u (P r t)).2‖ - Real.log ‖(u (P s t)).2‖ =
      ∫ ρ in s..r, F ρ t := by
    have ht' := Ioo_subset_Icc_self ht
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ρ => Real.log ‖(u (P ρ t)).2‖)
      (fun ρ hρ => ?_) ?_).symm
    · rw [uIcc_of_le hsr] at hρ
      have h2 : 0 < (P ρ t).im := by
        simpa [hP, Complex.exp_ofReal_mul_I_im] using
          mul_pos (hs.trans_le hρ.1) (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
      have h3 : HasDerivAt (fun ρ : ℝ => P ρ t) (Complex.exp (t * Complex.I)) ρ :=
        (((hasDerivAt_id ρ).ofReal_comp.mul_const (Complex.exp (t * Complex.I))).const_add
          (x : ℂ)).congr_deriv (by simp)
      have h4 := hasDerivAt_log_norm_snd ((hu.hasFDerivAt (hm hρ ht').1 h2).comp_hasDerivAt ρ h3)
        (hu.mapsTo (hm hρ ht'))
      rwa [Function.comp_apply, hJ.inner_fderivWithin hT hu (hm hρ ht')] at h4
    · rw [← uIcc_of_le hsr] at hFc
      exact (hFc.comp (f := fun ρ => (ρ, t)) (by fun_prop) fun ρ hρ => ⟨hρ, ht'⟩).intervalIntegrable
  have h2 (ρ : ℝ) (hρ : ρ ∈ uIcc s r) :
      ρ⁻¹ * T.halfAction u x ρ = ∫ t in (0 : ℝ)..Real.pi, F ρ t := by
    rw [uIcc_of_le hsr] at hρ
    have h3 : ρ ≠ 0 := (hs.trans_le hρ.1).ne'
    rw [Target.halfAction, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h4 : (ρ * Complex.exp (t * Complex.I) * Complex.I : ℂ) =
        ρ • (Complex.exp (t * Complex.I) * Complex.I) := by
      rw [Complex.real_smul, mul_assoc]
    simp only [hF, hP, h4, map_smul, Target.form, Prod.smul_fst, real_inner_smul_right]
    field_simp
  rw [intervalIntegral.integral_congr h2, intervalIntegral_intervalIntegral_swap,
    ← intervalIntegral.integral_sub, intervalIntegral.integral_congr_Ioo_of_le hπ.le h1]
  · exact (hlog (right_mem_Icc.2 hsr)).intervalIntegrable_of_Icc hπ.le
  · exact (hlog (left_mem_Icc.2 hsr)).intervalIntegrable_of_Icc hπ.le
  · rw [uIoc_of_le hsr, uIoc_of_le hπ.le]
    exact (hFc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

omit hu in
/-- **The energy density bounds the contact part** of the velocity along a half circle. -/
theorem contactPart_le_density {R c : ℝ} (h : IsContactBound J R c)
    (hu : IsBoundedCurve T L R upperHalf D u) {z : ℂ} (hz : z ∈ D ∩ upperHalf) (w : ℂ) :
    c * ‖contactPart (u z) (fderivWithin ℝ u upperHalf z (w * Complex.I))‖ ^ 2 ≤
      ‖w‖ ^ 2 * T.density upperHalf u z := by
  have h0 : (u z).2 ≠ 0 := hu.mapsTo hz
  refine (h _ h0 (hu.norm_le z hz) _).trans_eq ?_
  rw [← neg_neg (J (u z) _), ← hJ.apply_eq hT hu.toIsCurve hz w, Target.density, T.area_eq hT h0,
    map_eq_re_add_im _ w, map_eq_re_add_im _ (w * Complex.I), ← neg_one_smul ℝ (_ + _),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [contactPart_add, contactPart_smul, liouvillePairing, Complex.mul_I_re,
    Complex.mul_I_im, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

end IsCylindrical

end KnotContact
