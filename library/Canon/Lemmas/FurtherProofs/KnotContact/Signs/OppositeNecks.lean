/-
The closed disc glued from two operators, with the operators exchanged.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedAffine
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NeckRadius

/-!
# Opposite necks

The closed disc glued from two opposite operators is, in the coordinate `-ε / z`, glued from the
same operators in the other order.  Their equations change places, and translation of the one at the
neck is translation of the other one back, up to the image of a section over the neck.  So the signs
of the two glued discs differ by an explicit sign.

## Main results

* `KnotContact.EndOperator.HasGluedSign.symm`: the signs of the two glued discs.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.EndOperator

variable {C C' : EndOperator} {r : Vec} {R R' ε : ℝ}

/-- Operators at a point depend on the section near it. -/
private theorem dbarOperator_congr_within {B B' : ℂ → Vec →L[ℝ] Vec} {ξ ξ' : ℂ → Vec} {z : ℂ}
    (hz : z ∈ upperHalf) (hB : B z = B' z) (h : ξ =ᶠ[𝓝[upperHalf] z] ξ') :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ z = dbarOperator (Fin.elim0 : Fin 0 → ℝ) B' ξ' z := by
  rw [dbarOperator_apply _ _ hz, dbarOperator_apply _ _ hz,
    h.fderivWithin_eq (h.self_of_nhdsWithin hz), h.self_of_nhdsWithin hz, hB]

/-- Forms in the coordinate `-ε / z`. -/
theorem invertForm_scaled {F : Type*} [AddCommGroup F] [Module ℝ F] [Module ℂ F]
    [IsScalarTower ℝ ℂ F] (g : ℂ → F) (hε : ε ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    invertForm (fun w => ε • invertForm g (ε * w)) z = ε⁻¹ • g (z / ε) := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  have e1 : invert (ε * invert z) = z / ε := by
    rw [invert, invert]
    field_simp
  have e2 : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero _).2 hz
  simp only [invertForm, e1]
  rw [← smul_one_smul ℂ ε, smul_smul, smul_smul, ← smul_one_smul ℂ ε⁻¹]
  congr 1
  rw [invert, map_mul, map_div₀, Complex.conj_ofReal, map_neg, map_one, Complex.real_smul, mul_one,
    Complex.real_smul, mul_one, Complex.ofReal_inv]
  field_simp

/-- Beyond the cut-off, translation at the neck solves the equation. -/
theorem IsCap.operator_neckVariation (h : C.IsCap r) (hR : C.IsStatic R) {z : ℂ}
    (hz : 2 * R < ‖z‖) : C.operator (neckVariation r R) z = 0 := by
  by_cases hu : z ∈ upperHalf
  · have h1 : neckVariation r R =ᶠ[𝓝 z] fun _ => r := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw using
        neckVariation_of_ge hR.1 (le_of_lt hw)
    rw [operator, dbarOperator_congr_within hu rfl (h1.filter_mono nhdsWithin_le_nhds),
      dbarOperator_apply _ _ hu]
    simp [h.potential_radial hR hu (by linarith [hR.1])]
  · exact if_neg fun h => hu h.1

/-- The section over the neck vanishes at its ends. -/
private theorem neck_eq_zero (hR : 0 < R) (hR' : 0 < R') (hε : 0 < ε) {z : ℂ}
    (hz : ‖invert z‖ ≤ R' ∨ ‖z‖ ≤ R * ε) : (upperHalf.indicator fun z =>
      Real.smoothTransition (‖invert z‖ / R' - 1) • neckVariation r R (z / ε)) z = 0 := by
  refine indicator_apply_eq_zero.2 fun _ => ?_
  rcases hz with hz | hz
  · rw [Real.smoothTransition.zero_of_nonpos, zero_smul]
    rwa [sub_nonpos, div_le_one hR']
  · rw [neckVariation_of_le hR, smul_zero]
    rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, div_le_iff₀ hε]

namespace IsOpposite

variable (h : C.IsOpposite C' R) (h' : C'.IsOpposite C R') (hε : 0 < ε) (hR : 2 * √ε * R < 1)
  (hR' : 2 * √ε * R' < 1)
include h h' hε hR hR'

/-- The boundary conditions of the glued disc in the coordinate `-ε / z`. -/
theorem closedFrame_turned {s : ℝ} (hs : s ≠ 0) :
    closedFrame C' C ε s = closedFrame C C' ε (ε * (-1 / s)) := by
  have h0 : 0 < √ε := Real.sqrt_pos.2 hε
  have hs0 : 0 < |s| := abs_pos.2 hs
  have h1 : |ε * (-1 / s)| = ε / |s| := by
    rw [abs_mul, abs_of_pos hε, abs_div, abs_neg, abs_one, mul_one_div]
  rcases le_total |s| √ε with h2 | h2
  · have h3 {x : ℝ} (hx : 0 < x) (hx' : 2 * √ε * x < 1) : |s| * x ≤ 1 := by nlinarith
    rw [h'.closedFrame_of_le hε hR'.le (h3 h'.isStatic.1 hR'), h.closedFrame_of_ge hε hR.le (by
      rw [h1, le_div_iff₀ hs0, mul_assoc, mul_comm R]
      exact mul_le_of_le_one_right hε.le (h3 h.isStatic.1 hR))]
    congr 1
    field_simp
  · have h3 {x : ℝ} (hx : 0 < x) (hx' : 2 * √ε * x < 1) : ε * x ≤ |s| := by
      nlinarith [Real.mul_self_sqrt hε.le]
    rw [h'.closedFrame_of_ge hε hR'.le (h3 h'.isStatic.1 hR'), h.closedFrame_of_le hε hR.le (by
      rw [h1, div_mul_eq_mul_div, div_le_one hs0]
      exact h3 h.isStatic.1 hR)]
    congr 1
    field_simp

/-- The terms of order zero of the glued disc in the coordinate `-ε / z`. -/
theorem closedPotential_turned {z : ℂ} (hz : z ∈ upperHalf) (hz0 : z ≠ 0) :
    closedPotential C' C ε z = invertForm (fun w => ε • closedPotential C C' ε (ε * w)) z := by
  have h0 : 0 < √ε := Real.sqrt_pos.2 hε
  have hs0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h1 : ‖ε * invert z‖ = ε / ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, norm_invert, div_eq_mul_inv]
  have hu : ε * invert z ∈ upperHalf := by
    rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
    exact mul_nonneg hε.le (invert_mem_upperHalf hz)
  rw [invertForm]
  rcases le_total ‖z‖ √ε with h2 | h2
  · have h3 {x : ℝ} (hx : 0 < x) (hx' : 2 * √ε * x < 1) : ‖z‖ * x ≤ 1 := by nlinarith
    rw [h'.closedPotential_of_le hε hR'.le hz (h3 h'.isStatic.1 hR'),
      h.closedPotential_of_ge hε hR.le hu (by
        rw [h1, le_div_iff₀ hs0, mul_assoc, mul_comm R]
        exact mul_le_of_le_one_right hε.le (h3 h.isStatic.1 hR))]
    exact (invertForm_scaled C'.potential hε.ne' hz0).symm
  · have h3 {x : ℝ} (hx : 0 < x) (hx' : 2 * √ε * x < 1) : ε * x ≤ ‖z‖ := by
      nlinarith [Real.mul_self_sqrt hε.le]
    rw [h'.closedPotential_of_ge hε hR'.le hz (h3 h'.isStatic.1 hR'),
      h.closedPotential_of_le hε hR.le hu (by
        rw [h1, div_mul_eq_mul_div, div_le_one hs0]
        exact h3 h.isStatic.1 hR), invertForm, mul_div_cancel_left₀ _ hε',
      smul_inv_smul₀ hε.ne']

/-- **Translation at the neck** by one operator is translation back by the other one, up to a
section over the neck. -/
theorem dbarOperator_neck_turned (hC : C.IsCap r) (hC' : C'.IsCap r) {z : ℂ} (hz : z ∈ upperHalf) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) (closedPotential C' C ε)
        (upperHalf.indicator fun z =>
          Real.smoothTransition (‖invert z‖ / R' - 1) • neckVariation r R (z / ε)) z =
      ε⁻¹ • C'.operator (neckVariation r R) (z / ε) +
        invertForm (C.operator (neckVariation r R')) z := by
  have h0 : 0 < √ε := Real.sqrt_pos.2 hε
  have hR0 := h.isStatic.1
  have hR0' := h'.isStatic.1
  rcases le_or_gt ‖z‖ √ε with h2 | h2
  · have h3 : ‖z‖ * (2 * R') < 1 := by nlinarith
    have e1 : invertForm (C.operator (neckVariation r R')) z = 0 := by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [invertForm]
      · rw [invertForm, hC.operator_neckVariation h'.isStatic_turned, smul_zero]
        rwa [norm_invert, lt_inv_comm₀ (by positivity) (norm_pos_iff.2 hz0), ← one_div,
          lt_div_iff₀ (by positivity)]
    have e2 := dbarOperator_comp_affine (inv_pos.2 hε) (β := 0) (x := (Fin.elim0 : Fin 0 → ℝ))
      (y := Fin.elim0) (fun i => i.elim0) C'.potential (neckVariation r R) z
    have e3 (w : ℂ) : ((ε⁻¹ : ℝ) : ℂ) * w + (0 : ℝ) = w / ε := by
      push_cast
      ring
    simp only [e3] at e2
    rw [e1, add_zero, operator, ← e2]
    refine dbarOperator_congr_within hz (h'.closedPotential_of_le hε hR'.le hz (by nlinarith)) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (continuous_norm.mul_const (2 * R')) continuous_const).mem_nhds h3)] with w hw hw'
    rw [indicator_of_mem hw]
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [zero_div, neckVariation_of_le hR0 (by simpa using hR0.le), smul_zero]
    · rw [Real.smoothTransition.one_of_one_le, one_smul]
      rw [le_sub_iff_add_le, le_div_iff₀ hR0', norm_invert, one_add_one_eq_two,
        le_inv_comm₀ (by positivity) (norm_pos_iff.2 hw0), ← one_div, le_div_iff₀ (by positivity)]
      exact le_of_lt hw'
  · have h3 : 2 * R < ‖z‖ / ε := by
      rw [lt_div_iff₀ hε]
      nlinarith [Real.mul_self_sqrt hε.le]
    have hz0 : z ≠ 0 := norm_pos_iff.1 (h0.trans h2)
    have e1 : C'.operator (neckVariation r R) (z / ε) = 0 :=
      hC'.operator_neckVariation h.isStatic_turned (by
        rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le])
    rw [e1, smul_zero, zero_add, operator, invertForm_dbarOperator hz hz0
      ((contDiff_neckVariation hR0').differentiable (by simp) _).differentiableWithinAt]
    refine dbarOperator_congr_within hz (h'.closedPotential_of_ge hε hR'.le hz ?_) ?_
    · nlinarith [Real.mul_self_sqrt hε.le]
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const (continuous_norm.div_const ε)).mem_nhds h3)] with w hw hw'
      rw [indicator_of_mem hw, neckVariation_of_ge hR0, neckVariation]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact le_of_lt hw'

omit hR in
/-- The section over the neck is smooth, vanishes at its ends and is tangent at the boundary. -/
theorem neck_turned_mem (hC' : C'.IsCap r) :
    let S : ℂ → Vec := upperHalf.indicator fun z =>
      Real.smoothTransition (‖invert z‖ / R' - 1) • neckVariation r R (z / ε)
    ContDiffOn ℝ ∞ S upperHalf ∧ (∀ z ∉ upperHalf, S z = 0) ∧
      (∃ L : ℝ, ∀ z ∈ upperHalf, L ≤ ‖z‖ → S z = 0) ∧
        ∀ s : ℝ, S s ∈ (closedFrame C' C ε s).range := by
  intro S
  have hR0 := h.isStatic.1
  have hR0' := h'.isStatic.1
  have hS (z : ℂ) (hz : ‖invert z‖ ≤ R' ∨ ‖z‖ ≤ R * ε) : S z = 0 := neck_eq_zero hR0 hR0' hε hz
  refine ⟨fun z hz => ?_, fun z hz => indicator_of_notMem hz _,
    ⟨R'⁻¹, fun z _ hz => hS z (.inl ?_)⟩, fun s => ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz0
    · refine (contDiffWithinAt_const (c := (0 : Vec))).congr_of_eventuallyEq ?_
        (hS 0 (.inr (by simpa using (mul_pos hR0 hε).le)))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ)
        (mul_pos hR0 hε))] with w hw using hS w (.inr (by simpa using hw))
    · have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => Real.smoothTransition (‖invert z‖ / R' - 1) •
          neckVariation r R (z / ε)) z :=
        (Real.smoothTransition.contDiff.contDiffAt.comp z ((((contDiffAt_norm ℝ
          (invert_ne_zero hz0)).comp z (contDiffAt_invert hz0)).div_const R').sub
            contDiffAt_const)).smul
          ((contDiff_neckVariation hR0).comp (contDiff_id.div_const (ε : ℂ))).contDiffAt
      exact h1.contDiffWithinAt.congr (fun w hw => indicator_of_mem hw _) (indicator_of_mem hz _)
  · rw [norm_invert]
    exact inv_le_of_inv_le₀ hR0' hz
  · by_cases h1 : ‖invert s‖ ≤ R' ∨ ‖(s : ℂ)‖ ≤ R * ε
    · exact hS s h1 ▸ zero_mem _
    obtain ⟨h1, h2⟩ := not_or.1 h1
    rw [not_le, norm_invert, Complex.norm_real, Real.norm_eq_abs] at h1
    rw [not_le, Complex.norm_real, Real.norm_eq_abs] at h2
    have h3 : 0 < |s| := (mul_pos hR0 hε).trans h2
    have h4 := hC'.radial_mem_range h.isStatic_turned (s := s / ε) (by
      rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
      exact h2.le)
    rw [← h'.closedFrame_of_le hε hR'.le (by
      rw [lt_inv_comm₀ hR0' h3, ← one_div, lt_div_iff₀ hR0'] at h1
      exact h1.le)] at h4
    have hu : (s : ℂ) ∈ upperHalf := (Complex.ofReal_im s).ge
    rw [show S s = _ from indicator_of_mem hu _, neckVariation]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h4)

end IsOpposite

/-- Equations that are read along a map. -/
theorem comp_mem_discForms {k : ℕ} {x : Fin k → ℝ} {q : (ℂ → Vec) → ℝ} {f : ℂ →₀ (Vec →L[ℝ] ℝ)}
    {g : ℂ → ℂ} (hg : ∀ z ∈ f.support, g z ∈ puncturedHalf x)
    (hq : ∀ ξ, q ξ = f.sum fun z ℓ => ℓ (ξ z)) : (fun ξ => q fun z => ξ (g z)) ∈ discForms x := by
  rw [show (fun ξ => q fun z => ξ (g z)) = ∑ z ∈ f.support, fun ξ : ℂ → Vec => f z (ξ (g z)) from
    funext fun ξ => by rw [hq, Finsupp.sum, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun z hz => Submodule.subset_span ⟨g z, hg z hz, f z, rfl⟩

/-- **The glued disc in the coordinate `-ε / z`.** -/
theorem IsNeck.hasClosedSign_turned {ρ ρ' : ℝ} {Θ Θ' : ℂ → Vec →L[ℂ] Vec}
    (h : C.IsNeck C' r R ρ Θ) (h' : C'.IsNeck C r R' ρ' Θ') (hε : 0 < ε) (hε1 : √ε ≤ 1)
    (hR : 2 * √ε * R < 1) (hR' : 2 * √ε * R' < 1) {κ : ℤˣ}
    (hκ : (C.toProblem.closedStar C' r R ε (closedFrame C C' ε) (closedPotential C C'
      ε)).HasClosedSign κ) :
    (C'.toProblem.closedStar C r R' ε (closedFrame C' C ε) (closedPotential C' C ε)).HasClosedSign
      (-((-1) ^ C.index * κ)) := by
  have hs := h.isOpposite.isClosedStar h.isCap.isFramed.1 h.isCap.isFramed.2.2.1
    h.isCap_turned.isFramed hε le_rfl le_rfl (by simpa using hε1) (by simpa [mul_assoc] using hR.le)
  have hs' := h'.isOpposite.isClosedStar h'.isCap.isFramed.1 h'.isCap.isFramed.2.2.1
    h'.isCap_turned.isFramed hε le_rfl le_rfl (by simpa using hε1)
    (by simpa [mul_assoc] using hR'.le)
  have h3 := hκ.affine hε 0
  obtain ⟨f, hf, hQ⟩ := h.exists_form
  obtain ⟨f', hf', hQ'⟩ := h'.exists_form
  set E := C.toProblem.closedStar C' r R ε (closedFrame C C' ε) (closedPotential C C' ε)
  set E' := C'.toProblem.closedStar C r R' ε (closedFrame C' C ε) (closedPotential C' C ε)
  have hi (j : Fin 1) : E.image j = invertForm (C'.operator (neckVariation r R)) := by
    change Fin (0 + 1) at j
    induction j using Fin.addCases with
    | left j => exact j.elim0
    | right j => exact C.toProblem.closedStar_image_natAdd ..
  have hi' (j : Fin 1) : E'.image j = invertForm (C.operator (neckVariation r R')) := by
    change Fin (0 + 1) at j
    induction j using Fin.addCases with
    | left j => exact j.elim0
    | right j => exact C'.toProblem.closedStar_image_natAdd ..
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hq (i : Fin C.index) (ξ : ℂ → Vec) :
      E.form (Fin.castAdd C'.index i) ξ = C.forms i fun z => ξ (ε * z) :=
    C.toProblem.closedStar_form_castAdd ..
  have hq₂ (i : Fin C'.index) (ξ : ℂ → Vec) :
      E.form (Fin.natAdd C.index i) ξ = C'.forms i fun z => ξ (invert z) :=
    C.toProblem.closedStar_form_natAdd ..
  have hq' (i : Fin C'.index) (ξ : ℂ → Vec) :
      E'.form (Fin.castAdd C.index i) ξ = C'.forms i fun z => ξ (ε * z) :=
    C'.toProblem.closedStar_form_castAdd ..
  have hq₂' (i : Fin C.index) (ξ : ℂ → Vec) :
      E'.form (Fin.natAdd C'.index i) ξ = C.forms i fun z => ξ (invert z) :=
    C'.toProblem.closedStar_form_natAdd ..
  have hL (i : Fin C.index) (ξ : ℂ → Vec) :
      (E.affine ε 0).form (Fin.castAdd C'.index i) ξ = C.forms i ξ := by
    refine (hq i _).trans (congrArg (C.forms i) (funext fun z => ?_))
    simp [hε']
  have hL' (i : Fin C'.index) (ξ : ℂ → Vec) :
      (E.affine ε 0).form (Fin.natAdd C.index i) ξ = C'.forms i fun z => ξ (invert z / ε) := by
    refine (hq₂ i _).trans (congrArg (C'.forms i) (funext fun z => ?_))
    simp
  have hz0 {z : ℂ} {ρ : ℝ} (hz : 1 ≤ ρ * ‖z‖) : z ≠ 0 := fun h => by
    simp [h, not_le.2 one_pos] at hz
  have hdiv {z : ℂ} : z / ε ∈ upperHalf ↔ z ∈ upperHalf := by
    rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im, le_div_iff₀ hε, zero_mul]
    rfl
  have hforms (i : Fin (C.index + C'.index)) :
      (E.affine ε 0).form i ∈ discForms fun _ : Fin 1 => (0 : ℝ) := by
    have hm {q q' : (ℂ → Vec) → ℝ} (h : ∀ ξ, q ξ = q' ξ)
        (h' : q' ∈ discForms fun _ : Fin 1 => (0 : ℝ)) : q ∈ discForms fun _ : Fin 1 => (0 : ℝ) :=
      (funext h : q = q') ▸ h'
    induction i using Fin.addCases with
    | left i =>
      exact hm (hL i) (comp_mem_discForms (g := fun z => z)
        (fun z hz => mem_puncturedHalf_zero.2 ⟨(hf' i z hz).1, hz0 (hf' i z hz).2.2⟩) (hQ' i))
    | right i =>
      exact hm (hL' i) (comp_mem_discForms (fun z h => mem_puncturedHalf_zero.2
        ⟨hdiv.2 (invert_mem_upperHalf (hf i z h).1),
          div_ne_zero (invert_ne_zero (hz0 (hf i z h).2.2)) hε'⟩) (hQ i))
  have hop : ContDiffOn ℝ ∞ (C'.operator (neckVariation r R)) upperHalf := by
    have := contDiffOn_dbarOperator (x := (Fin.elim0 : Fin 0 → ℝ))
      (puncturedHalf_elim0 ▸ h.isCap_turned.isFramed.2.2.1)
      (contDiff_neckVariation (r := r) h.isOpposite.isStatic.1).contDiffOn
    rwa [puncturedHalf_elim0] at this
  have h4 := h3.turned (F := closedFrame C' C ε) (B := closedPotential C' C ε)
    (ψ := fun _ z => ε⁻¹ • C'.operator (neckVariation r R) (z / ε))
    (hs.contDiff_frame.continuous.comp (by fun_prop)).continuousAt
    ((hs.contDiffOn_potential.comp (by fun_prop) fun z hz => by
      simpa [upperHalf] using mul_nonneg hε.le hz).const_smul ε) hforms
    hs'.contDiff_frame.continuous.continuousAt
    (fun s hs => (h.isOpposite.closedFrame_turned h'.isOpposite hε hR hR' hs).trans
      (congrArg (closedFrame C C' ε) (add_zero _).symm)) hs'.contDiffOn_potential
    (fun z hz hz0 => (h.isOpposite.closedPotential_turned h'.isOpposite hε hR hR' hz hz0).trans (by
      simp only [EndProblem.affine, Complex.ofReal_zero, add_zero]
      rfl))
    (fun _ => (hop.comp (by fun_prop) fun z => hdiv.2).const_smul ε⁻¹) (fun _ z hz =>
      smul_eq_zero_of_right _ (if_neg fun h => hz (hdiv.1 h.1))) fun j z hz hz0 => by
      refine (invertForm_scaled _ hε.ne' hz0).symm.trans
        (congrArg (invertForm · z) (funext fun w => congrArg (ε • ·) ?_))
      rw [← hi j, Complex.ofReal_zero, add_zero]
  set E₂ := (E.affine ε 0).turned (closedFrame C' C ε) (closedPotential C' C ε) fun _ z =>
    ε⁻¹ • C'.operator (neckVariation r R) (z / ε)
  have hT (i : Fin C.index) (ξ : ℂ → Vec) :
      E₂.form (Fin.castAdd C'.index i) ξ = C.forms i fun z => ξ (invert z) :=
    hL i fun z => ξ (invert z)
  have hT' (i : Fin C'.index) (ξ : ℂ → Vec) :
      E₂.form (Fin.natAdd C.index i) ξ = C'.forms i fun z => ξ (ε * z) := by
    refine (hL' i fun z => ξ (invert z)).trans ?_
    rw [hQ, hQ]
    refine Finset.sum_congr rfl fun z hz => congrArg (fun w => f i z (ξ w)) ?_
    have := hz0 (hf i z hz).2.2
    rw [invert, invert]
    field_simp
  obtain ⟨hS₁, hS₂, hS₃, hS₄⟩ := h.isOpposite.neck_turned_mem h'.isOpposite hε hR' h.isCap_turned
  set S : ℂ → Vec := upperHalf.indicator fun z =>
    Real.smoothTransition (‖invert z‖ / R' - 1) • neckVariation r R (z / ε)
  have h5 := h4.of_equiv (E' := E') (hs'.mem_closedPotentials h'.isCap_turned.isFramed.2.2.1) rfl
    (fun _ _ => rfl) rfl (Equiv.refl _) (add_comm C'.index C.index)
    (finAddFlip (m := C'.index) (n := C.index)) (c := fun _ => -1) (S := fun _ => S)
    (fun _ => ⟨hS₁, hS₂, hS₃, hS₄⟩) (fun i _ => ?_) (fun j => funext fun z => ?_) fun i ξ => ?_
  · have h7 : Equiv.Perm.sign ((finAddFlip (m := C'.index) (n := C.index)).trans
      (finCongr (add_comm C'.index C.index).symm)) = (-1) ^ (C'.index * C.index) :=
        sign_finSumFinEquiv_sumComm rfl (add_comm _ _) rfl
    have h8 (a b : ℕ) (hab : a + b = 4) : (-1 : ℤˣ) ^ (b * a) = (-1) ^ a := by
      have ha : a ≤ 4 := by omega
      obtain rfl : b = 4 - a := by omega
      interval_cases a <;> rfl
    have h9 : ∏ _ : Fin E'.unknowns, (-1 : ℤˣ) = -1 := Fin.prod_univ_one _
    have h10 : Equiv.Perm.sign ((Equiv.refl (Fin E'.unknowns)).trans (finCongr rfl)) = 1 :=
      Equiv.Perm.sign_refl
    refine (congrArg E'.HasClosedSign ((congrArg (_ * ·) (h7.trans (h8 _ _ h.index_add))).trans
      ((congrArg₂ (fun a b => κ * a * b * (-1) ^ C.index) h9 h10).trans ?_))).mp h5
    rw [mul_one, mul_neg_one, neg_mul, mul_comm]
  · change Fin (C.index + C'.index) at i
    have hR0 := h.isOpposite.isStatic.1
    have hR0' := h'.isOpposite.isStatic.1
    induction i using Fin.addCases with
    | left i =>
      refine (hT i S).trans ((hQ' i _).trans (Finset.sum_eq_zero fun z hz =>
        (congrArg (f' i z) (neck_eq_zero hR0 hR0' hε (.inl ?_))).trans (map_zero _)))
      rw [invert_invert (hz0 (hf' i z hz).2.2)]
      exact (hf' i z hz).2.1
    | right i =>
      refine (hT' i S).trans ((hQ i _).trans (Finset.sum_eq_zero fun z hz =>
        (congrArg (f i z) (neck_eq_zero hR0 hR0' hε (.inr ?_))).trans (map_zero _)))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf i z hz).2.1 hε.le
  · refine (congrFun (hi' j) z).trans ?_
    change _ = (((-1 : ℤˣ) : ℤ) : ℝ) • (ε⁻¹ • C'.operator (neckVariation r R) (z / ε)) +
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) (closedPotential C' C ε) S z
    by_cases hu : z ∈ upperHalf
    · rw [h.isOpposite.dbarOperator_neck_turned h'.isOpposite hε hR hR' h.isCap h.isCap_turned hu]
      simp
    · have h6 : C'.operator (neckVariation r R) (z / ε) = 0 := if_neg fun h => hu (hdiv.1 h.1)
      have h7 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) (closedPotential C' C ε) S z = 0 :=
        if_neg fun h => hu h.1
      rw [h6, h7, smul_zero, smul_zero, add_zero]
      refine smul_eq_zero_of_right _ (if_neg fun h4 => hu ?_)
      rw [← invert_invert (z := z) fun h5 => hu (by simp [h5, upperHalf])]
      exact invert_mem_upperHalf h4.1
  · change Fin (C'.index + C.index) at i
    induction i using Fin.addCases with
    | left i =>
      exact (hq' i ξ).trans ((hT' i ξ).symm.trans
        (congrArg (E₂.form · ξ) (finAddFlip_apply_castAdd i _).symm))
    | right i =>
      exact (hq₂' i ξ).trans ((hT i ξ).symm.trans
        (congrArg (E₂.form · ξ) (finAddFlip_apply_natAdd i _).symm))

/-- **The signs of the two glued discs.** -/
theorem HasGluedSign.symm {ρ ρ' : ℝ} {Θ Θ' : ℂ → Vec →L[ℂ] Vec} {κ : ℤˣ}
    (hκ : C.HasGluedSign C' r R κ) (h : C.IsNeck C' r R ρ Θ) (h' : C'.IsNeck C r R' ρ' Θ') :
    C'.HasGluedSign C r R' (-((-1) ^ C.index * κ)) := by
  obtain ⟨κ', hκ'⟩ := h'.exists_hasGluedSign
  obtain ⟨ε₁, hε₁, h1⟩ := hκ.exists_hasClosedSign h.isCap h.isCap_turned h.isOpposite
  obtain ⟨ε₂, hε₂, h2⟩ := hκ'.exists_hasClosedSign h'.isCap h'.isCap_turned h'.isOpposite
  have h0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < ε₁ ∧ ε < ε₂ ∧ √ε < 1 ∧ 2 * √ε * R < 1 ∧ 2 * √ε * R' < 1 := by
    refine .and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₁)) (.and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₂)) (.and ?_ (.and ?_ ?_))) <;>
    exact ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const one_pos
  obtain ⟨ε, ⟨hε1, hε2, hε', hR, hR'⟩, hε⟩ := (h0.and self_mem_nhdsWithin).exists
  have h3 := h.hasClosedSign_turned h' hε hε'.le hR hR' (h1 ε ⟨hε, hε1⟩)
  obtain ⟨Φ, hΦ⟩ := h3.1
  rwa [← Units.ext (((h2 ε ⟨hε, hε2⟩).2 Φ hΦ).unique (h3.2 Φ hΦ))]

end KnotContact.EndOperator

end
