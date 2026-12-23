/-
The strip coordinate of a map near a positive end.
-/
import Canon.KnotContact.LinkDisc
import Canon.Lemmas.KnotContact.HalfPlane.StripBound
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic

/-!
# The strip coordinate near a positive end

A map that tends to the cylinder over a segment of the Reeb flow has, near the end, the coordinate
of the strip up to a constant and an error that decays, and up to a small contraction.

## Main results

* `KnotContact.exists_cylinderCoordinate`
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The logarithm of the norm is Lipschitz off the origin. -/
theorem abs_log_norm_sub_le {E : Type*} [NormedAddCommGroup E] {a : ℝ} (ha : 0 < a) {v v' : E}
    (hv : a ≤ ‖v‖) (hv' : a ≤ ‖v'‖) : |Real.log ‖v‖ - Real.log ‖v'‖| ≤ a⁻¹ * ‖v - v'‖ := by
  have key : ∀ {v v' : E}, a ≤ ‖v‖ → a ≤ ‖v'‖ →
      Real.log ‖v‖ - Real.log ‖v'‖ ≤ a⁻¹ * ‖v - v'‖ := fun {v v'} hv hv' => by
    have h' := ha.trans_le hv'
    rw [← Real.log_div (ha.trans_le hv).ne' h'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hv) h')).trans ?_
    rw [div_sub_one h'.ne', inv_mul_eq_div]
    exact div_le_div₀ (norm_nonneg _) (norm_sub_norm_le v v') ha hv'
  exact abs_sub_le_iff.2 ⟨key hv hv', (key hv' hv).trans_eq (by rw [norm_sub_rev])⟩

section Cylinder

variable {x : Phase} {T a : ℝ}

/-- The coordinate of a point near a translate of the cylinder. -/
theorem cylinderCoordinate_eq (hx : ‖x.2‖ = 1) (hT : 0 < T) {w : ℂ} {y g : Phase}
    (h1 : y.1 = (flowCylinder x T w).1 + g.1)
    (h2 : y.2 = Real.exp (T / Real.pi * w.re) • (a • x.2 + g.2)) (h0 : a • x.2 + g.2 ≠ 0) :
    cylinderCoordinate x T y =
      w + (Real.pi / T : ℝ) * (Real.log ‖a • x.2 + g.2‖ + ⟪g.1, x.2⟫ * Complex.I) := by
  have hw : (w.re : ℂ) + w.im * Complex.I = w := Complex.re_add_im w
  have h : ⟪y.1 - x.1, x.2⟫ = w.im / Real.pi * T + ⟪g.1, x.2⟫ := by
    rw [h1, flowCylinder, add_sub_right_comm, add_sub_cancel_left, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
  rw [cylinderCoordinate, h, h2, norm_smul, Real.norm_eq_abs, Real.abs_exp,
    Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 h0), Real.log_exp]
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  conv_rhs => rw [← hw]
  field_simp
  ring

/-- The coordinate depends on the distance to the cylinder like a Lipschitz function. -/
theorem norm_coordinate_sub_le (hx : ‖x.2‖ = 1) (hT : 0 < T) (ha : 0 < a) {g g' : Phase}
    (hg : ‖g‖ ≤ a / 2) (hg' : ‖g'‖ ≤ a / 2) :
    ‖((Real.pi / T : ℝ) * (Real.log ‖a • x.2 + g.2‖ + ⟪g.1, x.2⟫ * Complex.I) : ℂ) -
      (Real.pi / T : ℝ) * (Real.log ‖a • x.2 + g'.2‖ + ⟪g'.1, x.2⟫ * Complex.I)‖ ≤
      Real.pi / T * ((a / 2)⁻¹ + 1) * ‖g - g'‖ := by
  have hle : ∀ {g : Phase}, ‖g‖ ≤ a / 2 → a / 2 ≤ ‖a • x.2 + g.2‖ := fun {g} hg => by
    have h := norm_sub_le_norm_add (a • x.2) g.2
    rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos ha] at h
    linarith [(norm_snd_le g).trans hg]
  have h1 := abs_log_norm_sub_le (half_pos ha) (hle hg) (hle hg')
  rw [add_sub_add_left_eq_sub] at h1
  have h2 : |⟪g.1, x.2⟫ - ⟪g'.1, x.2⟫| ≤ ‖g - g'‖ := by
    rw [← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hx, mul_one]
    exact norm_fst_le (g - g')
  have h3 : ‖g.2 - g'.2‖ ≤ ‖g - g'‖ := norm_snd_le (g - g')
  have hpos : 0 < Real.pi / T := div_pos Real.pi_pos hT
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  rw [add_sub_add_comm, ← sub_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, add_mul, one_mul]
  exact add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) h2

/-- The direction of a covector near a multiple of a unit one. -/
theorem norm_direction_sub_le {e v : Space} (he : ‖e‖ = 1) (ha : 0 < a) (hv : a / 2 ≤ ‖v‖) :
    ‖‖v‖⁻¹ • v - e‖ ≤ 4 / a * ‖v - a • e‖ := by
  have hv0 : 0 < ‖v‖ := (half_pos ha).trans_le hv
  have h1 : ‖v‖⁻¹ • v - e = ‖v‖⁻¹ • ((v - a • e) + (a - ‖v‖) • e) := by
    rw [sub_smul, sub_add_sub_cancel, smul_sub, smul_smul, inv_mul_cancel₀ hv0.ne', one_smul]
  have h2 : |a - ‖v‖| ≤ ‖v - a • e‖ := by
    have h := abs_norm_sub_norm_le (a • e) v
    rwa [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ha, norm_sub_rev] at h
  rw [h1, norm_smul, norm_inv, norm_norm]
  have h3 : ‖(v - a • e) + (a - ‖v‖) • e‖ ≤ 2 * ‖v - a • e‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    linarith
  have h4 : ‖v‖⁻¹ ≤ 2 / a := (inv_anti₀ (half_pos ha) hv).trans_eq (inv_div _ _)
  refine (mul_le_mul h4 h3 (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end Cylinder

/-- A map of the half plane is differentiable in the coordinate of the strip at its end. -/
theorem differentiableWithinAt_comp_exp {u : ℂ → Phase} {R₀ : ℝ}
    (hu : ContDiffOn ℝ ∞ u {z | 0 ≤ z.im ∧ R₀ ≤ ‖z‖}) {w : ℂ} (hw : w ∈ endStrip)
    (hr : Real.log (max R₀ 1) < w.re) :
    DifferentiableWithinAt ℝ (fun v => u (Complex.exp v)) endStrip w := by
  set t : Set ℂ := endStrip ∩ {v | Real.log (max R₀ 1) < v.re}
  have hmaps : MapsTo Complex.exp t {z | 0 ≤ z.im ∧ R₀ ≤ ‖z‖} := by
    rintro v ⟨⟨h1, h2⟩, hv⟩
    refine ⟨?_, ?_⟩
    · rw [Complex.exp_im]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi h1 h2)
    · rw [Complex.norm_exp]
      refine (le_max_left R₀ 1).trans ?_
      rw [← Real.exp_log (zero_lt_one.trans_le (le_max_right R₀ 1))]
      exact Real.exp_le_exp.2 (le_of_lt hv)
  have h : DifferentiableWithinAt ℝ (u ∘ Complex.exp) t w :=
    ((hu.differentiableOn (by simp)) _ (hmaps ⟨hw, hr⟩)).comp w
      (Complex.hasDerivAt_exp w).complexToReal_fderiv.differentiableAt.differentiableWithinAt hmaps
  exact h.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hr)))

theorem differentiable_flowCylinder (x : Phase) (T : ℝ) : Differentiable ℝ (flowCylinder x T) := by
  have h1 : Differentiable ℝ fun w : ℂ => w.im / Real.pi * T := by
    simp only [div_eq_mul_inv]
    exact (Complex.imCLM.differentiable.mul_const _).mul_const _
  have h2 : Differentiable ℝ fun w : ℂ => Real.exp (T / Real.pi * w.re) :=
    (Complex.reCLM.differentiable.const_mul _).exp
  exact ((differentiable_const _).add (h1.smul_const _)).prodMk (h2.smul_const _)

/-- **Near an end the coordinate** of the cylinder is that of the strip up to a constant and an
error that decays, and up to a small contraction. -/
theorem exists_cylinderCoordinate {u : ℂ → Phase} {x : Phase} {T : ℝ} (hx : ‖x.2‖ = 1)
    (hT : 0 < T) {R₀ : ℝ} (hu : ContDiffOn ℝ ∞ u {z | 0 ≤ z.im ∧ R₀ ≤ ‖z‖})
    (h : IsAsymptoticToCylinder u 0 1 (flowCylinder x T)) :
    ∃ b C δ R : ℝ, 0 < δ ∧ ∀ w ∈ endStrip, R ≤ w.re →
      (u (Complex.exp w)).2 ≠ 0 ∧
      ‖cylinderCoordinate x T (u (Complex.exp w)) - w - b‖ ≤ C * Real.exp (-δ * w.re) ∧
      ‖(u (Complex.exp w)).1 - (flowCylinder x T w).1‖ ≤ C * Real.exp (-δ * w.re) ∧
      ‖‖(u (Complex.exp w)).2‖⁻¹ • (u (Complex.exp w)).2 - x.2‖ ≤ C * Real.exp (-δ * w.re) ∧
      ∀ w' ∈ endStrip, R ≤ w'.re →
        ‖cylinderCoordinate x T (u (Complex.exp w)) - cylinderCoordinate x T (u (Complex.exp w')) -
          (w - w')‖ ≤ 1 / 2 * ‖w - w'‖ := by
  obtain ⟨a, ha, h⟩ := h
  set g : ℂ → Phase := fun w => ((u ((0 : ℝ) + Complex.exp w)).1 - (flowCylinder x T w).1,
    ‖(flowCylinder x T w).2‖⁻¹ • ((u ((0 : ℝ) + Complex.exp w)).2 - a • (flowCylinder x T w).2))
  obtain ⟨δ, hδ, C, R₁, hC⟩ := h 0
  obtain ⟨δ', hδ', C', R₂, hC'⟩ := h 1
  simp only [one_mul, norm_iteratedFDerivWithin_zero] at hC hC'
  have hnorm : ∀ w, ‖(flowCylinder x T w).2‖ = Real.exp (T / Real.pi * w.re) := fun w => by
    rw [flowCylinder, norm_smul, hx, mul_one, Real.norm_eq_abs, Real.abs_exp]
  have hfst : ∀ w, (u (Complex.exp w)).1 = (flowCylinder x T w).1 + (g w).1 := fun w => by
    simp [g]
  have hsnd : ∀ w, (u (Complex.exp w)).2 =
      Real.exp (T / Real.pi * w.re) • (a • x.2 + (g w).2) := fun w => by
    simp only [g, hnorm, Complex.ofReal_zero, zero_add]
    rw [smul_add, smul_smul _ _ ((u _).2 - _), mul_inv_cancel₀ (Real.exp_ne_zero _), one_smul,
      flowCylinder, smul_comm a, add_sub_cancel]
  set L : ℝ := Real.pi / T * ((a / 2)⁻¹ + 1)
  have hL : 0 < L := by positivity
  have hlim : ∀ {δ : ℝ}, 0 < δ → ∀ C ε : ℝ, 0 < ε →
      ∃ R, ∀ r, R ≤ r → C * Real.exp (-δ * r) ≤ ε := fun {δ} hδ C ε hε => by
    have h : Tendsto (fun r => C * Real.exp (-δ * r)) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
    rw [mul_zero] at h
    exact eventually_atTop.1 (h.eventually (eventually_le_nhds hε))
  obtain ⟨R₃, hR₃⟩ := hlim hδ C (a / 2) (half_pos ha)
  obtain ⟨R₄, hR₄⟩ := hlim hδ' C' (1 / 2 / L) (by positivity)
  set R := max (max R₁ R₂) (max (max R₃ R₄) (Real.log (max R₀ 1) + 1))
  have hR : ∀ {r : ℝ}, R ≤ r → R₁ ≤ r ∧ R₂ ≤ r ∧ R₃ ≤ r ∧ R₄ ≤ r ∧
      Real.log (max R₀ 1) + 1 ≤ r := fun {r} hr => by
    simpa only [R, max_le_iff, and_assoc] using hr
  have hsmall : ∀ w ∈ endStrip, R ≤ w.re → ‖g w‖ ≤ a / 2 := fun w hw hr =>
    (hC w hw (hR hr).1).trans (hR₃ _ (hR hr).2.2.1)
  have hge : ∀ w ∈ endStrip, R ≤ w.re → a / 2 ≤ ‖a • x.2 + (g w).2‖ := fun w hw hr => by
    have h := norm_sub_le_norm_add (a • x.2) (g w).2
    rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos ha] at h
    linarith [(norm_snd_le (g w)).trans (hsmall w hw hr)]
  have hdiff : ∀ w ∈ endStrip, R ≤ w.re → DifferentiableWithinAt ℝ g endStrip w :=
    fun w hw hr => by
    have h1 := differentiableWithinAt_comp_exp hu hw
      ((lt_add_one _).trans_le (hR hr).2.2.2.2)
    have h2 := (differentiable_flowCylinder x T w).differentiableWithinAt (s := endStrip)
    have h3 : DifferentiableWithinAt ℝ (fun v : ℂ => (Real.exp (T / Real.pi * v.re))⁻¹)
        endStrip w := by
      simp only [← Real.exp_neg]
      exact (((Complex.reCLM.differentiable.const_mul _).neg).exp w).differentiableWithinAt
    simp only [g, hnorm, Complex.ofReal_zero, zero_add]
    exact (h1.fst.sub h2.fst).prodMk (h3.smul (h1.snd.sub (h2.snd.const_smul a)))
  have hconv : Convex ℝ (endStrip ∩ {w | R ≤ w.re}) :=
    ((convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le Real.pi)).inter
      (convex_halfSpace_re_ge R)
  have hlip : ∀ w ∈ endStrip, R ≤ w.re → ∀ w' ∈ endStrip, R ≤ w'.re →
      ‖g w - g w'‖ ≤ 1 / 2 / L * ‖w - w'‖ := fun w hw hr w' hw' hr' =>
    hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := fderivWithin ℝ g endStrip)
      (fun v hv => (hdiff v hv.1 hv.2).hasFDerivWithinAt.mono inter_subset_left)
      (fun v hv => by
        rw [← norm_iteratedFDerivWithin_one g (uniqueDiffOn_endStrip v hv.1)]
        exact (hC' v hv.1 (hR hv.2).2.1).trans (hR₄ _ (hR hv.2).2.2.2.1)) ⟨hw', hr'⟩ ⟨hw, hr⟩
  have hz : ‖(0 : Phase)‖ ≤ a / 2 := by
    rw [norm_zero]
    exact (half_pos ha).le
  have hcoord : ∀ w ∈ endStrip, R ≤ w.re → _ := fun w hw hr => cylinderCoordinate_eq hx hT
    (hfst w) (hsnd w) (norm_pos_iff.1 ((half_pos ha).trans_le (hge w hw hr)))
  refine ⟨Real.pi / T * Real.log a, max C (max (L * C) (4 / a * C)), δ, R, hδ,
    fun w hw hr => ⟨?_, ?_, ?_, ?_, fun w' hw' hr' => ?_⟩⟩
  · rw [hsnd]
    exact smul_ne_zero (Real.exp_ne_zero _)
      (norm_pos_iff.1 ((half_pos ha).trans_le (hge w hw hr)))
  · have h := norm_coordinate_sub_le hx hT ha (hsmall w hw hr) hz
    have h0 : ((Real.pi / T : ℝ) * (Real.log ‖a • x.2 + (0 : Phase).2‖ +
        ⟪(0 : Phase).1, x.2⟫ * Complex.I) : ℂ) = (Real.pi / T * Real.log a : ℝ) := by
      simp [norm_smul, hx, abs_of_pos ha]
    rw [h0, sub_zero] at h
    rw [hcoord w hw hr, add_sub_cancel_left]
    refine h.trans ((mul_le_mul_of_nonneg_left (hC w hw (hR hr).1) hL.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (Real.exp_pos _).le
  · rw [hfst, add_sub_cancel_left]
    exact (norm_fst_le (g w)).trans ((hC w hw (hR hr).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  · have h := norm_direction_sub_le hx ha (hge w hw hr)
    rw [add_sub_cancel_left] at h
    rw [hsnd, norm_smul, mul_inv, smul_smul, mul_right_comm, Real.norm_eq_abs, Real.abs_exp,
      inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
    refine h.trans ((mul_le_mul_of_nonneg_left ((norm_snd_le (g w)).trans (hC w hw (hR hr).1))
      (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (Real.exp_pos _).le
  · rw [hcoord w hw hr, hcoord w' hw' hr', add_sub_add_comm, add_sub_cancel_left]
    refine (norm_coordinate_sub_le hx hT ha (hsmall w hw hr) (hsmall w' hw' hr')).trans
      ((mul_le_mul_of_nonneg_left (hlip w hw hr w' hw' hr') hL.le).trans_eq ?_)
    rw [← mul_assoc, mul_div_cancel₀ _ hL.ne']

end KnotContact

end
