import Canon.Lemmas.Hyperbolic.ClosedSurface
import Canon.Lemmas.Hyperbolic.GeometricNearness.Quotient

/-!
# A proper thick part on a closed surface

On the closed surface `Hyperbolic.ClosedSurface` the element with the matrix of the quaternion
`10 + 3 i + 6 j` moves the point `i` by `arcosh 217`, and no element but the identity moves it
less.  On its axis it moves points by `arcosh 199`, and no element moves any point less.  So the
`ε`-thick part of this compact manifold is everything exactly for `cosh ε ≤ 199`, it is neither
empty nor everything for `cosh ε = 217`, and it is empty for large `ε`.

## Main results

* `Hyperbolic.ClosedSurface.thickPart_eq_univ_iff`
* `Hyperbolic.ClosedSurface.exists_thickPart_proper`
* `Hyperbolic.ClosedSurface.exists_thickPart_eq_empty`
-/

open UpperHalfPlane Set
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic.ClosedSurface

/-- An element of `gamma` other than `1` moves `i` by at least `arcosh 217`. -/
theorem le_cosh_dist_I_smul {g : SL(2, ℝ)} (hg : g ∈ QuaternionOrder.gamma) (h1 : g ≠ 1) :
    217 ≤ Real.cosh (dist I (g • I)) := by
  obtain ⟨p, q, r, t, hq⟩ := QuaternionOrder.mem_gamma_iff.1 hg
  obtain ⟨h00, h01, h10, h11⟩ := QuaternionOrder.apply_of_eq_qmat hq
  rw [cosh_dist_I_smul, h00, h01, h10, h11]
  by_contra hlt
  have hm : r ^ 2 + t ^ 2 < 4 := by
    have h3 := QuaternionOrder.sqrt_three_mul_self
    have : ((r ^ 2 + t ^ 2 : ℤ) : ℝ) < ((4 : ℤ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hdet : (1 + 3 * p) ^ 2 + (3 * q) ^ 2 = 1 + 27 * (r ^ 2 + t ^ 2) := by
    have h := g.2
    rw [hq, QuaternionOrder.det_qmat] at h
    have h' : (((1 + 3 * p) ^ 2 + (3 * q) ^ 2 : ℤ) : ℝ) =
        ((1 + 27 * (r ^ 2 + t ^ 2) : ℤ) : ℝ) := by
      push_cast at h ⊢
      linear_combination h
    exact_mod_cast h'
  have hr : r ^ 2 ≤ 3 := by nlinarith [sq_nonneg t]
  have ht : t ^ 2 ≤ 3 := by nlinarith [sq_nonneg r]
  have r1 : -1 ≤ r := by nlinarith
  have r2 : r ≤ 1 := by nlinarith
  have t1 : -1 ≤ t := by nlinarith
  have t2 : t ≤ 1 := by nlinarith
  have q1 : -3 ≤ q := by nlinarith [sq_nonneg (1 + 3 * p)]
  have q2 : q ≤ 3 := by nlinarith [sq_nonneg (1 + 3 * p)]
  have p1 : -4 ≤ p := by nlinarith [sq_nonneg q]
  have p2 : p ≤ 3 := by nlinarith [sq_nonneg q]
  obtain ⟨hp0, hq0, hr0, ht0⟩ : p = 0 ∧ q = 0 ∧ r = 0 ∧ t = 0 := by
    revert hdet
    interval_cases r <;> interval_cases t <;> interval_cases q <;> interval_cases p <;> norm_num
  refine h1 (Subtype.ext ?_)
  rw [hq, Matrix.SpecialLinearGroup.coe_one, hp0, hq0, hr0, ht0]
  push_cast
  rw [mul_zero, add_zero, QuaternionOrder.qmat_one]

/-- The matrix of `10 + 3 i + 6 j`. -/
def element : SL(2, ℝ) :=
  ⟨QuaternionOrder.qmat 10 3 6 0, by rw [QuaternionOrder.det_qmat]; norm_num⟩

/-- The chosen quaternion lies in the group of the surface. -/
theorem element_mem : element ∈ QuaternionOrder.gamma :=
  QuaternionOrder.mem_gamma_iff.2 ⟨3, 1, 2, 0, by norm_num [element]⟩

/-- The element moves `i` by `arcosh 217`. -/
theorem cosh_dist_I_element : Real.cosh (dist I (element • I)) = 217 := by
  obtain ⟨h00, h01, h10, h11⟩ :=
    QuaternionOrder.apply_of_eq_qmat (g := element) (x := 10) (y := 3) (z := 6) (w := 0) rfl
  rw [cosh_dist_I_smul, h00, h01, h10, h11]
  linear_combination (72 : ℝ) * QuaternionOrder.sqrt_three_mul_self

/-- The element acts non-trivially. -/
theorem isometry_ne_one : slIsometry element ≠ 1 := fun h => by
  have h2 := slIsometry_apply element I
  rw [h] at h2
  have h3 : I = element • I := upperHalfPlaneIsometryEquiv.injective h2
  have := cosh_dist_I_element
  rw [← h3, dist_self, Real.cosh_zero] at this
  norm_num at this

/-- A point of the axis of the element. -/
def axisPoint : ℍ := ⟨⟨-(2 * √3), √11⟩, Real.sqrt_pos.2 (by norm_num)⟩

/-- The element moves the point on its axis by `arcosh 199`. -/
theorem cosh_dist_axisPoint_element :
    Real.cosh (dist axisPoint (element • axisPoint)) = 199 := by
  obtain ⟨h00, h01, h10, h11⟩ :=
    QuaternionOrder.apply_of_eq_qmat (g := element) (x := 10) (y := 3) (z := 6) (w := 0) rfl
  have h3 := QuaternionOrder.sqrt_three_mul_self
  have h11' : (√11 : ℝ) * √11 = 11 := Real.mul_self_sqrt (by norm_num)
  have hfix : fixQuadratic element axisPoint = ((66 : ℝ) : ℂ) := by
    rw [fixQuadratic, h00, h01, h10, h11]
    apply Complex.ext <;>
      simp only [axisPoint, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;>
      ring_nf <;> norm_num [Real.sq_sqrt]
  have him : axisPoint.im = √11 := rfl
  rw [UpperHalfPlane.cosh_dist_smul, hfix, Complex.normSq_ofReal, him, sq, h11']
  norm_num

/-- An element of `gamma` other than `1` has a trace of absolute value at least 20. -/
theorem trace_sq_ge {g : SL(2, ℝ)} (hg : g ∈ QuaternionOrder.gamma) (h1 : g ≠ 1) :
    400 ≤ (g 0 0 + g 1 1) ^ 2 := by
  obtain ⟨p, q, r, t, hq⟩ := QuaternionOrder.mem_gamma_iff.1 hg
  obtain ⟨h00, -, -, h11⟩ := QuaternionOrder.apply_of_eq_qmat hq
  have hdet : (1 + 3 * p) ^ 2 + (3 * q) ^ 2 = 1 + 27 * (r ^ 2 + t ^ 2) := by
    have h := g.2
    rw [hq, QuaternionOrder.det_qmat] at h
    have h' : (((1 + 3 * p) ^ 2 + (3 * q) ^ 2 : ℤ) : ℝ) =
        ((1 + 27 * (r ^ 2 + t ^ 2) : ℤ) : ℝ) := by
      push_cast at h ⊢
      linear_combination h
    exact_mod_cast h'
  have hx : (100 : ℤ) ≤ (1 + 3 * p) ^ 2 := by
    by_contra hlt
    have p1 : -4 < p := by nlinarith
    have p2 : p < 3 := by nlinarith
    have h3 : 3 ∣ p := by
      refine ⟨p + p ^ 2 + q ^ 2 - 3 * (r ^ 2 + t ^ 2), ?_⟩
      linarith
    obtain rfl | rfl : p = 0 ∨ p = -3 := by omega
    · obtain ⟨rfl, -, rfl, rfl⟩ :=
        QuaternionOrder.eq_zero_of_sq_add_sq_eq q 0 r t (by linarith)
      refine h1 (Subtype.ext ?_)
      rw [hq, Matrix.SpecialLinearGroup.coe_one]
      push_cast
      rw [mul_zero, add_zero, QuaternionOrder.qmat_one]
    · have hmod : ∀ a : ZMod 3, a ^ 2 ≠ 2 := by decide
      refine hmod (q : ZMod 3) ?_
      have h := congrArg (Int.cast : ℤ → ZMod 3)
        (show q ^ 2 = 3 * (r ^ 2 + t ^ 2) - 7 by linarith)
      push_cast at h
      rw [h, show (3 : ZMod 3) = 0 by decide, zero_mul]
      decide
  have hx' : (100 : ℝ) ≤ ((1 + 3 * p : ℤ) : ℝ) ^ 2 := by exact_mod_cast hx
  push_cast at hx'
  rw [h00, h11]
  linarith

/-- An element of `gamma` other than `1` moves every point by at least `arcosh 199`. -/
theorem le_cosh_dist_smul {g : SL(2, ℝ)} (hg : g ∈ QuaternionOrder.gamma) (h1 : g ≠ 1) (z : ℍ) :
    199 ≤ Real.cosh (dist z (g • z)) := by
  have htr := trace_sq_ge hg h1
  have hy := z.im_pos
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  -- `|c z² + (d - a) z - b|² = (c |z|² + (d - a) re z - b)² + ((a + d)² - 4) (im z)²`
  have key : Complex.normSq (fixQuadratic g z) =
      (g 1 0 * (z.re ^ 2 + z.im ^ 2) + (g 1 1 - g 0 0) * z.re - g 0 1) ^ 2 +
        ((g 0 0 + g 1 1) ^ 2 - 4) * z.im ^ 2 := by
    simp [fixQuadratic, Complex.normSq_apply]
    linear_combination (-4 * z.im ^ 2) * hdet
  have hle : 396 * z.im ^ 2 ≤ Complex.normSq (fixQuadratic g z) := by
    rw [key]
    nlinarith [mul_le_mul_of_nonneg_right htr (sq_nonneg z.im)]
  have : 198 ≤ Complex.normSq (fixQuadratic g z) / (2 * z.im ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [UpperHalfPlane.cosh_dist_smul]
  linarith

/-- For `ε ≥ 0` every point of the closed surface is `ε`-thick exactly when `cosh ε ≤ 199`. -/
theorem thickPart_eq_univ_iff {ε : ℝ} (hε : 0 ≤ ε) :
    manifoldStructure.thickPart ε = univ ↔ Real.cosh ε ≤ 199 := by
  have hmem : slIsometry element ∈ group := ⟨element, element_mem, rfl⟩
  constructor
  · intro h
    have hm : QuotientManifold.mk group (upperHalfPlaneIsometryEquiv axisPoint) ∈
        manifoldStructure.thickPart ε := h ▸ mem_univ _
    have hle := (QuotientManifold.mk_mem_thickPart_iff eq_one_of_apply_eq
      finite_setOf_image_closedBall).1 hm _ hmem isometry_ne_one
    rw [slIsometry_apply, upperHalfPlaneIsometryEquiv.dist_eq] at hle
    rw [← cosh_dist_axisPoint_element, Real.cosh_le_cosh, abs_of_nonneg hε,
      abs_of_nonneg dist_nonneg]
    exact hle
  · refine fun h => eq_univ_of_forall fun x => ?_
    induction x using Quotient.inductionOn with
    | h p =>
      refine (QuotientManifold.mk_mem_thickPart_iff eq_one_of_apply_eq
        finite_setOf_image_closedBall).2 ?_
      rintro _ ⟨g, hg, rfl⟩ hne
      obtain ⟨z, rfl⟩ := upperHalfPlaneIsometryEquiv.surjective p
      rw [slIsometry_apply, upperHalfPlaneIsometryEquiv.dist_eq]
      have hle := h.trans (le_cosh_dist_smul hg (fun e => hne (by rw [e, map_one])) z)
      rwa [Real.cosh_le_cosh, abs_of_nonneg hε, abs_of_nonneg dist_nonneg] at hle

/-- For one positive `ε` the thick part of the closed surface is neither empty nor everything. -/
theorem exists_thickPart_proper :
    ∃ ε > 0, (manifoldStructure.thickPart ε).Nonempty ∧
      manifoldStructure.thickPart ε ≠ univ := by
  have hmem : slIsometry element ∈ group := ⟨element, element_mem, rfl⟩
  have hd : ∀ (g : SL(2, ℝ)) (z : ℍ), dist (upperHalfPlaneIsometryEquiv z)
      (slIsometry g (upperHalfPlaneIsometryEquiv z)) = dist z (g • z) := fun g z => by
    rw [slIsometry_apply, upperHalfPlaneIsometryEquiv.dist_eq]
  have hlt : dist axisPoint (element • axisPoint) < dist I (element • I) := by
    have h : Real.cosh (dist axisPoint (element • axisPoint)) <
        Real.cosh (dist I (element • I)) := by
      rw [cosh_dist_axisPoint_element, cosh_dist_I_element]; norm_num
    simpa [abs_of_nonneg dist_nonneg] using Real.cosh_lt_cosh.1 h
  refine ⟨dist I (element • I), dist_nonneg.trans_lt hlt,
    ⟨QuotientManifold.mk _ (upperHalfPlaneIsometryEquiv I), ?_⟩, fun h => ?_⟩
  · refine (QuotientManifold.mk_mem_thickPart_iff eq_one_of_apply_eq
      finite_setOf_image_closedBall).2 ?_
    rintro _ ⟨g, hg, rfl⟩ hne
    rw [hd]
    have hle := le_cosh_dist_I_smul hg (fun h => hne (by rw [h, map_one]))
    rw [← cosh_dist_I_element] at hle
    simpa [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.1 hle
  · have hm : QuotientManifold.mk group (upperHalfPlaneIsometryEquiv axisPoint) ∈
        manifoldStructure.thickPart (dist I (element • I)) := h ▸ mem_univ _
    have hle := (QuotientManifold.mk_mem_thickPart_iff eq_one_of_apply_eq
      finite_setOf_image_closedBall).1 hm _ hmem isometry_ne_one
    rw [hd] at hle
    exact not_le.2 hlt hle

/-- For large `ε` the whole closed surface is thin. -/
theorem exists_thickPart_eq_empty :
    ∃ c : ℝ, ∀ ε, c < ε → manifoldStructure.thickPart ε = ∅ := by
  obtain ⟨R, hR⟩ := exists_forall_exists_mem_group_dist_le
  set o := upperHalfPlaneIsometryEquiv I
  set g₀ := slIsometry element
  refine ⟨2 * R + dist o (g₀ o), fun ε hε => eq_empty_of_forall_notMem fun x hx => ?_⟩
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨h, hh, hd⟩ := hR p
    have hg : h⁻¹ * g₀ * h ∈ group :=
      mul_mem (mul_mem (inv_mem hh) ⟨element, element_mem, rfl⟩) hh
    have hne : h⁻¹ * g₀ * h ≠ 1 := fun e => isometry_ne_one (by
      have := congrArg (fun k => h * k * h⁻¹) e
      simpa [mul_assoc] using this)
    have hle := (QuotientManifold.mk_mem_thickPart_iff eq_one_of_apply_eq
      finite_setOf_image_closedBall).1 hx _ hg hne
    have : dist p ((h⁻¹ * g₀ * h) p) = dist (h p) (g₀ (h p)) := by
      rw [← h.dist_eq p]
      show dist (h p) (h (h.symm (g₀ (h p)))) = _
      rw [h.apply_symm_apply]
    rw [this] at hle
    have := dist_triangle4 (h p) o (g₀ o) (g₀ (h p))
    rw [g₀.dist_eq, dist_comm o (h p)] at this
    linarith

end Hyperbolic.ClosedSurface
