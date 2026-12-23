import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Lines and Möbius maps of the upper half-plane

Facts about the action of `SL(2, ℝ)` on the upper half-plane `ℍ` and on the projective line
`OnePoint ℝ` used in the examples for `UpperHalfPlane.IsometryKind`. A *line* of `ℍ` is the range of an isometry `ℝ → ℍ`.

* `Isometry.surjective_real`: an isometry of `ℝ` into itself is onto.
* `Isometry.dist_apply_apply_of_mapsTo_range`: an isometry that maps a line into itself either
  returns a point of the line after two steps or moves it twice as far in two steps as in one.
* `UpperHalfPlane.imAxis`: the imaginary axis, parametrised by arc length, and
  `UpperHalfPlane.range_eq_range_imAxis`: it is the only line contained in `re z = 0`.
* `UpperHalfPlane.slDilation`, `slTranslation`, `slHalfTurn`, `slTilt`: the matrices of
  `z ↦ a² z`, `z ↦ z + b`, `z ↦ -1/z` and of a rotation about `i`, with their invariant lines.
* `Matrix.GeneralLinearGroup.exists_ne_smul_eq_self_of_isHyperbolic`: a real matrix of positive
  discriminant fixes two points of the projective line.
* `UpperHalfPlane.cosh_dist_smul`: how far the Möbius map of `g` moves a point, through the
  quadratic `UpperHalfPlane.fixQuadratic`; `UpperHalfPlane.smul_eq_self_of_mapsTo_range`: a map with
  `0 < (tr g)² ≤ 4` fixes every point of a line that it maps into itself.
* `UpperHalfPlane.exists_conj_slDilation`, `exists_conj_slHalfTurn_of_trace_eq_zero`: normal forms
  up to conjugacy for `(tr g)² > 4` and for `tr g = 0`.
* `UpperHalfPlane.existsUnique_smul_eq_self_iff`, `existsUnique_line_iff`,
  `existsUnique_smul_onePoint_eq_self_iff`: `g` fixes exactly one point of `ℍ`, maps exactly one
  line onto itself, fixes exactly one point of the projective line, if and only if the
  discriminant `(tr g)² - 4` is negative, is positive, is zero with `g ≠ ±1`.
-/

open scoped MatrixGroups UpperHalfPlane
open Matrix

/-- A distance-preserving map of the real line into itself is onto. -/
theorem Isometry.surjective_real {φ : ℝ → ℝ} (hφ : Isometry φ) : Function.Surjective φ := by
  intro y
  have h1 := hφ.dist_eq (y - φ 0) 0
  have h2 := hφ.dist_eq (-(y - φ 0)) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1 h2
  rw [abs_neg] at h2
  rcases abs_eq_abs.mp h1 with h1 | h1
  · exact ⟨y - φ 0, by linarith⟩
  · rcases abs_eq_abs.mp h2 with h2 | h2
    · exact ⟨-(y - φ 0), by linarith⟩
    · have h3 : φ (-(y - φ 0)) = φ (y - φ 0) := by linarith
      have h4 := hφ.injective h3
      exact ⟨0, by linarith⟩

/-- If an isometry `f` maps a line `range γ` (an isometric copy of `ℝ`) into itself, then for each
point `z` of the line either `f (f z) = z` or `f ∘ f` moves `z` twice as far as `f` does. -/
theorem Isometry.dist_apply_apply_of_mapsTo_range {X : Type*} [MetricSpace X] {γ : ℝ → X}
    (hγ : Isometry γ) {f : X → X} (hf : Isometry f) (h : Set.MapsTo f (Set.range γ) (Set.range γ))
    {z : X} (hz : z ∈ Set.range γ) : f (f z) = z ∨ dist z (f (f z)) = 2 * dist z (f z) := by
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨b, hb⟩ := h ⟨a, rfl⟩
  obtain ⟨c, hc⟩ := h ⟨b, rfl⟩
  have h1 : dist (γ a) (γ b) = dist (γ b) (γ c) := by
    rw [hc, hb, hf.dist_eq]
  rw [hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq] at h1
  rw [← hb, ← hc, hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases abs_eq_abs.mp h1 with h1 | h1
  · right
    have h2 : a - c = 2 * (a - b) := by linarith
    rw [h2, abs_mul, abs_two]
  · left
    have h2 : c = a := by linarith
    rw [h2]

namespace UpperHalfPlane

/-- The imaginary axis of the upper half-plane, `t ↦ i e^t`; it is parametrised by hyperbolic arc
length (`isometry_imAxis`). -/
noncomputable def imAxis (t : ℝ) : ℍ :=
  ⟨⟨0, Real.exp t⟩, Real.exp_pos t⟩

/-- The parametrisation `imAxis` of the imaginary axis is an isometry from the real line to the
upper half-plane. -/
theorem isometry_imAxis : Isometry imAxis :=
  isometry_vertical_line 0

/-- The point `imAxis t` has real part `0`. -/
@[simp]
theorem re_imAxis (t : ℝ) : (imAxis t).re = 0 :=
  rfl

/-- The point `imAxis t` has imaginary part `exp t`. -/
@[simp]
theorem im_imAxis (t : ℝ) : (imAxis t).im = Real.exp t :=
  rfl

/-- The point `imAxis t` is the complex number with real part `0` and imaginary part `exp t`. -/
theorem coe_imAxis (t : ℝ) : (imAxis t : ℂ) = ⟨0, Real.exp t⟩ :=
  rfl

/-- A point of the upper half-plane with real part `0` lies on the imaginary axis. -/
theorem eq_imAxis_of_re_eq_zero {z : ℍ} (hz : z.re = 0) : z = imAxis (Real.log z.im) := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · simpa using hz
  · simp [Real.exp_log z.im_pos]

/-- A line of the upper half-plane all of whose points have real part `0` is the whole imaginary
axis. -/
theorem range_eq_range_imAxis {γ : ℝ → ℍ} (hγ : Isometry γ) (h : ∀ t, (γ t).re = 0) :
    Set.range γ = Set.range imAxis := by
  have hφ : Isometry fun t => Real.log (γ t).im := by
    refine Isometry.of_dist_eq fun s t => ?_
    rw [← dist_of_re_eq ((h s).trans (h t).symm), hγ.dist_eq]
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, (eq_imAxis_of_re_eq_zero (h t)).symm⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := hφ.surjective_real s
    exact ⟨t, (eq_imAxis_of_re_eq_zero (h t)).trans (congrArg imAxis ht)⟩

/-- The matrix `diag (a, a⁻¹)`, which acts on the upper half-plane as `z ↦ a² z`. -/
noncomputable def slDilation (a : ℝ) (ha : a ≠ 0) : SL(2, ℝ) :=
  ⟨!![a, 0; 0, a⁻¹], by simp [Matrix.det_fin_two, ha]⟩

/-- The matrix `!![1, b; 0, 1]`, which acts on the upper half-plane as `z ↦ z + b`. -/
def slTranslation (b : ℝ) : SL(2, ℝ) :=
  ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The matrix `!![0, -1; 1, 0]`, which acts on the upper half-plane as `z ↦ -1/z`, the half turn
about `i`. -/
def slHalfTurn : SL(2, ℝ) :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The rotation matrix `!![3/5, 4/5; -4/5, 3/5]`; it fixes `i` and commutes with `slHalfTurn`. -/
noncomputable def slTilt : SL(2, ℝ) :=
  ⟨!![3 / 5, 4 / 5; -(4 / 5), 3 / 5], by norm_num [Matrix.det_fin_two]⟩

/-- The matrix of `slDilation a ha` is `!![a, 0; 0, a⁻¹]`. -/
theorem coe_slDilation (a : ℝ) (ha : a ≠ 0) :
    ((slDilation a ha : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![a, 0; 0, a⁻¹] :=
  rfl

/-- The matrix of `slTranslation b` is `!![1, b; 0, 1]`. -/
theorem coe_slTranslation (b : ℝ) :
    ((slTranslation b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, b; 0, 1] :=
  rfl

/-- The matrix of `slHalfTurn` is `!![0, -1; 1, 0]`. -/
theorem coe_slHalfTurn :
    ((slHalfTurn : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] :=
  rfl

/-- The matrix `slDilation a ha` acts on the upper half-plane as `z ↦ a² z`. -/
theorem coe_slDilation_smul (a : ℝ) (ha : a ≠ 0) (z : ℍ) :
    ((slDilation a ha • z : ℍ) : ℂ) = (a ^ 2 : ℝ) * z := by
  rw [coe_specialLinearGroup_apply]
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  simp [slDilation]
  field_simp

/-- The matrix `slTranslation b` acts on the upper half-plane as `z ↦ z + b`. -/
theorem coe_slTranslation_smul (b : ℝ) (z : ℍ) :
    ((slTranslation b • z : ℍ) : ℂ) = z + b := by
  rw [coe_specialLinearGroup_apply]
  simp [slTranslation]

/-- The matrix `slHalfTurn` acts on the upper half-plane as `z ↦ -z⁻¹`. -/
theorem coe_slHalfTurn_smul (z : ℍ) : ((slHalfTurn • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [coe_specialLinearGroup_apply]
  simp [slHalfTurn, neg_div]


/-- The hyperbolic distance from `z` to a point `w` with `w = k z`, `k > 0`. -/
theorem cosh_dist_of_coe_eq_mul {z w : ℍ} {k : ℝ} (hw : (w : ℂ) = (k : ℝ) * z) :
    Real.cosh (dist z w) =
      1 + (k - 1) ^ 2 * (z.re ^ 2 + z.im ^ 2) / (2 * z.im * (k * z.im)) := by
  have hre : w.re = k * z.re := by
    have := congrArg Complex.re hw
    simpa using this
  have him : w.im = k * z.im := by
    have := congrArg Complex.im hw
    simpa using this
  rw [cosh_dist, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, him]
  congr 2
  simp only [Complex.sub_re, Complex.sub_im, coe_re, coe_im, hre, him]
  ring

/-- The hyperbolic distance from `z` to `z + b`. -/
theorem cosh_dist_of_coe_eq_add {z w : ℍ} {b : ℝ} (hw : (w : ℂ) = z + b) :
    Real.cosh (dist z w) = 1 + b ^ 2 / (2 * z.im * z.im) := by
  have hre : w.re = z.re + b := by
    have := congrArg Complex.re hw
    simpa using this
  have him : w.im = z.im := by
    have := congrArg Complex.im hw
    simpa using this
  rw [cosh_dist, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, him]
  congr 2
  simp only [Complex.sub_re, Complex.sub_im, coe_re, coe_im, hre, him]
  ring

/-- If `z ↦ k z` (with `k > 0`, `k ≠ 1`) moves `z` twice as far in two steps as in one, then `z`
is purely imaginary. -/
theorem re_eq_zero_of_dist_eq_two_mul {z w w' : ℍ} {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1)
    (hw : (w : ℂ) = (k : ℝ) * z) (hw' : (w' : ℂ) = ((k ^ 2 : ℝ) : ℂ) * z)
    (h : dist z w' = 2 * dist z w) : z.re = 0 := by
  have h1 := cosh_dist_of_coe_eq_mul hw
  have h2 := cosh_dist_of_coe_eq_mul hw'
  rw [h, Real.cosh_two_mul, Real.sinh_sq, h1] at h2
  have hy := z.im_pos
  have hk0 : k ≠ 0 := hk.ne'
  have hy0 : z.im ≠ 0 := hy.ne'
  field_simp at h2
  have h3 : (k - 1) ^ 4 * (z.re ^ 2 + z.im ^ 2) * z.re ^ 2 = 0 := by
    nlinarith [h2]
  have hk1' : (k - 1) ^ 4 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hk1)
  have hpos : z.re ^ 2 + z.im ^ 2 ≠ 0 := by positivity
  have h4 : z.re ^ 2 = 0 := by
    rcases mul_eq_zero.mp h3 with h5 | h5
    · exact absurd h5 (mul_ne_zero hk1' hpos)
    · exact h5
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h4


/-- The dilation `slDilation a ha` moves the point `imAxis t` to `imAxis (t + log (a ^ 2))`. -/
theorem slDilation_smul_imAxis (a : ℝ) (ha : a ≠ 0) (t : ℝ) :
    slDilation a ha • imAxis t = imAxis (t + Real.log (a ^ 2)) := by
  apply UpperHalfPlane.ext
  rw [coe_slDilation_smul, coe_imAxis, coe_imAxis, Real.exp_add, Real.exp_log (by positivity)]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, mul_zero]
  · rw [Complex.im_ofReal_mul, mul_comm]

/-- The dilation `z ↦ a² z` maps the imaginary axis onto itself. -/
theorem image_slDilation_range_imAxis (a : ℝ) (ha : a ≠ 0) :
    (fun z => slDilation a ha • z) '' Set.range imAxis = Set.range imAxis := by
  rw [← Set.range_comp]
  have h : (fun z => slDilation a ha • z) ∘ imAxis = imAxis ∘ fun t => t + Real.log (a ^ 2) :=
    funext fun t => slDilation_smul_imAxis a ha t
  have hs : Function.Surjective fun t : ℝ => t + Real.log (a ^ 2) :=
    fun y => ⟨y - Real.log (a ^ 2), sub_add_cancel _ _⟩
  rw [h, hs.range_comp]

/-- The imaginary axis is the only line that the dilation `z ↦ a² z`, `a² ≠ 1`, maps into
itself. -/
theorem range_eq_range_imAxis_of_mapsTo_slDilation {a : ℝ} (ha : a ≠ 0) (ha1 : a ^ 2 ≠ 1)
    {γ : ℝ → ℍ} (hγ : Isometry γ)
    (h : Set.MapsTo (fun z => slDilation a ha • z) (Set.range γ) (Set.range γ)) :
    Set.range γ = Set.range imAxis := by
  refine range_eq_range_imAxis hγ fun t => ?_
  have hk : (0 : ℝ) < a ^ 2 := by positivity
  have hw' : ((slDilation a ha • slDilation a ha • γ t : ℍ) : ℂ) =
      (((a ^ 2) ^ 2 : ℝ) : ℂ) * γ t := by
    rw [coe_slDilation_smul, coe_slDilation_smul]
    push_cast
    ring
  rcases hγ.dist_apply_apply_of_mapsTo_range (isometry_smul ℍ (slDilation a ha)) h ⟨t, rfl⟩
    with h1 | h1
  · exfalso
    have h2 := congrArg (fun w : ℍ => (w : ℂ)) h1
    simp only [hw'] at h2
    have h3 : ((((a ^ 2) ^ 2 : ℝ) : ℂ) - 1) * (γ t : ℂ) = 0 := by
      rw [sub_mul, one_mul, h2, sub_self]
    rcases mul_eq_zero.mp h3 with h4 | h4
    · have h5 : (a ^ 2) ^ 2 = 1 := by
        have := sub_eq_zero.mp h4
        exact_mod_cast this
      have h6 : a ^ 2 = 1 := by nlinarith
      exact ha1 h6
    · exact (γ t).ne_zero h4
  · exact re_eq_zero_of_dist_eq_two_mul hk ha1 (coe_slDilation_smul a ha (γ t)) hw' h1

/-- A translation `z ↦ z + b`, `b ≠ 0`, maps no line of the upper half-plane into itself. -/
theorem not_mapsTo_slTranslation {b : ℝ} (hb : b ≠ 0) {γ : ℝ → ℍ} (hγ : Isometry γ) :
    ¬ Set.MapsTo (fun z => slTranslation b • z) (Set.range γ) (Set.range γ) := by
  intro h
  have hw' : ((slTranslation b • slTranslation b • γ 0 : ℍ) : ℂ) = γ 0 + ((2 * b : ℝ) : ℂ) := by
    rw [coe_slTranslation_smul, coe_slTranslation_smul]
    push_cast
    ring
  rcases hγ.dist_apply_apply_of_mapsTo_range (isometry_smul ℍ (slTranslation b)) h ⟨0, rfl⟩
    with h1 | h1
  · have h2 := congrArg (fun w : ℍ => (w : ℂ)) h1
    simp only [hw'] at h2
    have h3 : ((2 * b : ℝ) : ℂ) = 0 := by
      linear_combination h2
    have h4 : 2 * b = 0 := by exact_mod_cast h3
    exact hb (by linarith)
  · have h2 := cosh_dist_of_coe_eq_add (coe_slTranslation_smul b (γ 0))
    have h3 := cosh_dist_of_coe_eq_add hw'
    rw [h1, Real.cosh_two_mul, Real.sinh_sq, h2] at h3
    have hy0 : (γ 0).im ≠ 0 := (γ 0).im_pos.ne'
    field_simp at h3
    have h4 : b ^ 4 = 0 := by nlinarith [h3]
    exact hb (pow_eq_zero_iff (by norm_num) |>.mp h4)

/-- The half turn `slHalfTurn` moves the point `imAxis t` to `imAxis (-t)`. -/
theorem slHalfTurn_smul_imAxis (t : ℝ) : slHalfTurn • imAxis t = imAxis (-t) := by
  apply UpperHalfPlane.ext
  rw [coe_slHalfTurn_smul, coe_imAxis, coe_imAxis]
  have h : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  apply Complex.ext
  · simp [Complex.inv_re]
  · simp [Complex.inv_im, Complex.normSq_apply, Real.exp_neg]
    field_simp

/-- The half turn `z ↦ -1/z` maps the imaginary axis onto itself. -/
theorem image_slHalfTurn_range_imAxis :
    (fun z => slHalfTurn • z) '' Set.range imAxis = Set.range imAxis := by
  rw [← Set.range_comp]
  have h : (fun z => slHalfTurn • z) ∘ imAxis = imAxis ∘ fun t => -t :=
    funext fun t => slHalfTurn_smul_imAxis t
  rw [h, neg_surjective.range_comp]

/-- The image of the imaginary axis under the rotation `slTilt` about `i`: a second line through
`i`. -/
noncomputable def tiltAxis (t : ℝ) : ℍ :=
  slTilt • imAxis t

/-- The parametrisation `tiltAxis` of the tilted line is an isometry from the real line to the upper
half-plane. -/
theorem isometry_tiltAxis : Isometry tiltAxis :=
  (isometry_smul ℍ slTilt).comp isometry_imAxis

/-- The matrices `slHalfTurn` and `slTilt` commute. -/
theorem slHalfTurn_mul_slTilt : slHalfTurn * slTilt = slTilt * slHalfTurn := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [slHalfTurn, slTilt, Matrix.mul_apply, Fin.sum_univ_two]

/-- The half turn `z ↦ -1/z` maps the tilted line onto itself. -/
theorem image_slHalfTurn_range_tiltAxis :
    (fun z => slHalfTurn • z) '' Set.range tiltAxis = Set.range tiltAxis := by
  rw [← Set.range_comp]
  have h : (fun z => slHalfTurn • z) ∘ tiltAxis = tiltAxis ∘ fun t => -t := by
    funext t
    simp only [Function.comp_apply, tiltAxis]
    rw [← mul_smul, slHalfTurn_mul_slTilt, mul_smul, slHalfTurn_smul_imAxis]
  rw [h, neg_surjective.range_comp]

/-- The point `tiltAxis (log 2)` has real part `-(36 / 73)`. -/
theorem re_tiltAxis_log_two : (tiltAxis (Real.log 2)).re = -(36 / 73) := by
  have h : ((tiltAxis (Real.log 2) : ℍ) : ℂ) =
      ((3 / 5 : ℝ) * (⟨0, 2⟩ : ℂ) + (4 / 5 : ℝ)) / ((-(4 / 5) : ℝ) * (⟨0, 2⟩ : ℂ) + (3 / 5 : ℝ)) := by
    rw [tiltAxis, coe_specialLinearGroup_apply, coe_imAxis, Real.exp_log (by norm_num)]
    simp [slTilt]
  have h2 := congrArg Complex.re h
  rw [coe_re] at h2
  rw [h2, Complex.div_re]
  simp [Complex.normSq_apply]
  norm_num

/-- The tilted line is not the imaginary axis. -/
theorem range_tiltAxis_ne_range_imAxis : Set.range tiltAxis ≠ Set.range imAxis := by
  intro h
  have h1 : tiltAxis (Real.log 2) ∈ Set.range imAxis := h ▸ ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := h1
  have h2 := congrArg UpperHalfPlane.re ht
  rw [re_imAxis, re_tiltAxis_log_two] at h2
  norm_num at h2

/-- The vertical line `re z = 1`, parametrised by arc length. -/
noncomputable def unitShiftAxis (t : ℝ) : ℍ :=
  slTranslation 1 • imAxis t

/-- The parametrisation `unitShiftAxis` of the line `re z = 1` is an isometry from the real line to
the upper half-plane. -/
theorem isometry_unitShiftAxis : Isometry unitShiftAxis :=
  (isometry_smul ℍ (slTranslation 1)).comp isometry_imAxis

/-- Every point `unitShiftAxis t` has real part `1`. -/
theorem re_unitShiftAxis (t : ℝ) : (unitShiftAxis t).re = 1 := by
  have h := congrArg Complex.re (coe_slTranslation_smul 1 (imAxis t))
  rw [coe_re] at h
  rw [unitShiftAxis, h]
  simp [coe_imAxis]

/-- The line `re z = 1` is not the imaginary axis. -/
theorem range_unitShiftAxis_ne_range_imAxis : Set.range unitShiftAxis ≠ Set.range imAxis := by
  intro h
  have h1 : unitShiftAxis 0 ∈ Set.range imAxis := h ▸ ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := h1
  have h2 := congrArg UpperHalfPlane.re ht
  rw [re_imAxis, re_unitShiftAxis] at h2
  norm_num at h2

end UpperHalfPlane

namespace Matrix.GeneralLinearGroup

/-- A real matrix of positive discriminant fixes two distinct points of the projective line. -/
theorem exists_ne_smul_eq_self_of_isHyperbolic {g : GL (Fin 2) ℝ} (hg : g.IsHyperbolic) :
    ∃ c d : OnePoint ℝ, c ≠ d ∧ g • c = c ∧ g • d = d := by
  have hΔ : 0 < (g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0 := by
    have h := hg
    rw [Matrix.GeneralLinearGroup.IsHyperbolic, Matrix.IsHyperbolic, Matrix.discr_fin_two,
      Matrix.trace_fin_two, Matrix.det_fin_two] at h
    nlinarith
  by_cases hc : g 1 0 = 0
  · have had : g 0 0 ≠ g 1 1 := by
      intro h
      rw [hc, h] at hΔ
      simp at hΔ
    have hd : g 1 1 ≠ 0 := by
      intro h
      have h' := g.det_ne_zero
      rw [Matrix.det_fin_two, hc, h] at h'
      simp at h'
    refine ⟨OnePoint.infty, ((g 0 1 / (g 1 1 - g 0 0) : ℝ) : OnePoint ℝ), OnePoint.infty_ne_coe _,
      OnePoint.smul_infty_eq_self_iff.mpr hc, ?_⟩
    rw [OnePoint.smul_some_eq_ite, hc, zero_mul, zero_add, if_neg hd, OnePoint.coe_eq_coe]
    have h' : g 1 1 - g 0 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm had)
    field_simp
    ring
  · obtain ⟨s, hs2, hs0⟩ : ∃ s : ℝ, s ^ 2 = (g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0 ∧ s ≠ 0 :=
      ⟨_, Real.sq_sqrt hΔ.le, (Real.sqrt_pos.mpr hΔ).ne'⟩
    have key : ∀ x : ℝ, g 1 0 * x ^ 2 + (g 1 1 - g 0 0) * x - g 0 1 = 0 →
        g • (x : OnePoint ℝ) = x := by
      intro x hx
      rw [← fixpointPolynomial_aeval_eq_zero_iff]
      simpa [fixpointPolynomial] using hx
    refine ⟨(((g 0 0 - g 1 1 + s) / (2 * g 1 0) : ℝ) : OnePoint ℝ),
      (((g 0 0 - g 1 1 - s) / (2 * g 1 0) : ℝ) : OnePoint ℝ), ?_, key _ ?_, key _ ?_⟩
    · rw [Ne, OnePoint.coe_eq_coe]
      intro h
      field_simp at h
      apply hs0
      linarith
    · field_simp
      linear_combination hs2
    · field_simp
      linear_combination hs2

end Matrix.GeneralLinearGroup

namespace UpperHalfPlane

/-- The quadratic polynomial `c z² + (d - a) z - b` of the matrix `!![a, b; c, d]`, whose roots in
the upper half-plane are the fixed points of its Möbius map. -/
noncomputable def fixQuadratic (g : SL(2, ℝ)) (z : ℂ) : ℂ :=
  (g 1 0 : ℂ) * (z * z) + ((g 1 1 : ℂ) - g 0 0) * z + -(g 0 1 : ℂ)

/-- The Möbius map of `g` fixes the point `z` of the upper half-plane if and only if `z` is a root
of `fixQuadratic g`. -/
theorem smul_eq_self_iff_fixQuadratic (g : SL(2, ℝ)) (z : ℍ) :
    g • z = z ↔ fixQuadratic g z = 0 := by
  have hdet : 0 < ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
  have h := gl_smul_eq_self_iff_quadratic (g := (g : GL (Fin 2) ℝ)) (z := z) hdet
  exact h

/-- The quadratic polynomial `fixQuadratic` of `g * g` is that of `g` multiplied by the trace of
`g`. -/
theorem fixQuadratic_mul_self (g : SL(2, ℝ)) (z : ℂ) :
    fixQuadratic (g * g) z = ((g 0 0 + g 1 1 : ℝ) : ℂ) * fixQuadratic g z := by
  simp only [fixQuadratic, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  ring

/-- The distance by which the Möbius map of `g` moves the point `z`. -/
theorem cosh_dist_smul (g : SL(2, ℝ)) (z : ℍ) :
    Real.cosh (dist z (g • z)) = 1 + Complex.normSq (fixQuadratic g z) / (2 * z.im ^ 2) := by
  have hD : ((g 1 0 : ℝ) : ℂ) * z + (g 1 1 : ℝ) ≠ 0 := by
    have h := denom_ne_zero (g : GL (Fin 2) ℝ) z
    simpa [denom] using h
  have hnD : Complex.normSq (((g 1 0 : ℝ) : ℂ) * z + (g 1 1 : ℝ)) ≠ 0 :=
    Complex.normSq_pos.mpr hD |>.ne'
  have hcoe : ((g • z : ℍ) : ℂ) =
      (((g 0 0 : ℝ) : ℂ) * z + (g 0 1 : ℝ)) / (((g 1 0 : ℝ) : ℂ) * z + (g 1 1 : ℝ)) := by
    rw [coe_specialLinearGroup_apply]
    simp
  have him : (g • z).im = z.im / Complex.normSq (((g 1 0 : ℝ) : ℂ) * z + (g 1 1 : ℝ)) := by
    have h := im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) z
    have h2 : (g • z).im = ((g : GL (Fin 2) ℝ) • z).im := rfl
    rw [h2, h]
    simp [denom]
  have hsub : (z : ℂ) - (g • z : ℍ) =
      fixQuadratic g z / (((g 1 0 : ℝ) : ℂ) * z + (g 1 1 : ℝ)) := by
    rw [hcoe, fixQuadratic, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    ring
  rw [cosh_dist, Complex.dist_eq, Complex.sq_norm, hsub, map_div₀, him]
  have hy : z.im ≠ 0 := z.im_pos.ne'
  field_simp

/-- If the Möbius map of a matrix `g` with `0 < (tr g)² ≤ 4` maps a line into itself, it fixes
every point of the line. -/
theorem smul_eq_self_of_mapsTo_range {g : SL(2, ℝ)} {γ : ℝ → ℍ} (hγ : Isometry γ)
    (h : Set.MapsTo (fun z => g • z) (Set.range γ) (Set.range γ))
    (ht : (g 0 0 + g 1 1) ^ 2 ≤ 4) (ht0 : g 0 0 + g 1 1 ≠ 0) {z : ℍ} (hz : z ∈ Set.range γ) :
    g • z = z := by
  rw [smul_eq_self_iff_fixQuadratic, ← Complex.normSq_eq_zero]
  have hy : 0 < z.im := z.im_pos
  have hu : 0 ≤ Complex.normSq (fixQuadratic g z) := Complex.normSq_nonneg _
  have h1 := cosh_dist_smul g z
  have h2 := cosh_dist_smul (g * g) z
  rw [fixQuadratic_mul_self, map_mul, Complex.normSq_ofReal, mul_smul] at h2
  have hy2 : (2 * z.im ^ 2) ≠ 0 := by positivity
  rcases hγ.dist_apply_apply_of_mapsTo_range (isometry_smul ℍ g) h hz with h3 | h3
  · rw [h3, dist_self, Real.cosh_zero] at h2
    have h4 : (g 0 0 + g 1 1) * (g 0 0 + g 1 1) * Complex.normSq (fixQuadratic g z) = 0 := by
      field_simp at h2
      linarith
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd (mul_self_eq_zero.mp h5) ht0
    · exact h5
  · rw [h3, Real.cosh_two_mul, Real.sinh_sq, h1] at h2
    field_simp at h2
    have key : Complex.normSq (fixQuadratic g z) * (4 * z.im ^ 2 +
        Complex.normSq (fixQuadratic g z) - z.im ^ 2 * (g 0 0 + g 1 1) ^ 2) = 0 := by
      linear_combination (1 / 2 : ℝ) * h2
    rcases mul_eq_zero.mp key with h5 | h5
    · exact h5
    · have h6 := mul_nonneg (sq_nonneg z.im) (sub_nonneg.mpr ht)
      exact le_antisymm (by nlinarith) hu

/-- The matrix `!![a, b; c, d]` of determinant one, as an element of `SL(2, ℝ)`. -/
def slMk (a b c d : ℝ) (h : a * d - b * c = 1) : SL(2, ℝ) :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

/-- The matrix of `slMk a b c d h` is `!![a, b; c, d]`. -/
theorem coe_slMk (a b c d : ℝ) (h : a * d - b * c = 1) :
    (slMk a b c d h : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; c, d] :=
  rfl

/-- A matrix of trace zero with positive lower left entry is conjugate to the half turn. -/
theorem exists_conj_slHalfTurn_of_pos (g : SL(2, ℝ)) (ht : g 0 0 + g 1 1 = 0) (hc : 0 < g 1 0) :
    ∃ h : SL(2, ℝ), g = h * slHalfTurn * h⁻¹ := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rwa [Matrix.det_fin_two] at h
  have hr : Real.sqrt (g 1 0) ^ 2 = g 1 0 := Real.sq_sqrt hc.le
  have hr0 : Real.sqrt (g 1 0) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  refine ⟨slMk (Real.sqrt (g 1 0))⁻¹ (g 0 0 * (Real.sqrt (g 1 0))⁻¹) 0 (Real.sqrt (g 1 0))
    (by field_simp; ring), ?_⟩
  apply eq_mul_inv_of_mul_eq
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_slMk]
  fin_cases i <;> fin_cases j <;>
    simp [slHalfTurn, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
    linear_combination (-1 : ℝ) * hdet + g 0 1 * hr + g 0 0 * ht
  · field_simp
    linear_combination (-1 : ℝ) * hr
  · field_simp
    linear_combination g 1 1 * hr + g 1 0 * ht

/-- A matrix of trace zero is conjugate to the half turn or to its negative. -/
theorem exists_conj_slHalfTurn_of_trace_eq_zero (g : SL(2, ℝ)) (ht : g 0 0 + g 1 1 = 0) :
    ∃ h : SL(2, ℝ), g = h * slHalfTurn * h⁻¹ ∨ g = -(h * slHalfTurn * h⁻¹) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rwa [Matrix.det_fin_two] at h
  have hc : g 1 0 ≠ 0 := by
    intro h
    have hd : g 1 1 = -g 0 0 := by linarith
    rw [h, mul_zero, sub_zero, hd] at hdet
    nlinarith [sq_nonneg (g 0 0)]
  rcases hc.lt_or_gt with hc | hc
  · have e : ∀ i j, (-g) i j = -(g i j) := fun i j => by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    obtain ⟨h, hh⟩ := exists_conj_slHalfTurn_of_pos (-g) (by rw [e, e]; linarith)
      (by rw [e]; linarith)
    exact ⟨h, Or.inr (neg_eq_iff_eq_neg.mp hh)⟩
  · obtain ⟨h, hh⟩ := exists_conj_slHalfTurn_of_pos g ht hc
    exact ⟨h, Or.inl hh⟩

/-- A matrix with `(tr g)² > 4` is conjugate to a diagonal matrix `diag (a, a⁻¹)`, `a² ≠ 1`. -/
theorem exists_conj_slDilation (g : SL(2, ℝ)) (hg : 4 < (g 0 0 + g 1 1) ^ 2) :
    ∃ (h : SL(2, ℝ)) (a : ℝ) (ha : a ≠ 0), a ^ 2 ≠ 1 ∧ g = h * slDilation a ha * h⁻¹ := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rwa [Matrix.det_fin_two] at h
  by_cases hc : g 1 0 = 0
  · rw [hc, mul_zero, sub_zero] at hdet
    have hp : g 0 0 ≠ 0 := by
      intro h
      rw [h, zero_mul] at hdet
      exact zero_ne_one hdet
    have hs : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
    have hne : g 1 1 - g 0 0 ≠ 0 := by
      intro h
      have h2 : g 1 1 = g 0 0 := sub_eq_zero.mp h
      rw [h2] at hg hdet
      nlinarith
    have hp1 : g 0 0 ^ 2 ≠ 1 := by
      intro h
      apply hne
      have h2 : g 0 0 * g 0 0 = g 0 0 * g 1 1 := by rw [hdet, ← sq, h]
      rw [sub_eq_zero]
      exact (mul_left_cancel₀ hp h2).symm
    refine ⟨slMk 1 (g 0 1 / (g 1 1 - g 0 0)) 0 1 (by ring), g 0 0, hp, hp1, ?_⟩
    apply eq_mul_inv_of_mul_eq
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_slMk]
    fin_cases i <;> fin_cases j <;>
      simp [slDilation, Matrix.mul_apply, Fin.sum_univ_two, hc]
    · rw [← hs]
      field_simp
      ring
    · exact hs
  · obtain ⟨σ, hσ2, hσ0⟩ : ∃ σ : ℝ, σ ^ 2 = (g 0 0 + g 1 1) ^ 2 - 4 ∧ σ ≠ 0 :=
      ⟨_, Real.sq_sqrt (by linarith), (Real.sqrt_pos.mpr (by linarith)).ne'⟩
    have hlm : (g 0 0 + g 1 1 + σ) / 2 * ((g 0 0 + g 1 1 - σ) / 2) = 1 := by
      linear_combination (-1 / 4 : ℝ) * hσ2
    have hl0 : (g 0 0 + g 1 1 + σ) / 2 ≠ 0 := by
      intro h
      rw [h, zero_mul] at hlm
      exact zero_ne_one hlm
    have hinv : ((g 0 0 + g 1 1 + σ) / 2)⁻¹ = (g 0 0 + g 1 1 - σ) / 2 :=
      (eq_inv_of_mul_eq_one_right hlm).symm
    have hl1 : ((g 0 0 + g 1 1 + σ) / 2) ^ 2 ≠ 1 := by
      intro h
      apply hσ0
      have h2 : (g 0 0 + g 1 1 + σ) / 2 * ((g 0 0 + g 1 1 + σ) / 2) =
          (g 0 0 + g 1 1 + σ) / 2 * ((g 0 0 + g 1 1 - σ) / 2) := by rw [hlm, ← sq, h]
      have h3 := mul_left_cancel₀ hl0 h2
      linarith
    refine ⟨slMk (((g 0 0 + g 1 1 + σ) / 2 - g 1 1) / (g 1 0 * σ))
      ((g 0 0 + g 1 1 - σ) / 2 - g 1 1) (1 / σ) (g 1 0) (by field_simp; ring),
      (g 0 0 + g 1 1 + σ) / 2, hl0, hl1, ?_⟩
    apply eq_mul_inv_of_mul_eq
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_slMk]
    fin_cases i <;> fin_cases j <;>
      simp [slDilation, Matrix.mul_apply, Fin.sum_univ_two, hinv]
    · field_simp
      linear_combination (-1 : ℝ) * hσ2 - 4 * hdet
    · linear_combination (-1 / 4 : ℝ) * hσ2 - hdet
    · field_simp
      ring
    · ring

/-- The discriminant of a matrix `g` of `SL(2, ℝ)` is the square of its trace minus `4`. -/
theorem discr_coe (g : SL(2, ℝ)) :
    ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).discr = (g 0 0 + g 1 1) ^ 2 - 4 := by
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.discr_fin_two, g.det_coe,
    Matrix.trace_fin_two, mul_one]

/-- The matrices `g` and `-g` of `SL(2, ℝ)` act in the same way on the upper half-plane. -/
theorem sl_neg_smul (g : SL(2, ℝ)) (z : ℍ) : (-g) • z = g • z := by
  have hcoe : ((-g : SL(2, ℝ)) : GL (Fin 2) ℝ) = -(g : GL (Fin 2) ℝ) := by
    ext i j
    simp
  change ((-g : SL(2, ℝ)) : GL (Fin 2) ℝ) • z = (g : GL (Fin 2) ℝ) • z
  rw [hcoe, UpperHalfPlane.neg_smul]

/-- The Möbius map of `g` fixes exactly one point of the upper half-plane if and only if the
matrix `g` has negative discriminant. -/
theorem existsUnique_smul_eq_self_iff (g : SL(2, ℝ)) :
    (∃! z : ℍ, g • z = z) ↔ (g : GL (Fin 2) ℝ).IsElliptic := by
  have hdet : 0 < ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
  constructor
  · rintro ⟨z, hz, huniq⟩
    refine isElliptic_of_exists_smul_eq_self hdet (fun hc => ?_) ⟨z, hz⟩
    have hall := forall_smul_eq_self_iff_mem_center.mpr hc
    obtain ⟨w, hw⟩ := exists_ne z
    exact hw (huniq w (hall w))
  · intro hell
    exact ⟨fixedPt _ hell, (gl_smul_eq_self_iff_eq_fixedPt hdet hell).mpr rfl,
      fun w hw => (gl_smul_eq_self_iff_eq_fixedPt hdet hell).mp hw⟩

/-- The Möbius map of `g` fixes exactly one point of the projective line if and only if the
matrix `g` is not scalar and has discriminant zero. -/
theorem existsUnique_smul_onePoint_eq_self_iff (g : SL(2, ℝ)) :
    (∃! c : OnePoint ℝ, (g : GL (Fin 2) ℝ) • c = c) ↔ (g : GL (Fin 2) ℝ).IsParabolic := by
  constructor
  · rintro ⟨c, hc, huniq⟩
    have hns : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ∉
        Set.range (Matrix.scalar (Fin 2)) := by
      rintro ⟨a, ha⟩
      have h10 : (g : GL (Fin 2) ℝ) 1 0 = 0 := by
        have h := congrFun (congrFun ha 1) 0
        simpa using h.symm
      have h01 : (g : GL (Fin 2) ℝ) 0 1 = 0 := by
        have h := congrFun (congrFun ha 0) 1
        simpa using h.symm
      have h00 : (g : GL (Fin 2) ℝ) 0 0 = a := by
        have h := congrFun (congrFun ha 0) 0
        simpa using h.symm
      have h11 : (g : GL (Fin 2) ℝ) 1 1 = a := by
        have h := congrFun (congrFun ha 1) 1
        simpa using h.symm
      have ha0 : a ≠ 0 := by
        intro h
        have h' := (g : GL (Fin 2) ℝ).det_ne_zero
        rw [Matrix.det_fin_two, h10, h01, h00, h11, h] at h'
        simp at h'
      have h1 : (g : GL (Fin 2) ℝ) • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty :=
        OnePoint.smul_infty_eq_self_iff.mpr h10
      have h2 : (g : GL (Fin 2) ℝ) • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
        rw [OnePoint.smul_some_eq_ite, h10, h11, h01, h00]
        simp [ha0]
      exact OnePoint.infty_ne_coe (0 : ℝ) ((huniq _ h1).trans (huniq _ h2).symm)
    refine ⟨hns, ?_⟩
    rcases lt_trichotomy ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).discr 0 with h | h | h
    · exact absurd hc (Matrix.GeneralLinearGroup.IsElliptic.smul_ne_self h c)
    · exact h
    · obtain ⟨c₁, c₂, hne, h₁, h₂⟩ :=
        Matrix.GeneralLinearGroup.exists_ne_smul_eq_self_of_isHyperbolic
          (g := (g : GL (Fin 2) ℝ)) h
      exact absurd ((huniq _ h₁).trans (huniq _ h₂).symm) hne
  · intro hpar
    exact ⟨_, hpar.smul_eq_self_iff.mpr rfl, fun c hc => hpar.smul_eq_self_iff.mp hc⟩

/-- Conjugate matrices have as many invariant lines: there is exactly one for `h g h⁻¹` if and
only if there is exactly one for `g`. -/
theorem existsUnique_line_conj (h g : SL(2, ℝ)) :
    (∃! L : Set ℍ, (∃ γ : ℝ → ℍ, Isometry γ ∧ Set.range γ = L) ∧
        (fun z => (h * g * h⁻¹) • z) '' L = L) ↔
      ∃! L : Set ℍ, (∃ γ : ℝ → ℍ, Isometry γ ∧ Set.range γ = L) ∧ (fun z => g • z) '' L = L := by
  have hbij : Function.Bijective (Set.image fun z : ℍ => h • z) :=
    ⟨Set.image_injective.2 (MulAction.injective h), Set.image_surjective.2 (MulAction.surjective h)⟩
  rw [hbij.existsUnique_iff]
  refine existsUnique_congr fun L => and_congr ⟨?_, ?_⟩ ?_
  · rintro ⟨γ, hγ, hL⟩
    refine ⟨fun t => h⁻¹ • γ t, (isometry_smul ℍ h⁻¹).comp hγ, ?_⟩
    have h1 : (fun t => h⁻¹ • γ t) = (fun z : ℍ => h⁻¹ • z) ∘ γ := rfl
    rw [h1, Set.range_comp, hL, Set.image_image]
    simp
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨fun t => h • γ t, (isometry_smul ℍ h).comp hγ, Set.range_comp _ _⟩
  · rw [Set.image_image]
    have h1 : (fun z : ℍ => (h * g * h⁻¹) • h • z) = fun z => h • g • z := by
      funext z
      rw [mul_smul, mul_smul, inv_smul_smul]
    rw [h1, ← Set.image_image (fun z : ℍ => h • z) (fun z : ℍ => g • z)]
    exact hbij.1.eq_iff

/-- The dilation `z ↦ a² z`, `a² ≠ 1`, maps exactly one line onto itself: the imaginary axis. -/
theorem existsUnique_line_slDilation {a : ℝ} (ha : a ≠ 0) (ha1 : a ^ 2 ≠ 1) :
    ∃! L : Set ℍ, (∃ γ : ℝ → ℍ, Isometry γ ∧ Set.range γ = L) ∧
      (fun z => slDilation a ha • z) '' L = L := by
  refine ⟨Set.range imAxis, ⟨⟨imAxis, isometry_imAxis, rfl⟩, image_slDilation_range_imAxis a ha⟩,
    ?_⟩
  rintro L ⟨⟨γ, hγ, rfl⟩, hL⟩
  exact range_eq_range_imAxis_of_mapsTo_slDilation ha ha1 hγ
    (Set.mapsTo_iff_image_subset.mpr hL.subset)

/-- The half turn `z ↦ -1/z` maps two lines through `i` onto themselves. -/
theorem not_existsUnique_line_slHalfTurn :
    ¬ ∃! L : Set ℍ, (∃ γ : ℝ → ℍ, Isometry γ ∧ Set.range γ = L) ∧
      (fun z => slHalfTurn • z) '' L = L := by
  rintro ⟨L, -, huniq⟩
  have h1 := huniq _ ⟨⟨imAxis, isometry_imAxis, rfl⟩, image_slHalfTurn_range_imAxis⟩
  have h2 := huniq _ ⟨⟨tiltAxis, isometry_tiltAxis, rfl⟩, image_slHalfTurn_range_tiltAxis⟩
  exact range_tiltAxis_ne_range_imAxis (h2.trans h1.symm)

/-- A matrix acting as the identity maps every line onto itself. -/
theorem not_existsUnique_line_of_forall_smul_eq {g : SL(2, ℝ)} (hg : ∀ z : ℍ, g • z = z) :
    ¬ ∃! L : Set ℍ, (∃ γ : ℝ → ℍ, Isometry γ ∧ Set.range γ = L) ∧
      (fun z => g • z) '' L = L := by
  have hid : (fun z : ℍ => g • z) = id := funext hg
  rintro ⟨L, -, huniq⟩
  have h1 := huniq (Set.range imAxis) ⟨⟨imAxis, isometry_imAxis, rfl⟩, by rw [hid, Set.image_id]⟩
  have h2 := huniq (Set.range unitShiftAxis)
    ⟨⟨unitShiftAxis, isometry_unitShiftAxis, rfl⟩, by rw [hid, Set.image_id]⟩
  exact range_unitShiftAxis_ne_range_imAxis (h2.trans h1.symm)

/-- The Möbius map of `g` maps exactly one line of the upper half-plane onto itself if and only
if the matrix `g` has positive discriminant. -/
theorem existsUnique_line_iff (g : SL(2, ℝ)) :
    (∃! L : Set ℍ, (∃ γ : ℝ → ℍ, Isometry γ ∧ Set.range γ = L) ∧ (fun z => g • z) '' L = L) ↔
      (g : GL (Fin 2) ℝ).IsHyperbolic := by
  rw [Matrix.GeneralLinearGroup.IsHyperbolic, Matrix.IsHyperbolic, discr_coe]
  constructor
  · intro hL
    by_contra hdiscr
    have ht : (g 0 0 + g 1 1) ^ 2 ≤ 4 := by linarith
    by_cases hcen : (g : GL (Fin 2) ℝ) ∈ Subgroup.center (GL (Fin 2) ℝ)
    · exact not_existsUnique_line_of_forall_smul_eq
        (fun z => forall_smul_eq_self_iff_mem_center.mpr hcen z) hL
    have hdet : 0 < ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
    by_cases ht0 : g 0 0 + g 1 1 = 0
    · obtain ⟨h, hh | hh⟩ := exists_conj_slHalfTurn_of_trace_eq_zero g ht0
      · rw [hh, existsUnique_line_conj] at hL
        exact not_existsUnique_line_slHalfTurn hL
      · have hfun : (fun z : ℍ => g • z) = fun z => (h * slHalfTurn * h⁻¹) • z := by
          funext z
          rw [hh, sl_neg_smul]
        rw [hfun, existsUnique_line_conj] at hL
        exact not_existsUnique_line_slHalfTurn hL
    · obtain ⟨L, ⟨⟨γ, hγ, rfl⟩, hinv⟩, -⟩ := hL
      have hmaps := Set.mapsTo_iff_image_subset.mpr hinv.subset
      have h0 := smul_eq_self_of_mapsTo_range hγ hmaps ht ht0 ⟨0, rfl⟩
      have h1 := smul_eq_self_of_mapsTo_range hγ hmaps ht ht0 ⟨1, rfl⟩
      have hell := isElliptic_of_exists_smul_eq_self hdet hcen ⟨γ 0, h0⟩
      have e0 := (gl_smul_eq_self_iff_eq_fixedPt hdet hell).mp h0
      have e1 := (gl_smul_eq_self_iff_eq_fixedPt hdet hell).mp h1
      exact zero_ne_one (hγ.injective (e0.trans e1.symm))
  · intro hdiscr
    obtain ⟨h, a, ha, ha1, rfl⟩ := exists_conj_slDilation g (by linarith)
    rw [existsUnique_line_conj]
    exact existsUnique_line_slDilation ha ha1

/-- The discriminant of the matrix `slDilation a ha` is `(a - a⁻¹) ^ 2`. -/
theorem discr_coe_slDilation (a : ℝ) (ha : a ≠ 0) :
    ((slDilation a ha : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).discr = (a - a⁻¹) ^ 2 := by
  rw [coe_slDilation]
  simp [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  field_simp
  ring

/-- The discriminant of the matrix `slDilation a ha` is positive when `a ^ 2 ≠ 1`. -/
theorem discr_coe_slDilation_pos {a : ℝ} (ha : a ≠ 0) (ha1 : a ^ 2 ≠ 1) :
    0 < ((slDilation a ha : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).discr := by
  rw [discr_coe_slDilation]
  refine lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ?_))
  intro h
  apply ha1
  have h' : a = a⁻¹ := sub_eq_zero.mp h
  rw [sq, ← mul_inv_cancel₀ ha]
  exact congrArg (a * ·) h'

/-- The discriminant of the matrix `slTranslation b` is zero. -/
theorem discr_coe_slTranslation (b : ℝ) :
    ((slTranslation b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).discr = 0 := by
  rw [coe_slTranslation]
  simp [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  norm_num

/-- The matrix `slTranslation b` is parabolic when `b ≠ 0`. -/
theorem isParabolic_slTranslation {b : ℝ} (hb : b ≠ 0) :
    (slTranslation b : GL (Fin 2) ℝ).IsParabolic := by
  refine ⟨?_, discr_coe_slTranslation b⟩
  rintro ⟨a, ha⟩
  rw [coe_slTranslation] at ha
  have h := congrFun (congrFun ha 0) 1
  simp at h
  exact hb h.symm

/-- The discriminant of the matrix `slHalfTurn` is `-4`. -/
theorem discr_coe_slHalfTurn :
    ((slHalfTurn : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).discr = -4 := by
  rw [coe_slHalfTurn]
  simp [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- A translation `z ↦ z + b` with `b ≠ 0` fixes no point of the upper half-plane. -/
theorem slTranslation_smul_ne (b : ℝ) (hb : b ≠ 0) (z : ℍ) : slTranslation b • z ≠ z := by
  intro h
  have h1 := congrArg (fun w : ℍ => (w : ℂ)) h
  simp only [coe_slTranslation_smul] at h1
  have h2 : (b : ℂ) = 0 := by linear_combination h1
  exact hb (by exact_mod_cast h2)

/-- A dilation `z ↦ a² z` with `a ^ 2 ≠ 1` fixes no point of the upper half-plane. -/
theorem slDilation_smul_ne {a : ℝ} (ha : a ≠ 0) (ha1 : a ^ 2 ≠ 1) (z : ℍ) :
    slDilation a ha • z ≠ z := by
  intro h
  have h1 := congrArg (fun w : ℍ => (w : ℂ)) h
  simp only [coe_slDilation_smul] at h1
  have h3 : (((a ^ 2 : ℝ) : ℂ) - 1) * (z : ℂ) = 0 := by
    rw [sub_mul, one_mul, h1, sub_self]
  rcases mul_eq_zero.mp h3 with h4 | h4
  · apply ha1
    have h5 : ((a ^ 2 : ℝ) : ℂ) = 1 := sub_eq_zero.mp h4
    exact_mod_cast h5
  · exact z.ne_zero h4

end UpperHalfPlane
