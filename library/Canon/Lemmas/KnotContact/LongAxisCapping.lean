/-
A capping operator at the long axis of the ellipse.
-/
import Canon.Lemmas.KnotContact.AxisChord
import Canon.Lemmas.KnotContact.ConeFrame
import Canon.Lemmas.KnotContact.FlowStructure
import Canon.Lemmas.KnotContact.HalfPlane.Winding
import Canon.Lemmas.KnotContact.LagrangianForms
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# A capping operator at the long axis

For `flowStructure` the operator of the cylinder over a chord is the plain one, so a capping
operator at the long axis of the ellipse splits into three scalar equations on the half plane,
whose lines turn by `0`, by `turnFirst π` and by `turnSecond π`.  They are onto and their kernels
have the dimensions `1`, `1` and `2`, framed by values at `0` and at `1`.

## Main statements

* `KnotContact.LongAxisCapping.nonempty_framedCapping`.
-/

noncomputable section

namespace KnotContact.LongAxisCapping

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology ComplexConjugate
open Complex (I)

/-! ### One coordinate -/

/-- The scalar operator for the turning `α`. -/
def lineOperator (α : ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderivWithin ℝ u upperHalf z 1 + I * fderivWithin ℝ u upperHalf z I + windingPotential α z * u z

/-- The unit value of the turning factor at a boundary point. -/
def lineDir (α : ℝ) (s : ℝ) : ℂ :=
  Complex.exp ((α * (cutLog s).im : ℝ) * I)

theorem winding_eq_mul_lineDir (α s : ℝ) :
    winding α s = (Real.exp (α * (cutLog s).re) : ℂ) * lineDir α s :=
  winding_ofReal α s

theorem contDiff_lineDir (α : ℝ) : ContDiff ℝ ∞ (lineDir α) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => cutLog (s : ℂ) := contDiffOn_univ.1
    (contDiffOn_cutLog.comp Complex.ofRealCLM.contDiff.contDiffOn fun s _ => by simp [upperHalf])
  exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Complex.imCLM.contDiff.comp h))).mul
      contDiff_const)

theorem lineOperator_mul (α : ℝ) (c : ℂ) {η u : ℂ → ℂ} (hη : ContDiffOn ℝ ∞ η upperHalf)
    (hu : EqOn u (fun v => c * winding α v * η v) upperHalf) {z : ℂ} (hz : z ∈ upperHalf) :
    lineOperator α u z =
      c * winding α z * (fderivWithin ℝ η upperHalf z 1 + I * fderivWithin ℝ η upperHalf z I) := by
  rw [lineOperator, fderivWithin_congr hu (hu hz), hu hz]
  exact winding_equation α c hz ((hη z hz).differentiableWithinAt (by simp))

/-- A solution with its boundary values on the turning line and below the growth that the kernel
allows comes from real constants. -/
theorem exists_eq_kernel (α γ : ℝ) {c : ℂ} (hc : c ≠ 0) {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ ∞ u upperHalf) (heq : ∀ z ∈ upperHalf, lineOperator α u z = 0)
    (hr : ∀ s : ℝ, ∃ t : ℝ, u s = t * (c * lineDir α s))
    (hb : IsExpBound 0 γ fun w => u (Complex.exp w) * (winding α (Complex.exp w))⁻¹) :
    ∃ η : ℂ → ℂ, EqOn u (fun v => c * winding α v * η v) upperHalf ∧
      (γ < 1 → ∀ z ∈ upperHalf, η z = η 0) ∧
      (γ < 2 → ∀ z ∈ upperHalf, η z = η 0 + z * (η 1 - η 0)) := by
  set η : ℂ → ℂ := fun v => c⁻¹ * (u v * (winding α v)⁻¹)
  have hηu : EqOn u (fun v => c * winding α v * η v) upperHalf := fun v _ => by
    have := winding_ne_zero α v
    simp only [η]
    field_simp
  have hη : ContDiffOn ℝ ∞ η upperHalf :=
    contDiffOn_const.mul (hu.mul ((contDiffOn_winding α).inv fun v _ => winding_ne_zero α v))
  have hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℝ η z ∧
      fderiv ℝ η z 1 + I * fderiv ℝ η z I = 0 := by
    intro z hz
    have hn := upperHalf_mem_nhds hz
    refine ⟨(hη.contDiffAt hn).differentiableAt (by simp), ?_⟩
    have := lineOperator_mul α c hη hηu hz.le
    rw [heq z hz.le, fderivWithin_of_mem_nhds hn] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero hc (winding_ne_zero α z))
  have hre : ∀ s : ℝ, (η s).im = 0 := fun s => by
    obtain ⟨t, ht⟩ := hr s
    have h1 := (Real.exp_pos (α * (cutLog (s : ℂ)).re)).ne'
    have h2 : lineDir α s ≠ 0 := Complex.exp_ne_zero _
    have : η s = ((t / Real.exp (α * (cutLog (s : ℂ)).re) : ℝ) : ℂ) := by
      simp only [η, ht, winding_eq_mul_lineDir]
      push_cast
      field_simp
    rw [this, Complex.ofReal_im]
  have hbη : IsExpBound 0 γ fun w => η (Complex.exp w) := hb.const_mul c⁻¹
  refine ⟨η, hηu, fun h z hz => ?_, fun h z hz => ?_⟩
  · obtain ⟨C, -, hC⟩ := exists_norm_le_of_expBound hη.continuousOn
      (hbη.mono le_rfl (le_max_left γ 0))
    exact eq_const_of_equation hη.continuousOn hd hre hC (le_max_right _ _) (max_lt h one_pos) hz
  · obtain ⟨C, -, hC⟩ := exists_norm_le_of_expBound hη.continuousOn
      (hbη.mono le_rfl (le_max_left γ 1))
    exact eq_affine_of_equation hη.continuousOn hd hre hC (le_max_right _ _)
      (max_lt h one_lt_two) hz

/-- The equation of one coordinate has a solution for every admitted right-hand side. -/
theorem exists_line_solution (α : ℝ) (m : ℕ) (h1 : 0 ≤ α + m) (h2 : α + m < 1) {c : ℂ}
    (hc : c ≠ 0) {φ : ℂ → ℂ} (hφ : ContDiffOn ℝ ∞ φ upperHalf)
    (hb : IsExpBelow 0 fun w => conj (Complex.exp w) * φ (Complex.exp w)) :
    ∃ η : ℂ → ℂ, ContDiffOn ℝ ∞ η upperHalf ∧ (∀ s : ℝ, (η s).im = 0) ∧
      IsExpBelow (-α) (fun w => η (Complex.exp w)) ∧
      ∀ u : ℂ → ℂ, ∀ η' : ℂ → ℂ, ContDiffOn ℝ ∞ η' upperHalf →
        EqOn u (fun v => c * winding α v * (η v + η' v)) upperHalf →
        (∀ z ∈ upperHalf,
          fderivWithin ℝ η' upperHalf z 1 + I * fderivWithin ℝ η' upperHalf z I = 0) →
        ∀ z ∈ upperHalf, lineOperator α u z = φ z := by
  set g : ℂ → ℂ := fun z => c⁻¹ * (φ z * winding (-α) z) with hg
  have hgs : ContDiffOn ℝ ∞ g upperHalf :=
    contDiffOn_const.mul (hφ.mul (contDiffOn_winding _))
  have hexp : ∀ n, IsExpBound n (-1) fun w : ℂ => conj (Complex.exp (((-1 : ℝ) : ℂ) * w)) :=
    fun n => by simpa using (isExpBound_exp (-1) n).clm_comp Complex.conjCLE.toContinuousLinearMap
  have hgb : IsExpBelow ((m : ℝ) - (1 + α + m)) fun w => g (Complex.exp w) := by
    have := ((hb.mul hexp).mul fun n => isExpBound_winding (-α) n).clm_comp
      (ContinuousLinearMap.mul ℝ ℂ c⁻¹)
    refine (this.mono (by linarith)).congr fun w _ => ?_
    simp only [g, ContinuousLinearMap.mul_apply', Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_mul, Complex.exp_neg, map_inv₀]
    have : conj (Complex.exp w) ≠ 0 := by simp [Complex.exp_ne_zero]
    field_simp
  obtain ⟨η, hη, hre, heq, hbη⟩ :=
    exists_real_solution m (β := 1 + α + m) (by linarith) (by linarith) hgs hgb
  refine ⟨η, hη, hre, hbη.mono (by linarith), fun u η' hη' hu heq' z hz => ?_⟩
  have hd : ∀ {f : ℂ → ℂ}, ContDiffOn ℝ ∞ f upperHalf → DifferentiableWithinAt ℝ f upperHalf z :=
    fun hf => (hf z hz).differentiableWithinAt (by simp)
  rw [lineOperator_mul α c (η := fun v => η v + η' v) (hη.add hη') hu hz,
    fderivWithin_fun_add (uniqueDiffOn_upperHalf z hz) (hd hη) (hd hη')]
  have hw := winding_ne_zero α z
  have e : c * winding α z * g z = φ z := by
    simp only [g, winding_neg]
    field_simp
  simp only [add_apply]
  linear_combination (c * winding α z) * (heq z hz) + (c * winding α z) * (heq' z hz) + e

/-! ### The data -/

/-- The turning of the coordinate across the knot. -/
def turnFirst : ℝ := Real.arctan (12 / 5) / Real.pi - 1

/-- The turning of the coordinate about the knot. -/
def turnSecond : ℝ := Real.arctan (4 / 3) / Real.pi - 2

theorem turnFirst_mem : -1 < turnFirst ∧ turnFirst < -(1 / 2) := by
  have h1 := Real.arctan_pos.2 (show (0 : ℝ) < 12 / 5 by norm_num)
  have h2 : Real.arctan (12 / 5) / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two (12 / 5)]
  constructor <;> simp only [turnFirst] <;> linarith [div_pos h1 Real.pi_pos]

theorem turnSecond_mem : -2 < turnSecond ∧ turnSecond < -(3 / 2) := by
  have h1 := Real.arctan_pos.2 (show (0 : ℝ) < 4 / 3 by norm_num)
  have h2 : Real.arctan (4 / 3) / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two (4 / 3)]
  constructor <;> simp only [turnSecond] <;> linarith [div_pos h1 Real.pi_pos]

/-- The turnings of the three coordinates. -/
def turn : Fin 3 → ℝ := ![0, turnFirst, turnSecond]

/-- The lines of the three coordinates at the beginning of the chord. -/
def line : Fin 3 → ℂ := ![I, -3 + 2 * I, 2 - I]

theorem line_ne_zero (i : Fin 3) : line i ≠ 0 := by
  fin_cases i <;> simp [line, Complex.ext_iff]

/-- The frame vector that spans the line of each coordinate. -/
def index : Fin 3 → Fin 3 := ![2, 0, 1]

/-- The boundary condition. -/
def frame (s : ℝ) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (index i)).smulRight
      (line i * lineDir (turn i) s)

/-- The term of order zero. -/
def potential (z : ℂ) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.mul ℝ ℂ (windingPotential (turn i) z)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i)

theorem frame_apply (s : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    frame s v i = (v (index i) : ℂ) * (line i * lineDir (turn i) s) := by
  simp [frame]

theorem potential_apply (z : ℂ) (v : Vec) (i : Fin 3) :
    potential z v i = windingPotential (turn i) z * v i := rfl

theorem lineDir_pos (i : Fin 3) {s : ℝ} (hs : 2 ≤ s) : lineDir (turn i) s = 1 := by
  simp [lineDir, cutLog_im_pos hs]

/-- At the end of the chord the lines are turned to these. -/
theorem lineDir_neg {s : ℝ} (hs : s ≤ -2) :
    line 0 * lineDir (turn 0) s = I ∧ line 1 * lineDir (turn 1) s = 3 + 2 * I ∧
      line 2 * lineDir (turn 2) s = 2 + I := by
  have e1 : lineDir turnFirst s = -((5 / 13 : ℝ) + (12 / 13 : ℝ) * I) := by
    have h13 : √(1 + (12 / 5 : ℝ) ^ 2) = 13 / 5 := by
      rw [show 1 + (12 / 5 : ℝ) ^ 2 = (13 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [lineDir, cutLog_im_neg hs, show turnFirst * Real.pi = Real.arctan (12 / 5) - Real.pi by
      rw [turnFirst]; field_simp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_sub_pi, Real.sin_sub_pi, Real.cos_arctan, Real.sin_arctan, h13]
    push_cast
    ring
  have e2 : lineDir turnSecond s = (3 / 5 : ℝ) + (4 / 5 : ℝ) * I := by
    have h5 : √(1 + (4 / 3 : ℝ) ^ 2) = 5 / 3 := by
      rw [show 1 + (4 / 3 : ℝ) ^ 2 = (5 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [lineDir, cutLog_im_neg hs, show turnSecond * Real.pi = Real.arctan (4 / 3) - 2 * Real.pi by
      rw [turnSecond]; field_simp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_sub_two_pi, Real.sin_sub_two_pi, Real.cos_arctan, Real.sin_arctan, h5]
    push_cast
    ring
  refine ⟨by simp [line, turn, lineDir], ?_, ?_⟩
  · simp only [line, turn, Matrix.cons_val_one, Matrix.cons_val_zero, e1]
    apply Complex.ext <;> simp <;> norm_num
  · simp only [line, turn, Matrix.cons_val, e2]
    apply Complex.ext <;> simp <;> norm_num

theorem parameter_axis {x : ℝ} (hx : x = 2 ∨ x = -2) :
    Real.cos (parameter ellipse !₂[x, 0, 0]) = x / 2 ∧
      Real.sin (parameter ellipse !₂[x, 0, 0]) = 0 := by
  have h : ellipse 0 (parameter ellipse !₂[x, 0, 0]) = !₂[x, 0, 0] := by
    rcases hx with rfl | rfl
    · exact Function.invFun_eq ⟨0, by simp [ellipse_apply]⟩
    · exact Function.invFun_eq ⟨Real.pi, by simp [ellipse_apply]⟩
  rw [ellipse_apply] at h
  have h0 := congrArg (fun v : Space => v 0) h
  have h1 := congrArg (fun v : Space => v 1) h
  simp at h0 h1
  exact ⟨by linarith, h1⟩

theorem frame_eq_start {s : ℝ} (hs : 2 ≤ s) :
    frame s = coneCondition ellipse flowStructure longAxis.start := by
  have hp : ‖(!₂[-1, 0, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  have hT : ‖(!₂[0, 1, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  obtain ⟨c2, s2⟩ := parameter_axis (x := 2) (Or.inl rfl)
  refine ContinuousLinearMap.ext fun v => ?_
  have hne : longAxis.start.2 ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_chord_covector]; exact one_ne_zero)
  rw [coneCondition, ContinuousLinearMap.comp_apply,
    FurtherNotions.ConormalCone.coneFrame_eq (FurtherNotions.ConormalCone.start_mem longAxis)]
  refine (inverse_complexFrame_flowStructure hne ?_).symm
  rw [complexFrame_flowStructure, flowStructure_horizontal]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [frame_apply, index, line, lineDir_pos _ hs, horizontalRe, horizontalIm,
      Fin.sum_univ_three, longAxis_start, c2, s2, hp, hT, cross, crossProduct, deriv_ellipse,
      deriv_deriv_ellipse, PiLp.inner_apply] <;> ring

theorem frame_eq_finish {s : ℝ} (hs : s ≤ -2) :
    frame s = coneCondition ellipse flowStructure longAxis.finish := by
  have hp : ‖(!₂[-1, 0, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  have hT : ‖(!₂[0, -1, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  obtain ⟨c3, s3⟩ := parameter_axis (x := -2) (Or.inr rfl)
  obtain ⟨d0, d1, d2⟩ := lineDir_neg hs
  have e2 : longAxis.finish.2 = !₂[-1, 0, 0] := rfl
  refine ContinuousLinearMap.ext fun v => ?_
  have hF : frame s v = fun i => (v (index i) : ℂ) * ![I, 3 + 2 * I, 2 + I] i := by
    funext i
    rw [frame_apply]
    fin_cases i <;> simp [d0, d1, d2]
  have hne : longAxis.finish.2 ≠ 0 := by
    rw [e2]
    exact norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
  rw [coneCondition, ContinuousLinearMap.comp_apply,
    FurtherNotions.ConormalCone.coneFrame_eq (FurtherNotions.ConormalCone.finish_mem longAxis)]
  refine (inverse_complexFrame_flowStructure hne ?_).symm
  rw [complexFrame_flowStructure, flowStructure_horizontal]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [hF, index, horizontalRe, horizontalIm, Fin.sum_univ_three, longAxis_finish, e2, c3, s3,
      hp, hT, cross, crossProduct, deriv_ellipse, deriv_deriv_ellipse, PiLp.inner_apply] <;> ring

theorem radialVector_longAxis : radialVector flowStructure longAxis = ![I, 0, 0] := by
  refine inverse_complexFrame_flowStructure
    (norm_ne_zero_iff.1 (by rw [norm_chord_covector]; exact one_ne_zero)) ?_
  rw [complexFrame_flowStructure, flowStructure_horizontal]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [horizontalRe, horizontalIm, longAxis_start, PiLp.inner_apply,
      Fin.sum_univ_three, norm_vec_eq_one (show (-1 : ℝ) * -1 + 0 * 0 + 0 * 0 = 1 by norm_num)]

theorem isStatic_data : IsStatic flowStructure longAxis frame potential := by
  refine ⟨3, fun s hs => frame_eq_start (by linarith), fun s hs => frame_eq_finish (by linarith),
    fun z hz hr v => ?_⟩
  have hw : (z.arg : ℂ) * I ∈ endStrip := by
    simp [endStrip, Complex.arg_nonneg_iff.2 (show 0 ≤ z.im from hz), Complex.arg_le_pi]
  rw [linearPotential_flowStructure longAxis hw]
  funext i
  simp [potential_apply, windingPotential_far _ hz hr]

/-! ### The framing -/

theorem puncturedHalf_none : puncturedHalf (Fin.elim0 : Fin 0 → ℝ) = upperHalf := by
  ext z
  simp [puncturedHalf, upperHalf]

theorem dbarOperator_apply {u : ℂ → Vec} (hu : ContDiffOn ℝ ∞ u upperHalf) {z : ℂ}
    (hz : z ∈ upperHalf) (i : Fin 3) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) potential u z i =
      lineOperator (turn i) (fun v => u v i) z := by
  have hd := ((hu z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hi := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt
    (x := u z)).comp_hasFDerivWithinAt z hd
  have e : fderivWithin ℝ (fun v => u v i) upperHalf z =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).comp
        (fderivWithin ℝ u upperHalf z) :=
    hi.fderivWithin (uniqueDiffOn_upperHalf z hz)
  rw [dbarOperator, if_pos (by rwa [puncturedHalf_none]), lineOperator, e]
  simp [potential_apply]

/-- The coordinate read by each form. -/
def formIndex : Fin 4 → Fin 3 := ![0, 1, 2, 2]

/-- The point at which each form reads it. -/
def formPoint : Fin 4 → ℂ := ![0, 0, 0, 1]

/-- The four forms. -/
def form (j : Fin 4) (u : ℂ → Vec) : ℝ :=
  (u (formPoint j) (formIndex j)).im

theorem form_mem (j : Fin 4) :
    (fun u => form j u) ∈ discForms (Fin.elim0 : Fin 0 → ℝ) := by
  refine Submodule.subset_span ⟨formPoint j, ?_,
    Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) (formIndex j)),
    rfl⟩
  rw [puncturedHalf_none]
  fin_cases j <;> simp [formPoint, upperHalf]

/-- The growth allowed in the quotient of each coordinate by its turning factor. -/
theorem exists_growth {u : ℂ → Vec} (hu : ContDiffOn ℝ ∞ u upperHalf) {a : ℝ}
    (hd : IsExpDecaying 1 fun w => u (Complex.exp w) - a • (![I, 0, 0] : Vec)) :
    ∃ γ : Fin 3 → ℝ, γ 0 < 1 ∧ γ 1 < 1 ∧ γ 2 < 2 ∧
      ∀ i, IsExpBound 0 (γ i) fun w =>
        u (Complex.exp w) i * (winding (turn i) (Complex.exp w))⁻¹ := by
  have hsm : ContDiffOn ℝ ∞ (fun w => u (Complex.exp w) - a • (![I, 0, 0] : Vec)) endStrip :=
    (hu.comp (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn mapsTo_exp_upperHalf).sub contDiffOn_const
  have h0 := isExpBelow_zero_iff.2 ⟨hsm, hd⟩
  have hi : ∀ i, ∃ δ : ℝ, 0 < δ ∧ IsExpBound 0 (max (-turn i - δ) (-turn i + -δ)) fun w =>
      (u (Complex.exp w) - a • (![I, 0, 0] : Vec)) i *
        (winding (turn i) (Complex.exp w))⁻¹ := fun i => by
    obtain ⟨δ, hδ, hb⟩ := h0 0
    refine ⟨δ, hδ, ?_⟩
    have := (hb.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i)).mul
      (isExpBound_winding (-turn i) 0)
    refine (this.congr fun w _ => ?_).mono le_rfl
      (le_of_eq_of_le (by ring) (le_max_left _ _))
    rw [winding_neg]
    rfl
  choose δ hδ hb using hi
  refine ⟨fun i => max (-turn i - δ i) (if i = 0 then 0 else -turn i - δ i), ?_, ?_, ?_,
    fun i => ?_⟩
  · simp [turn]
    linarith [hδ 0]
  · simp [turn]
    linarith [hδ 1, turnFirst_mem.1]
  · simp [turn]
    linarith [hδ 2, turnSecond_mem.1]
  · have h1 := (hb i).mono le_rfl (γ' := max (-turn i - δ i) (if i = 0 then 0 else -turn i - δ i))
      (by rw [sub_eq_add_neg, max_self]; exact le_max_left _ _)
    rcases eq_or_ne i 0 with rfl | hne
    · have hc : IsExpBound 0 0 fun w : ℂ => ((a : ℂ) * I) := isExpBound_const 0 _
      have := h1.add (hc.mono le_rfl (le_max_right (-turn 0 - δ 0) 0))
      refine this.congr fun w _ => ?_
      simp [turn, winding]
    · refine h1.congr fun w _ => ?_
      fin_cases i <;> simp at hne ⊢

theorem eq_of_equation {u u' : ℂ → Vec}
    (hu : u ∈ discSections (Fin.elim0 : Fin 0 → ℝ) frame ![I, 0, 0])
    (hu' : u' ∈ discSections (Fin.elim0 : Fin 0 → ℝ) frame ![I, 0, 0])
    (hD : ∀ z, dbarOperator (Fin.elim0 : Fin 0 → ℝ) potential u z =
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) potential u' z)
    (hQ : ∀ j, form j u = form j u') : u = u' := by
  obtain ⟨hz, hs, hbd, -, a, ha⟩ := hu
  obtain ⟨hz', hs', hbd', -, a', ha'⟩ := hu'
  rw [puncturedHalf_none] at hs hs' hz hz'
  obtain ⟨γ, g0, g1, g2, hγ⟩ := exists_growth hs ha
  obtain ⟨γ', g0', g1', g2', hγ'⟩ := exists_growth hs' ha'
  have hker : ∀ i, ∃ η : ℂ → ℂ,
      EqOn (fun v => u v i - u' v i) (fun v => line i * winding (turn i) v * η v) upperHalf ∧
      (max (γ i) (γ' i) < 1 → ∀ z ∈ upperHalf, η z = η 0) ∧
      (max (γ i) (γ' i) < 2 → ∀ z ∈ upperHalf, η z = η 0 + z * (η 1 - η 0)) := by
    intro i
    have c1 : ContDiffOn ℝ ∞ (fun v => u v i) upperHalf := contDiffOn_pi.1 hs i
    have c2 : ContDiffOn ℝ ∞ (fun v => u' v i) upperHalf := contDiffOn_pi.1 hs' i
    refine exists_eq_kernel (turn i) _ (line_ne_zero i) (c1.sub c2) (fun z hz => ?_)
      (fun s => ?_) ?_
    · have h := congrFun (hD z) i
      rw [dbarOperator_apply hs hz, dbarOperator_apply hs' hz] at h
      have := fderivWithin_fun_sub (uniqueDiffOn_upperHalf z hz)
        ((c1 z hz).differentiableWithinAt (by simp)) ((c2 z hz).differentiableWithinAt (by simp))
      simp only [lineOperator] at h ⊢
      rw [this]
      simp only [sub_apply]
      linear_combination h
    · obtain ⟨v, hv⟩ := hbd s (fun j => j.elim0)
      obtain ⟨v', hv'⟩ := hbd' s (fun j => j.elim0)
      refine ⟨v (index i) - v' (index i), ?_⟩
      rw [← hv, ← hv', frame_apply, frame_apply]
      push_cast
      ring
    · have := ((hγ i).mono le_rfl (le_max_left (γ i) (γ' i))).add
        (((hγ' i).mono le_rfl (le_max_right (γ i) (γ' i))).const_mul (-1))
      refine this.congr fun w _ => ?_
      simp only [Pi.add_apply]
      ring
  have hcoord : ∀ i, ∀ z ∈ upperHalf, u z i - u' z i = 0 := by
    choose η hη hc ha' using hker
    have h0 : (0 : ℂ) ∈ upperHalf := by simp [upperHalf]
    have h1 : (1 : ℂ) ∈ upperHalf := by simp [upperHalf]
    have hre : ∀ i (s : ℝ), ∃ t : ℝ, u s i - u' s i = t * (line i * lineDir (turn i) s) :=
      fun i s => by
        obtain ⟨v, hv⟩ := hbd s (fun j => j.elim0)
        obtain ⟨v', hv'⟩ := hbd' s (fun j => j.elim0)
        refine ⟨v (index i) - v' (index i), ?_⟩
        rw [← hv, ← hv', frame_apply, frame_apply]
        push_cast
        ring
    have hnull : ∀ (i : Fin 3) (s : ℝ), |s| ≤ 1 → (u s i).im = (u' s i).im → η i s = 0 := by
      intro i s hs1 he
      have hn : ‖(s : ℂ)‖ ≤ 1 := by simpa using hs1
      have hsU : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
      obtain ⟨t, ht⟩ := hre i s
      have e : lineDir (turn i) s = 1 := by
        simp [lineDir, cutLog_of_le_one hn]
      rw [e, mul_one] at ht
      have him : t * (line i).im = 0 := by
        have := congrArg Complex.im ht
        simpa [he] using this.symm
      have hli : (line i).im ≠ 0 := by fin_cases i <;> simp [line]
      have ht0 : t = 0 := (mul_eq_zero.1 him).resolve_right hli
      have := hη i hsU
      simp only [ht, ht0, winding_of_le_one _ hn, mul_one, Complex.ofReal_zero, zero_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (line_ne_zero i)
    have q0 := hQ 0
    have q1 := hQ 1
    have q2 := hQ 2
    have q3 := hQ 3
    simp only [form, formPoint, formIndex, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at q0 q1 q2 q3
    have n0 := hnull 0 0 (by simp) (by simpa using q0)
    have n1 := hnull 1 0 (by simp) (by simpa using q1)
    have n2 := hnull 2 0 (by simp) (by simpa using q2)
    have n3 := hnull 2 1 (by simp) (by simpa using q3)
    simp only [Complex.ofReal_zero, Complex.ofReal_one] at n0 n1 n2 n3
    intro i z hz
    have hzero : η i z = 0 := by
      fin_cases i
      · exact (hc 0 (max_lt g0 g0') z hz).trans n0
      · exact (hc 1 (max_lt g1 g1') z hz).trans n1
      · exact (ha' 2 (max_lt g2 g2') z hz).trans (by rw [n2, n3]; simp)
    simpa [hzero] using hη i hz
  funext z i
  by_cases hzU : z ∈ upperHalf
  · exact sub_eq_zero.1 (hcoord i z hzU)
  · rw [hz z hzU, hz' z hzU]

/-- Decay of all three coordinates is decay. -/
theorem isExpBelow_pi {γ : ℝ} {g : ℂ → Vec} (h : ∀ i, IsExpBelow γ fun w => g w i) :
    IsExpBelow γ g := by
  have e : ∀ i : Fin 3, IsExpBelow γ fun w => (Pi.single i (g w i) : Vec) := fun i => by
    simpa using (h i).clm_comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℂ) i)
  refine (((e 0).add (e 1)).add (e 2)).congr fun w _ => ?_
  funext j
  fin_cases j <;> simp

theorem exists_solution {f : ℂ → Vec} (hf : f ∈ discTargets (Fin.elim0 : Fin 0 → ℝ))
    (y : Fin 4 → ℝ) :
    ∃ u ∈ discSections (Fin.elim0 : Fin 0 → ℝ) frame ![I, 0, 0],
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) potential u = f ∧ ∀ j, form j u = y j := by
  classical
  obtain ⟨hz, hs, -, hd⟩ := hf
  rw [puncturedHalf_none] at hs hz
  have hsm : ContDiffOn ℝ ∞ (fun w => conj (Complex.exp w) • f (Complex.exp w)) endStrip :=
    (Complex.conjCLE.contDiff.comp_contDiffOn (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn).smul
      (hs.comp (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn mapsTo_exp_upperHalf)
  have hb := isExpBelow_zero_iff.2 ⟨hsm, hd⟩
  have hbi : ∀ i, IsExpBelow 0 fun w => conj (Complex.exp w) * f (Complex.exp w) i := fun i => by
    simpa using hb.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i)
  let m : Fin 3 → ℕ := ![0, 1, 2]
  have hm : ∀ i, 0 ≤ turn i + m i ∧ turn i + m i < 1 := by
    intro i
    have := turnFirst_mem
    have := turnSecond_mem
    fin_cases i <;> simp [turn, m] <;> constructor <;> linarith
  choose η hη hre hbη hsol using fun i => exists_line_solution (turn i) (m i) (hm i).1 (hm i).2
    (line_ne_zero i) (contDiffOn_pi.1 hs i) (hbi i)
  -- the real constants that give the forms their values
  let A : Fin 3 → ℝ := ![y 0 - (η 0 0).re, y 1 / 2 - (η 1 0).re, -(y 2) - (η 2 0).re]
  let B : Fin 3 → ℝ := ![0, 0, -(y 3) - (η 2 1).re - A 2]
  let aff : Fin 3 → ℂ → ℂ := fun i z => (A i : ℂ) + (B i : ℂ) * z
  set u : ℂ → Vec := fun z => if z ∈ upperHalf then
    fun i => line i * winding (turn i) z * (η i z + aff i z) else 0 with hu
  have hue : ∀ i, EqOn (fun v => u v i)
      (fun v => line i * winding (turn i) v * (η i v + aff i v)) upperHalf := fun i v hv => by
    simp [u, hv]
  have haff : ∀ i, ContDiff ℝ ∞ (aff i) := fun i =>
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hus : ContDiffOn ℝ ∞ u upperHalf := contDiffOn_pi.2 fun i =>
    ((contDiffOn_const.mul (contDiffOn_winding _)).mul ((hη i).add (haff i).contDiffOn)).congr
      (hue i)
  have haffeq : ∀ i, ∀ z ∈ upperHalf,
      fderivWithin ℝ (aff i) upperHalf z 1 + I * fderivWithin ℝ (aff i) upperHalf z I = 0 := by
    intro i z hz
    have h : HasDerivAt (aff i) (B i : ℂ) z := by
      simpa [aff] using ((hasDerivAt_id z).const_mul (B i : ℂ)).const_add (A i : ℂ)
    rw [(h.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_upperHalf z hz)]
    simp [← mul_assoc]
  refine ⟨u, ⟨fun z hz => ?_, by rwa [puncturedHalf_none], fun s _ => ?_, fun i => i.elim0,
    A 0, ?_⟩, ?_, fun j => ?_⟩
  · rw [puncturedHalf_none] at hz
    simp [u, hz]
  · have hsU : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
    have key : ∀ i, u s i = ((Real.exp (turn i * (cutLog s).re) *
        ((η i s).re + (A i + B i * s)) : ℝ) : ℂ) * (line i * lineDir (turn i) s) := fun i => by
      have hr : η i s = ((η i s).re : ℂ) := Complex.ext (by simp) (by simp [hre i s])
      rw [show u s i = _ from hue i hsU]
      simp only [winding_eq_mul_lineDir]
      rw [hr]
      simp only [aff, Complex.ofReal_re]
      push_cast
      ring
    let t : Fin 3 → ℝ := fun i =>
      Real.exp (turn i * (cutLog s).re) * ((η i s).re + (A i + B i * s))
    refine ⟨![t 1, t 2, t 0], funext fun i => ?_⟩
    rw [frame_apply, key i]
    fin_cases i <;> simp [index, t]
  · refine (isExpBelow_zero_iff.1 (isExpBelow_pi fun i => ?_)).2
    have h1 : IsExpBelow 0 fun w =>
        η i (Complex.exp w) * winding (turn i) (Complex.exp w) * line i := by
      have := (((hbη i).mul fun n => isExpBound_winding (turn i) n).mul
        fun n => isExpBound_const n (line i))
      exact this.mono (by linarith)
    fin_cases i
    · refine h1.congr fun w hw => ?_
      have := hue 0 (mapsTo_exp_upperHalf hw)
      simp only at this
      simp [this, turn, winding, line, aff, B]
      ring
    · have hk : IsExpBelow 0 fun w => (A 1 : ℂ) * winding (turn 1) (Complex.exp w) * line 1 := by
        refine isExpBelow_of_bound (γ' := turn 1) (fun n => ?_)
          (show turn 1 < 0 by simp [turn]; linarith [turnFirst_mem.2])
        simpa using ((isExpBound_const n (A 1 : ℂ)).mul (isExpBound_winding (turn 1) n)).mul
          (isExpBound_const n (line 1))
      refine (h1.add hk).congr fun w hw => ?_
      have := hue 1 (mapsTo_exp_upperHalf hw)
      simp only at this
      simp [this, aff, B]
      ring
    · have hk : IsExpBelow 0 fun w =>
          aff 2 (Complex.exp w) * winding (turn 2) (Complex.exp w) * line 2 := by
        refine isExpBelow_of_bound (γ' := 1 + turn 2) (fun n => ?_)
          (show 1 + turn 2 < 0 by simp [turn]; linarith [turnSecond_mem.2])
        have ha : IsExpBound n 1 fun w => aff 2 (Complex.exp w) := by
          have := ((isExpBound_const n (A 2 : ℂ)).mono le_rfl zero_le_one).add
            ((isExpBound_exp 1 n).const_mul (B 2 : ℂ))
          simp only [Complex.ofReal_one, one_mul] at this
          exact this
        simpa using (ha.mul (isExpBound_winding (turn 2) n)).mul (isExpBound_const n (line 2))
      refine (h1.add hk).congr fun w hw => ?_
      have := hue 2 (mapsTo_exp_upperHalf hw)
      simp only at this
      simp [this]
      ring
  · funext z i
    by_cases hzU : z ∈ upperHalf
    · rw [dbarOperator_apply hus hzU]
      exact hsol i (fun v => u v i) (aff i) (haff i).contDiffOn (hue i) (haffeq i) z hzU
    · rw [dbarOperator, if_neg (by rwa [puncturedHalf_none]), hz z hzU]
  · have h0 : (0 : ℂ) ∈ upperHalf := by simp [upperHalf]
    have h1 : (1 : ℂ) ∈ upperHalf := by simp [upperHalf]
    have r : ∀ i (s : ℝ), (η i s).im = 0 := hre
    have r00 := r 0 0
    have r10 := r 1 0
    have r20 := r 2 0
    have r21 := r 2 1
    simp only [Complex.ofReal_zero, Complex.ofReal_one] at r00 r10 r20 r21
    fin_cases j <;>
      simp [form, formPoint, formIndex, u, h0, h1, winding_of_le_one, aff, A, B, line, r00, r10,
        r20, r21] <;> ring

/-- A capping operator for the Reeb-invariant cylindrical structure at the long axis. -/
theorem nonempty_framedCapping (h : longAxis.degree = 2) :
    Nonempty (FramedCapping flowStructure longAxis) := by
  have e : longAxis.degree + 2 = 4 := by omega
  refine ⟨FurtherNotions.ConormalCaps.framedCapping frame potential (fun l => form (Fin.cast e l)) ?_
    (fun s => ?_) ?_ isCylindrical_flowStructure isStatic_data
    ⟨fun j => j.elim0, fun i => form_mem _, ?_, ?_, ?_⟩⟩
  · refine contDiff_clm_apply_iff.2 fun v => contDiff_pi.2 fun i => ?_
    simp only [frame_apply]
    exact contDiff_const.mul (contDiff_const.mul (contDiff_lineDir _))
  · refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have hne : ∀ i, line i * lineDir (turn i) s ≠ 0 := fun i =>
      mul_ne_zero (line_ne_zero i) (Complex.exp_ne_zero _)
    have g0 := congrFun hg 1
    have g1 := congrFun hg 2
    have g2 := congrFun hg 0
    simp [Fin.sum_univ_three, frame_apply, index, hne] at g0 g1 g2
    intro i
    fin_cases i <;> assumption
  · refine contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun i => ?_
    exact (contDiffOn_windingPotential _).mul contDiffOn_const
  · intro u _ v _
    funext l
    show form (Fin.cast e l) (u + v) = form (Fin.cast e l) u + form (Fin.cast e l) v
    simp [form]
  · intro c u _
    funext l
    show form (Fin.cast e l) (c • u) = c • form (Fin.cast e l) u
    simp [form]
  · intro f hf y
    rw [radialVector_longAxis]
    obtain ⟨u, hu, hDu, hQu⟩ := exists_solution hf fun j => y (Fin.cast e.symm j)
    refine ⟨(u, Fin.elim0), ⟨hu, ?_⟩, ?_⟩
    · refine Prod.ext ?_ ?_
      · simpa [SingularInstanton.Border.extend, SingularInstanton.Border.ψ] using hDu
      · funext l
        have := hQu (Fin.cast e l)
        simpa [SingularInstanton.Border.extend, SingularInstanton.Border.Q,
          SingularInstanton.Border.M, Matrix.mulVec, dotProduct] using this
    · rintro ⟨u', p⟩ ⟨hu', heq⟩
      have e1 := congrArg Prod.fst heq
      have e2 := congrArg Prod.snd heq
      simp [SingularInstanton.Border.extend, SingularInstanton.Border.ψ] at e1
      refine Prod.ext (eq_of_equation hu' hu (fun z => ?_) fun j => ?_)
        (funext fun j => j.elim0)
      · rw [hDu, e1]
      · have h2 := congrFun e2 (Fin.cast e.symm j)
        simp [SingularInstanton.Border.extend, SingularInstanton.Border.Q,
          SingularInstanton.Border.M] at h2
        rw [hQu j, ← h2]

end KnotContact.LongAxisCapping

end
