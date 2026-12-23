import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.NumberTheory.ModularForms.SlashActions

/-!
# Potentials of quadratic differentials

A holomorphic quadratic differential `φ(z) dz²` on the upper half-plane has a potential: a function
`P` whose values are quadratic polynomials, such that the derivative of `z ↦ P z w` is
`φ z * (w - z) ^ 2`.  For an automorphic form of weight four this is the Eichler integral.

## Main results

* `FurtherNotions.WeilPetersson.exists_isPotential`: potentials exist.
* `FurtherNotions.WeilPetersson.IsPotential.slash`: they are transported by matrices.
* `FurtherNotions.WeilPetersson.IsPotential.exists_norm_quadraticAt_le`: their growth, when `φ` is
  bounded for the hyperbolic metric.
-/

open Complex UpperHalfPlane
open scoped MatrixGroups ModularForm ComplexConjugate

namespace FurtherNotions.WeilPetersson

/-- The value at `w` of the quadratic polynomial with the coefficients `c`. -/
def quadraticAt (c : Fin 3 → ℂ) (w : ℂ) : ℂ := c 0 * w ^ 2 + c 1 * w + c 2

/-- The coefficients of the quadratic polynomial `c` in the coordinate of `g`. -/
def inCoordinate (g : SL(2, ℝ)) (c : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![c 0 * g 0 0 ^ 2 + c 1 * (g 0 0 * g 1 0) + c 2 * g 1 0 ^ 2,
    2 * c 0 * (g 0 0 * g 0 1) + c 1 * (g 0 0 * g 1 1 + g 0 1 * g 1 0) + 2 * c 2 * (g 1 0 * g 1 1),
    c 0 * g 0 1 ^ 2 + c 1 * (g 0 1 * g 1 1) + c 2 * g 1 1 ^ 2]

/-- The function `P` on `ℍ`, whose values are quadratic polynomials, is a potential of the quadratic
differential `φ`: the derivative of `z ↦ P z w` is `φ z * (w - z) ^ 2`. -/
def IsPotential (φ : ℍ → ℂ) (P : ℍ → Fin 3 → ℂ) : Prop :=
  ∀ z : ℍ, HasDerivAt (P ∘ ofComplex) (φ z • ![1, -2 * (z : ℂ), (z : ℂ) ^ 2]) z

variable {φ : ℍ → ℂ} {P : ℍ → Fin 3 → ℂ} (g : SL(2, ℝ))

/-! ### Coordinates -/

/-- The determinant of `g`, as a complex number. -/
theorem complex_det_eq_one : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

/-- The value of a form of weight `k` in the coordinate of `g`. -/
theorem slash_coe_apply (f : ℍ → ℂ) (k : ℤ) (z : ℍ) :
    (f ∣[k] (g : GL (Fin 2) ℝ)) z = f (g • z) * denom g z ^ (-k) := by
  have h : ((g : GL (Fin 2) ℝ).det : ℝ) = 1 := by simp
  rw [ModularForm.slash_apply, σ, if_pos (by rw [h]; exact one_pos), h, abs_one, ofReal_one,
    one_zpow, mul_one]
  rfl

/-- The image of a point as a fraction. -/
theorem coe_smul_mul_denom (z : ℍ) :
    ((g • z : ℍ) : ℂ) * denom g z = g 0 0 * z + g 0 1 := by
  have h : ((g • z : ℍ) : ℂ) = num g z / denom g z :=
    coe_smul_of_det_pos (g := (g : GL (Fin 2) ℝ)) (by simp) z
  rw [h, div_mul_cancel₀ _ (denom_ne_zero _ z)]
  rfl

/-- The value of a quadratic polynomial in the coordinate of `g`. -/
theorem quadraticAt_inCoordinate (c : Fin 3 → ℂ) (z : ℍ) :
    quadraticAt (inCoordinate g c) z = denom g z ^ 2 * quadraticAt c (g • z : ℍ) := by
  have hs := coe_smul_mul_denom g z
  have hd : denom (g : GL (Fin 2) ℝ) z = g 1 0 * z + g 1 1 := rfl
  have h : denom g z ^ 2 * quadraticAt c (g • z : ℍ) = c 0 * ((g • z : ℍ) * denom g z) ^ 2 +
      c 1 * (((g • z : ℍ) * denom g z) * denom g z) + c 2 * denom g z ^ 2 := by
    rw [quadraticAt]
    ring
  rw [h, hs, hd]
  simp only [quadraticAt, inCoordinate, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ### Potentials -/

/-- A holomorphic function has a potential. -/
theorem exists_isPotential (hφ : DifferentiableOn ℂ (φ ∘ ofComplex) {z | 0 < z.im}) :
    ∃ P, IsPotential φ P := by
  have h : DifferentiableOn ℂ (fun z : ℂ => (φ ∘ ofComplex) z • ![1, -2 * z, z ^ 2])
      {z | 0 < z.im} := by
    refine hφ.smul (differentiableOn_pi.2 fun k => ?_)
    fin_cases k
    · exact differentiableOn_const 1
    · exact differentiableOn_id.const_mul (-2 : ℂ)
    · exact differentiableOn_id.pow 2
  obtain ⟨F, hF⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt h
  refine ⟨fun z => F z, fun z => ?_⟩
  have h1 := (hF z z.im_pos).hasDerivAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  rw [Function.comp_apply, ofComplex_apply] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]

/-- Two potentials differ by a constant. -/
theorem IsPotential.exists_eq_add {P' : ℍ → Fin 3 → ℂ} (hP : IsPotential φ P)
    (hP' : IsPotential φ P') : ∃ c, ∀ z, P' z = P z + c := by
  refine ⟨P' UpperHalfPlane.I - P UpperHalfPlane.I, fun z => ?_⟩
  have h := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected (f := P' ∘ ofComplex - P ∘ ofComplex)
    (fun w hw => ((hP' ⟨w, hw⟩).sub (hP ⟨w, hw⟩)).differentiableAt.differentiableWithinAt)
    (fun w hw => ((hP' ⟨w, hw⟩).sub (hP ⟨w, hw⟩)).deriv.trans (sub_self _)) z.im_pos
    UpperHalfPlane.I.im_pos
  simp only [Pi.sub_apply, Function.comp_apply, ofComplex_apply] at h
  rw [← h]
  abel

/-- The derivatives of the coefficients of a potential. -/
theorem IsPotential.hasDerivAt (hP : IsPotential φ P) (z : ℍ) :
    HasDerivAt (fun w => P (ofComplex w) 0) (φ z) z ∧
      HasDerivAt (fun w => P (ofComplex w) 1) (-2 * z * φ z) z ∧
      HasDerivAt (fun w => P (ofComplex w) 2) (z ^ 2 * φ z) z := by
  have h := hasDerivAt_pi.1 (hP z)
  exact ⟨(h 0).congr_deriv (mul_one _), (h 1).congr_deriv (mul_comm _ _),
    (h 2).congr_deriv (mul_comm _ _)⟩

/-- The value at `w` of a potential has the derivative `φ z * (w - z) ^ 2`. -/
theorem IsPotential.hasDerivAt_quadraticAt (hP : IsPotential φ P) (w : ℂ) (z : ℍ) :
    HasDerivAt (fun ζ => quadraticAt (P (ofComplex ζ)) w) (φ z * (w - z) ^ 2) z := by
  obtain ⟨h0, h1, h2⟩ := hP.hasDerivAt z
  refine (((h0.mul_const (w ^ 2)).add (h1.mul_const w)).add h2).congr_deriv ?_
  ring

/-- A function with a potential is continuous. -/
theorem IsPotential.continuous (hP : IsPotential φ P) : Continuous φ := by
  have h : DifferentiableOn ℂ (fun w => P (ofComplex w) 0) {z | 0 < z.im} := fun z hz =>
    (hP.hasDerivAt ⟨z, hz⟩).1.differentiableAt.differentiableWithinAt
  have h1 := (h.deriv isOpen_upperHalfPlaneSet).continuousOn.comp_continuous
    UpperHalfPlane.continuous_coe fun z => z.im_pos
  exact h1.congr fun z => (hP.hasDerivAt z).1.deriv

/-- The potential in the coordinate of `g`. -/
theorem IsPotential.slash (hP : IsPotential φ P) :
    IsPotential (φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) fun z => inCoordinate g (P (g • z)) := by
  intro z
  have h0 := denom_ne_zero (g : GL (Fin 2) ℝ) z
  have hg : HasDerivAt (fun w => ((g • ofComplex w : ℍ) : ℂ)) (1 / denom g z ^ 2) z := by
    have h := (hasStrictDerivAt_smul (g := (g : GL (Fin 2) ℝ)) (by simp) z).hasDerivAt
    have h1 : (g : GL (Fin 2) ℝ).val.det = 1 := g.det_coe
    rwa [h1, ofReal_one] at h
  have hz : ((g • z : ℍ) : ℂ) = (g • ofComplex (z : ℂ) : ℍ) := by rw [ofComplex_apply]
  obtain ⟨h1, h2, h3⟩ := hP.hasDerivAt (g • z)
  have h1 := h1.comp_of_eq (z : ℂ) hg hz
  have h2 := h2.comp_of_eq (z : ℂ) hg hz
  have h3 := h3.comp_of_eq (z : ℂ) hg hz
  simp only [Function.comp_def, ofComplex_apply] at h1 h2 h3
  have hdet := complex_det_eq_one g
  have hs := coe_smul_mul_denom g z
  set d := denom (g : GL (Fin 2) ℝ) z with hd
  have hd' : d = g 1 0 * z + g 1 1 := rfl
  have e1 : (g 0 0 : ℂ) - (g • z : ℍ) * g 1 0 = 1 / d := by
    rw [eq_div_iff h0]
    linear_combination (-(g 1 0 : ℂ)) * hs + hdet + (g 0 0 : ℂ) * hd'
  have e2 : (g 0 1 : ℂ) - (g • z : ℍ) * g 1 1 = -z / d := by
    rw [eq_div_iff h0]
    linear_combination (-(g 1 1 : ℂ)) * hs - z * hdet + (g 0 1 : ℂ) * hd'
  have e3 : (φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) z = φ (g • z) * (1 / d ^ 2) * (1 / d) ^ 2 := by
    rw [slash_coe_apply, ← hd]
    field_simp
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · refine (((h1.mul_const ((g 0 0 : ℂ) ^ 2)).add (h2.mul_const ((g 0 0 : ℂ) * g 1 0))).add
      (h3.mul_const ((g 1 0 : ℂ) ^ 2))).congr_deriv ?_
    refine Eq.trans ?_ (mul_one _).symm
    rw [e3, ← e1]
    ring
  · refine ((((h1.const_mul 2).mul_const ((g 0 0 : ℂ) * g 0 1)).add
      (h2.mul_const ((g 0 0 : ℂ) * g 1 1 + g 0 1 * g 1 0))).add
      ((h3.const_mul 2).mul_const ((g 1 0 : ℂ) * g 1 1))).congr_deriv ?_
    have e4 : (φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) z * (-2 * (z : ℂ)) =
        2 * (φ (g • z) * (1 / d ^ 2)) * ((1 / d) * (-z / d)) := by
      rw [e3]
      ring
    refine Eq.trans ?_ e4.symm
    rw [← e1, ← e2]
    ring
  · refine (((h1.mul_const ((g 0 1 : ℂ) ^ 2)).add (h2.mul_const ((g 0 1 : ℂ) * g 1 1))).add
      (h3.mul_const ((g 1 1 : ℂ) ^ 2))).congr_deriv ?_
    have e4 : (φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)) z * (z : ℂ) ^ 2 =
        φ (g • z) * (1 / d ^ 2) * (-z / d) ^ 2 := by
      rw [e3]
      ring
    refine Eq.trans ?_ e4.symm
    rw [← e2]
    ring

/-! ### Growth -/

/-- The growth of a potential along the imaginary axis. -/
theorem IsPotential.norm_quadraticAt_vertical (hP : IsPotential φ P) {C : ℝ}
    (hC : ∀ z : ℍ, ‖φ z‖ * z.im ^ 2 ≤ C) (w : ℂ) {T : ℝ} (hT : 1 ≤ T) :
    ‖quadraticAt (P (ofComplex (T * Complex.I))) w - quadraticAt (P (ofComplex Complex.I)) w‖ ≤
      2 * C * (‖w‖ ^ 2 + T) := by
  have him : ∀ s : ℝ, 1 ≤ s → 0 < ((s : ℂ) * Complex.I).im := fun s hs => by
    simpa using one_pos.trans_le hs
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (sq_nonneg _)).trans (hC UpperHalfPlane.I)
  have hd : ∀ s : ℝ, 1 ≤ s → HasDerivAt
      (fun s : ℝ => quadraticAt (P (ofComplex (s * Complex.I))) w -
        quadraticAt (P (ofComplex Complex.I)) w)
      (φ (ofComplex (s * Complex.I)) * (w - s * Complex.I) ^ 2 * Complex.I) s := fun s hs => by
    have h1 := hP.hasDerivAt_quadraticAt w ⟨s * Complex.I, him s hs⟩
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I s := by
      simpa using (ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
    have h3 := (h1.comp_of_eq s h2 rfl).sub_const (quadraticAt (P (ofComplex Complex.I)) w)
    rw [ofComplex_apply_of_im_pos (him s hs)]
    exact h3
  have hB : ∀ s : ℝ, 1 ≤ s → HasDerivAt
      (fun s : ℝ => 2 * C * (‖w‖ ^ 2 * (1 - s⁻¹) + (s - 1))) (2 * C * (‖w‖ ^ 2 / s ^ 2 + 1)) s :=
    fun s hs => by
    have h1 := (((hasDerivAt_inv (one_pos.trans_le hs).ne').const_sub 1).const_mul
      (‖w‖ ^ 2)).add ((hasDerivAt_id s).sub_const 1)
    refine (h1.const_mul (2 * C)).congr_deriv ?_
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) (by simp)
    (fun s hs => (hB s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hB s hs.1).hasDerivWithinAt) (fun s hs => ?_) (Set.right_mem_Icc.2 hT)
  · refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : ‖w‖ ^ 2 * (1 - T⁻¹) ≤ ‖w‖ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (by simpa using (one_pos.trans_le hT).le) (sq_nonneg _)
    linarith
  · have hs0 := one_pos.trans_le hs.1
    have h1 := hC (ofComplex (s * Complex.I))
    rw [ofComplex_apply_of_im_pos (him s hs.1)] at h1 ⊢
    have h2 : ‖w - s * Complex.I‖ ≤ ‖w‖ + s := (norm_sub_le _ _).trans_eq (by simp [hs0.le])
    have h3 : UpperHalfPlane.im ⟨s * Complex.I, him s hs.1⟩ = s := by simp [UpperHalfPlane.im]
    rw [h3] at h1
    set a := ‖φ ⟨s * Complex.I, him s hs.1⟩‖
    have h4 : ‖w - s * Complex.I‖ ^ 2 ≤ 2 * (‖w‖ ^ 2 + s ^ 2) := by
      nlinarith [norm_nonneg (w - s * Complex.I), sq_nonneg (‖w‖ - s), norm_nonneg w]
    rw [norm_mul, norm_mul, norm_pow, norm_I, mul_one]
    calc a * ‖w - s * Complex.I‖ ^ 2 ≤ a * (2 * (‖w‖ ^ 2 + s ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      _ = 2 * (a * s ^ 2) * (‖w‖ ^ 2 / s ^ 2 + 1) := by
          field_simp
      _ ≤ 2 * C * (‖w‖ ^ 2 / s ^ 2 + 1) := by
          gcongr

/-- The growth of a potential along a segment. -/
theorem IsPotential.norm_quadraticAt_sub_le (hP : IsPotential φ P) {C : ℝ} (w : ℂ) {a b : ℍ}
    (hC : ∀ z : ℍ, (z : ℂ) ∈ segment ℝ (a : ℂ) b → ‖φ z * (w - z) ^ 2‖ ≤ C) :
    ‖quadraticAt (P b) w - quadraticAt (P a) w‖ ≤ C * ‖(b : ℂ) - a‖ := by
  have hs : ∀ z ∈ segment ℝ (a : ℂ) b, 0 < z.im := fun z hz =>
    (convex_halfSpace_im_gt 0).segment_subset a.im_pos b.im_pos hz
  have h := (convex_segment (a : ℂ) (b : ℂ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun ζ => quadraticAt (P (ofComplex ζ)) w)
    (f' := fun ζ => φ (ofComplex ζ) * (w - ζ) ^ 2) (C := C) (fun z hz => ?_) (fun z hz => ?_)
    (left_mem_segment ℝ (a : ℂ) b) (right_mem_segment ℝ (a : ℂ) b)
  · simpa only [ofComplex_apply] using h
  · rw [ofComplex_apply_of_im_pos (hs z hz)]
    exact (hP.hasDerivAt_quadraticAt w ⟨z, hs z hz⟩).hasDerivWithinAt
  · rw [ofComplex_apply_of_im_pos (hs z hz)]
    exact hC ⟨z, hs z hz⟩ hz

/-- The growth of a potential at the points `z` and `conj z`: the point `z` is reached from `i`
along the imaginary axis, a horizontal segment and a vertical one. -/
theorem IsPotential.exists_norm_quadraticAt_le (hP : IsPotential φ P) {C : ℝ}
    (hC : ∀ z : ℍ, ‖φ z‖ * z.im ^ 2 ≤ C) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : ℍ) (w : ℂ), w.re = z.re →
      |w.im| = z.im → ‖quadraticAt (P z) w‖ ≤ K * (1 + ‖(z : ℂ)‖ ^ 2) := by
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (sq_nonneg _)).trans (hC UpperHalfPlane.I)
  set c := P (ofComplex Complex.I)
  refine ⟨2 * (‖c 0‖ + ‖c 1‖ + ‖c 2‖) + 40 * C, by positivity, fun z w hre him => ?_⟩
  have hw : ‖w‖ = ‖(z : ℂ)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply, hre, ← sq, ← sq, ← sq_abs w.im, him]
    simp [sq]
  set r := ‖(z : ℂ)‖
  have hr : 0 ≤ r := norm_nonneg _
  have hT : 0 < 1 + r := by positivity
  have hx : |z.re| ≤ r := abs_re_le_norm (z : ℂ)
  have hy : z.im ≤ r := (le_abs_self _).trans (abs_im_le_norm (z : ℂ))
  let a : ℍ := ⟨(1 + r : ℝ) * Complex.I, by simpa using hT⟩
  let b : ℍ := ⟨z.re + (1 + r : ℝ) * Complex.I, by simpa using hT⟩
  have h1 := hP.norm_quadraticAt_vertical hC w (T := 1 + r) (by linarith)
  have hmul : ∀ (ζ : ℍ) (k : ℝ), ‖w - ζ‖ ≤ k * ζ.im → ‖φ ζ * (w - ζ) ^ 2‖ ≤ k ^ 2 * C :=
    fun ζ k hk => by
    rw [norm_mul, norm_pow]
    calc ‖φ ζ‖ * ‖w - ζ‖ ^ 2 ≤ ‖φ ζ‖ * (k * ζ.im) ^ 2 := by gcongr
      _ = k ^ 2 * (‖φ ζ‖ * ζ.im ^ 2) := by ring
      _ ≤ k ^ 2 * C := by gcongr; exact hC ζ
  have h2 := hP.norm_quadraticAt_sub_le w (a := a) (b := b) (C := 3 ^ 2 * C) fun ζ hζ => by
    obtain ⟨s, t, hs, ht, hst, h⟩ := hζ
    have hζre : ζ.re = t * z.re := by
      simpa [a, b] using (congrArg Complex.re h).symm
    have hζim : ζ.im = s * (1 + r) + t * (1 + r) := by
      simpa [a, b] using (congrArg Complex.im h).symm
    rw [← add_mul, hst, one_mul] at hζim
    refine hmul ζ 3 ((norm_sub_le _ _).trans ?_)
    have h4 := norm_le_abs_re_add_abs_im (ζ : ℂ)
    have h5 : |(ζ : ℂ).re| ≤ r := by
      rw [coe_re, hζre, abs_mul, abs_of_nonneg ht]
      nlinarith [abs_nonneg z.re]
    rw [coe_im, hζim, abs_of_pos hT] at h4
    rw [hζim, hw]
    linarith
  have h3 := hP.norm_quadraticAt_sub_le w (a := b) (b := z) (C := 2 ^ 2 * C) fun ζ hζ => by
    obtain ⟨s, t, hs, ht, hst, h⟩ := hζ
    have hζre : ζ.re = s * z.re + t * z.re := by
      simpa [b] using (congrArg Complex.re h).symm
    rw [← add_mul, hst, one_mul] at hζre
    have hζim : ζ.im = s * (1 + r) + t * z.im := by
      simpa [b] using (congrArg Complex.im h).symm
    refine hmul ζ 2 ((norm_le_abs_re_add_abs_im _).trans ?_)
    rw [sub_re, sub_im, coe_re, coe_im, hre, hζre, sub_self, abs_zero, zero_add]
    refine (abs_sub _ _).trans ?_
    rw [him, abs_of_pos ζ.im_pos, hζim]
    nlinarith
  have h4 : ‖(b : ℂ) - a‖ ≤ r := by
    simpa [a, b] using hx
  have h5 : ‖(z : ℂ) - b‖ ≤ 1 + r := by
    have h6 : (z : ℂ) - b = (z.im - (1 + r) : ℝ) * Complex.I := by
      refine Complex.ext ?_ ?_ <;> simp [b]
    rw [h6, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [z.im_pos], by linarith⟩
  have h6 : ‖quadraticAt c w‖ ≤ ‖c 0‖ * r ^ 2 + ‖c 1‖ * r + ‖c 2‖ := by
    refine norm_add₃_le.trans_eq ?_
    rw [norm_mul, norm_mul, norm_pow, hw]
  have h7 : P a = P (ofComplex ((1 + r : ℝ) * Complex.I)) := by
    rw [ofComplex_apply_of_im_pos (by simpa using hT)]
  rw [← h7, hw] at h1
  have h8 : ‖quadraticAt (P z) w‖ ≤ ‖quadraticAt (P z) w - quadraticAt (P b) w‖ +
      ‖quadraticAt (P b) w - quadraticAt (P a) w‖ +
      ‖quadraticAt (P a) w - quadraticAt c w‖ + ‖quadraticAt c w‖ := by
    refine le_trans (le_of_eq ?_) norm_add₄_le
    congr 1
    ring
  have h9 := h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have h10 := h3.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  have h11 : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  have e0 : 0 ≤ ‖c 0‖ * (2 + r ^ 2) := by positivity
  have e1 := mul_le_mul_of_nonneg_left h11 (norm_nonneg (c 1))
  have e2 : 0 ≤ ‖c 1‖ * (1 + r ^ 2) := by positivity
  have e3 : 0 ≤ ‖c 2‖ * (1 + 2 * r ^ 2) := by positivity
  have e4 := mul_le_mul_of_nonneg_left h11 hC0
  have e5 : 0 ≤ C * (1 + r ^ 2) := by positivity
  have e6 : 0 ≤ C * r ^ 2 := by positivity
  linarith

end FurtherNotions.WeilPetersson
