/-
The Cayley map from the Siegel domain onto the ball and the projection of its boundary.
-/
import Canon.Lemmas.Knot.TransverseCLink.Coordinates
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# The Cayley map

The map `(ζ, η) ↦ (√2 i ζ / (i + η), (i - η) / (i + η))` carries the domain `Im η > |ζ|² / 2` onto
the ball of `ℂ²` and its boundary, which is `ℝ³` through `(Re ζ, Im ζ, Re η)`, onto `S³` minus
`(0, -1)`.  The hermitian product of a point and a velocity on the sphere becomes the contact form
`dz + x dy - y dx`, and, after the rotation `(a, b) ↦ (a, -i b)`, the boundary map differs from the
inverse stereographic projection by a diffeomorphism of `ℝ³` that is deformed to the identity by
`Knot.cayleyShear`.
-/

open scoped ComplexConjugate ContDiff
open Complex Knot.TransverseCLink

noncomputable section

namespace Knot

/-- The height over the boundary of the Siegel domain. -/
def halfspaceHeight (x : ℂ × ℂ) : ℝ := x.2.im - ‖x.1‖ ^ 2 / 2

/-- The point of the boundary over a point of `ℝ³`. -/
def halfspaceLift (X : EuclideanSpace ℝ (Fin 3)) : ℂ × ℂ :=
  (⟨X 0, X 1⟩, ⟨X 2, (X 0 ^ 2 + X 1 ^ 2) / 2⟩)

/-- The projection to `ℝ³`. -/
def halfspaceProj (x : ℂ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x.1.re, x.1.im, x.2.re]

/-- The Cayley map. -/
def cayley (x : ℂ × ℂ) : Fin 2 → ℂ :=
  ![(√2 : ℂ) * I * x.1 / (I + x.2), (I - x.2) / (I + x.2)]

/-- The inverse of the Cayley map. -/
def cayleyInv (q : Fin 2 → ℂ) : ℂ × ℂ :=
  ((√2 : ℂ) * q 0 / (1 + q 1), I * (1 - q 1) / (1 + q 1))

/-- The square of `√2` in `ℂ`. -/
theorem sqrt_two_sq : (√2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]

/-- The lift lies on the boundary. -/
theorem halfspaceHeight_lift (X : EuclideanSpace ℝ (Fin 3)) :
    halfspaceHeight (halfspaceLift X) = 0 := by
  rw [halfspaceHeight, halfspaceLift, Complex.sq_norm, Complex.normSq_mk]
  ring

/-- The projection undoes the lift. -/
theorem halfspaceProj_lift (X : EuclideanSpace ℝ (Fin 3)) :
    halfspaceProj (halfspaceLift X) = X := by
  ext i
  fin_cases i <;> simp [halfspaceProj, halfspaceLift]

/-- A point of the boundary is the lift of its projection. -/
theorem halfspaceLift_proj {x : ℂ × ℂ} (h : halfspaceHeight x = 0) :
    halfspaceLift (halfspaceProj x) = x := by
  rw [halfspaceHeight, sub_eq_zero, Complex.sq_norm, Complex.normSq_apply] at h
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [halfspaceProj, halfspaceLift, h, sq]

/-- The denominator of the Cayley map does not vanish on the closed domain. -/
theorem I_add_ne_zero {x : ℂ × ℂ} (h : 0 ≤ halfspaceHeight x) : I + x.2 ≠ 0 := fun h0 => by
  have h1 := congrArg Complex.im h0
  simp at h1
  have h2 : 0 ≤ ‖x.1‖ ^ 2 := sq_nonneg _
  rw [halfspaceHeight] at h
  linarith

/-- Shifting the second coordinate by `1` after the Cayley map. -/
theorem one_add_cayley_one {x : ℂ × ℂ} (hD : I + x.2 ≠ 0) :
    1 + cayley x 1 = 2 * I / (I + x.2) := by
  simp only [cayley, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

/-- The denominator of the Cayley map at a value of its inverse. -/
theorem I_add_cayleyInv {q : Fin 2 → ℂ} (hq : 1 + q 1 ≠ 0) :
    I + (cayleyInv q).2 = 2 * I / (1 + q 1) := by
  simp only [cayleyInv]
  field_simp
  ring

/-- The values of the inverse are in the domain of the Cayley map. -/
theorem I_add_cayleyInv_ne_zero {q : Fin 2 → ℂ} (hq : 1 + q 1 ≠ 0) :
    I + (cayleyInv q).2 ≠ 0 := by
  rw [I_add_cayleyInv hq]
  exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hq

/-- The inverse is a right inverse. -/
theorem cayley_cayleyInv {q : Fin 2 → ℂ} (hq : 1 + q 1 ≠ 0) : cayley (cayleyInv q) = q := by
  have h := I_add_cayleyInv hq
  funext j
  fin_cases j
  · simp only [cayley, h]
    simp only [cayleyInv, Fin.zero_eta, Matrix.cons_val_zero]
    field_simp
    linear_combination q 0 * sqrt_two_sq
  · simp only [cayley, h]
    simp only [cayleyInv, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring

/-- The inverse is a left inverse. -/
theorem cayleyInv_cayley {x : ℂ × ℂ} (hD : I + x.2 ≠ 0) : cayleyInv (cayley x) = x := by
  refine Prod.ext ?_ ?_
  · simp only [cayleyInv, one_add_cayley_one hD]
    simp only [cayley, Matrix.cons_val_zero]
    field_simp
    linear_combination x.1 * sqrt_two_sq
  · simp only [cayleyInv, one_add_cayley_one hD]
    simp only [cayley, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring

/-- The Cayley map carries the height to the distance from the sphere. -/
theorem one_sub_normSq_cayley {x : ℂ × ℂ} (hD : I + x.2 ≠ 0) :
    1 - (‖cayley x 0‖ ^ 2 + ‖cayley x 1‖ ^ 2) = 4 * halfspaceHeight x / normSq (I + x.2) := by
  have hn : normSq (I + x.2) ≠ 0 := normSq_eq_zero.not.2 hD
  simp only [halfspaceHeight, cayley, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.sq_norm, normSq_div, normSq_mul, normSq_ofReal, normSq_I,
    Real.mul_self_sqrt zero_le_two, mul_one]
  field_simp
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]
  ring

/-- A lift goes to the sphere. -/
theorem norm_cayley_lift (X : EuclideanSpace ℝ (Fin 3)) :
    ‖cayley (halfspaceLift X) 0‖ ^ 2 + ‖cayley (halfspaceLift X) 1‖ ^ 2 = 1 := by
  have h := one_sub_normSq_cayley (I_add_ne_zero (halfspaceHeight_lift X).ge)
  rw [halfspaceHeight_lift, mul_zero, zero_div] at h
  linarith

/-- The point of the boundary over a point of the sphere. -/
theorem halfspaceLift_cayleyInv {q : Fin 2 → ℂ} (hq : 1 + q 1 ≠ 0)
    (hs : ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 = 1) :
    halfspaceLift (halfspaceProj (cayleyInv q)) = cayleyInv q := by
  refine halfspaceLift_proj ?_
  have h := one_sub_normSq_cayley (I_add_cayleyInv_ne_zero hq)
  rw [cayley_cayleyInv hq, hs, sub_self, eq_comm, div_eq_zero_iff] at h
  have hn : normSq (I + (cayleyInv q).2) ≠ 0 := normSq_eq_zero.not.2 (I_add_cayleyInv_ne_zero hq)
  linarith [h.resolve_right hn]

/-- **The hermitian product along the boundary.** -/
theorem hermitian_cayley {ζ η ζ' η' : ℂ} (hD : I + η ≠ 0) (hh : η.im = normSq ζ / 2) :
    hermitian (cayley (ζ, η))
        ![((√2 : ℂ) * I * ζ' * (I + η) - (√2 : ℂ) * I * ζ * η') / (I + η) ^ 2,
          (-η' * (I + η) - (I - η) * η') / (I + η) ^ 2] =
      2 * (conj ζ * ζ' + I * η') / ((normSq (I + η) : ℝ) : ℂ) := by
  have hD' : conj (I + η) ≠ 0 := (map_ne_zero _).2 hD
  have hh' : conj ζ * ζ = -I * (η - conj η) := by
    rw [Complex.sub_conj, ← Complex.normSq_eq_conj_mul_self, hh]
    push_cast
    linear_combination ((normSq ζ : ℝ) : ℂ) * I_sq
  simp only [hermitian, cayley, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_div₀, map_mul, map_add, map_sub, conj_I, conj_ofReal,
    Complex.normSq_eq_conj_mul_self]
  rw [map_add, conj_I] at hD'
  field_simp
  linear_combination (2 * I ^ 2 * η') * hh' - I ^ 2 * (conj ζ * ζ' * (I + η)
    - conj ζ * ζ * η') * sqrt_two_sq
    + (-2 * conj ζ * ζ' * (I + η) - 2 * I * η' * (η - conj η)) * I_sq

/-- The shear that deforms the identity of `ℝ³` to the comparison with the stereographic
projection. -/
def cayleyShear (s : ℝ) (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[((1 - s) + s * (√2)⁻¹) * (X 0 - s * (X 2 / (1 + s * (X 0 ^ 2 + X 1 ^ 2) / 2)) * X 1),
    ((1 - s) + s * (√2)⁻¹) * (X 1 + s * (X 2 / (1 + s * (X 0 ^ 2 + X 1 ^ 2) / 2)) * X 0),
    X 2 / (1 + s * (X 0 ^ 2 + X 1 ^ 2) / 2)]

/-- The inverse of the shear. -/
def cayleyShearInv (s : ℝ) (W : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(W 0 + s * W 2 * W 1) / (((1 - s) + s * (√2)⁻¹) * (1 + s ^ 2 * W 2 ^ 2)),
    (W 1 - s * W 2 * W 0) / (((1 - s) + s * (√2)⁻¹) * (1 + s ^ 2 * W 2 ^ 2)),
    W 2 * (1 + s * (((W 0 + s * W 2 * W 1) /
        (((1 - s) + s * (√2)⁻¹) * (1 + s ^ 2 * W 2 ^ 2))) ^ 2 +
      ((W 1 - s * W 2 * W 0) /
        (((1 - s) + s * (√2)⁻¹) * (1 + s ^ 2 * W 2 ^ 2))) ^ 2) / 2)]

/-- The scale of the shear is positive. -/
theorem shearScale_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < (1 - s) + s * (√2)⁻¹ := by
  rcases hs.1.eq_or_lt with h | h
  · subst h; norm_num
  · have : 0 < s * (√2)⁻¹ := mul_pos h (by positivity)
    linarith [hs.2]

/-- The denominator of the shear is positive. -/
theorem shearDenom_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (X : EuclideanSpace ℝ (Fin 3)) :
    0 < 1 + s * (X 0 ^ 2 + X 1 ^ 2) / 2 := by
  have : 0 ≤ s * (X 0 ^ 2 + X 1 ^ 2) := mul_nonneg hs.1 (by positivity)
  linarith

/-- The inverse shear undoes the shear. -/
theorem cayleyShearInv_shear {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (X : EuclideanSpace ℝ (Fin 3)) : cayleyShearInv s (cayleyShear s X) = X := by
  have hc := (shearScale_pos hs).ne'
  have hd := (shearDenom_pos hs X).ne'
  set c := (1 - s) + s * (√2)⁻¹ with hcdef
  set v := X 2 / (1 + s * (X 0 ^ 2 + X 1 ^ 2) / 2) with hv
  have hq : 1 + s ^ 2 * v ^ 2 ≠ 0 := by positivity
  have h0 : (c * (X 0 - s * v * X 1) + s * v * (c * (X 1 + s * v * X 0))) /
      (c * (1 + s ^ 2 * v ^ 2)) = X 0 := by
    field_simp
    ring
  have h1 : (c * (X 1 + s * v * X 0) - s * v * (c * (X 0 - s * v * X 1))) /
      (c * (1 + s ^ 2 * v ^ 2)) = X 1 := by
    field_simp
    ring
  ext i
  fin_cases i
  · simpa [cayleyShearInv, cayleyShear, ← hcdef, ← hv] using h0
  · simpa [cayleyShearInv, cayleyShear, ← hcdef, ← hv] using h1
  · simp only [cayleyShearInv, cayleyShear, ← hcdef, ← hv, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [h0, h1, hv]
    exact div_mul_cancel₀ _ hd

/-- The shear at time zero is the identity. -/
theorem cayleyShear_zero (X : EuclideanSpace ℝ (Fin 3)) : cayleyShear 0 X = X := by
  ext i
  fin_cases i <;> simp [cayleyShear]

/-- The shear is smooth where its denominator does not vanish. -/
theorem contDiffAt_cayleyShear {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (X : EuclideanSpace ℝ (Fin 3)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => cayleyShear p.1 p.2) (s, X) := by
  have hp : ∀ k : Fin 3, ContDiffAt ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 k) (s, X) := fun k =>
    (contDiffAt_euclidean.1 contDiffAt_snd) k
  have hd : (1 : ℝ) + s * (X 0 ^ 2 + X 1 ^ 2) / 2 ≠ 0 := (shearDenom_pos hs X).ne'
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i <;> simp [cayleyShear] <;> fun_prop (disch := exact hd)

/-- The inverse shear is differentiable. -/
theorem differentiable_cayleyShearInv {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Differentiable ℝ (cayleyShearInv s) := by
  intro W
  have hd : ((1 - s) + s * (√2)⁻¹) * (1 + s ^ 2 * W 2 ^ 2) ≠ 0 :=
    mul_ne_zero (shearScale_pos hs).ne' (by positivity)
  refine differentiableAt_euclidean.2 fun i => ?_
  fin_cases i <;> simp [cayleyShearInv] <;> fun_prop (disch := exact hd)

/-- **The boundary map and the stereographic projection.** -/
theorem stereoInv_cayleyShear_one (X : EuclideanSpace ℝ (Fin 3)) :
    toC2 (stereoInv (cayleyShear 1 X) : EuclideanSpace ℝ (Fin 4)) =
      ![cayley (halfspaceLift X) 0, -I * cayley (halfspaceLift X) 1] := by
  set w : Fin 2 → ℂ := ![cayley (halfspaceLift X) 0, -I * cayley (halfspaceLift X) 1] with hw
  set y := coordsEquiv.symm w with hy
  have hnorm : ‖y‖ = 1 := by
    have h1 : ‖y‖ ^ 2 = 1 := by
      rw [norm_sq_eq_toC2, toC2_coordsEquiv_symm, hw]
      simpa using norm_cayley_lift X
    exact (sq_eq_one_iff.1 h1).resolve_right fun h => by linarith [norm_nonneg y]
  have hy0 : toC2 y = w := toC2_coordsEquiv_symm w
  have e0 := congrFun hy0 0
  have e1 := congrFun hy0 1
  simp only [toC2, hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.ext_iff] at e0 e1
  set r := X 0 ^ 2 + X 1 ^ 2 with hr
  have hq : 0 < 1 + r / 2 := by positivity
  have hn : X 2 ^ 2 + (1 + r / 2) ^ 2 ≠ 0 := by positivity
  have hI : I + (halfspaceLift X).2 = ⟨X 2, 1 + r / 2⟩ := by
    apply Complex.ext <;> simp [halfspaceLift, hr]
  have hv0 : y 0 = √2 * ((1 + r / 2) * X 0 - X 2 * X 1) / (X 2 ^ 2 + (1 + r / 2) ^ 2) := by
    rw [e0.1]
    simp only [cayley, Matrix.cons_val_zero, hI, Complex.div_re, Complex.normSq_mk]
    simp [halfspaceLift]
    ring
  have hv1 : y 1 = √2 * ((1 + r / 2) * X 1 + X 2 * X 0) / (X 2 ^ 2 + (1 + r / 2) ^ 2) := by
    rw [e0.2]
    simp only [cayley, Matrix.cons_val_zero, hI, Complex.div_im, Complex.normSq_mk]
    simp [halfspaceLift]
    ring
  have hv2 : y 2 = 2 * X 2 / (X 2 ^ 2 + (1 + r / 2) ^ 2) := by
    rw [e1.1]
    simp only [cayley, Matrix.cons_val_one, Matrix.cons_val_fin_one, hI, Complex.mul_re,
      Complex.div_im, Complex.div_re, Complex.normSq_mk]
    simp [halfspaceLift, hr]
    ring
  have hv3 : y 3 = 1 - 2 * (1 + r / 2) / (X 2 ^ 2 + (1 + r / 2) ^ 2) := by
    rw [e1.2]
    simp only [cayley, Matrix.cons_val_one, Matrix.cons_val_fin_one, hI, Complex.mul_im,
      Complex.div_im, Complex.div_re, Complex.normSq_mk]
    simp [halfspaceLift, hr]
    field_simp
    ring
  have h3 : y 3 ≠ 1 := by
    rw [hv3, ne_eq, sub_eq_self]
    exact div_ne_zero (by positivity) hn
  have hproj : stereoProj y = cayleyShear 1 X := by
    have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hs : (√2 : ℝ) ≠ 0 := by positivity
    set q := 1 + r / 2 with hqdef
    have h13 : (1 - y 3)⁻¹ = (X 2 ^ 2 + q ^ 2) / (2 * q) := by
      rw [hv3, sub_sub_cancel, inv_div]
    have a0 : (1 - y 3)⁻¹ * y 0 = (√2)⁻¹ * (X 0 - X 2 / q * X 1) := by
      rw [h13, hv0]
      field_simp
      linear_combination (q * X 0 - X 2 * X 1) * h2
    have a1 : (1 - y 3)⁻¹ * y 1 = (√2)⁻¹ * (X 1 + X 2 / q * X 0) := by
      rw [h13, hv1]
      field_simp
      linear_combination (q * X 1 + X 2 * X 0) * h2
    have a2 : (1 - y 3)⁻¹ * y 2 = X 2 / q := by
      rw [h13, hv2]
      field_simp
    have hshear : cayleyShear 1 X =
        !₂[(√2)⁻¹ * (X 0 - X 2 / q * X 1), (√2)⁻¹ * (X 1 + X 2 / q * X 0), X 2 / q] := by
      rw [cayleyShear, ← hr]
      simp only [sub_self, zero_add, one_mul, hqdef]
    rw [hshear]
    ext i
    fin_cases i
    exacts [a0, a1, a2]
  rw [← hproj, stereoInv_stereoProj hnorm h3, hy0]

end Knot

end
