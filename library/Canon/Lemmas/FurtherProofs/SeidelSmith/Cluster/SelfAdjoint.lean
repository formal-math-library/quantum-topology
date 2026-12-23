import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order

/-!
# Self-adjoint matrices are exact

A Hermitian metric `h` on `ℂ²` gives a potential on `2 × 2` matrices, the square of the norm.  The
metric may vary.  Where a matrix is a multiple of its adjoint, the one-form of the potential
vanishes in the directions that keep it so.

## Main results

* `SeidelSmith.neg_fderiv_matrixPotential`
* `SeidelSmith.matrixPotential_pos`
-/

open Function Set Matrix EmbeddedKahler
open scoped ContDiff ComplexConjugate ComplexOrder

noncomputable section

namespace SeidelSmith

section Norm

open scoped MatrixOrder

/-- The square of the norm of a matrix for a Hermitian metric. -/
theorem trace_mul_adjoint_pos {h m : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.PosDef) (hm : m ≠ 0) :
    0 < (m * (h⁻¹ * mᴴ * h)).trace.re := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hh.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hS
  have h1 : IsUnit S.det := by
    have h1 := (Matrix.isUnit_iff_isUnit_det _).1 hh.isUnit
    rw [hS, Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  have h2 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ h1
  have h3 : (m * (h⁻¹ * mᴴ * h)).trace = ((S * m * S⁻¹) * (S * m * S⁻¹)ᴴ).trace := by
    rw [hS, Matrix.mul_inv_rev, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_nonsing_inv]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc]
  have h4 : S * m * S⁻¹ ≠ 0 := fun h5 => hm (by
    have h6 : S⁻¹ * (S * m * S⁻¹) * S = m := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h2,
        Matrix.mul_one]
    rw [← h6, h5, Matrix.mul_zero, Matrix.zero_mul])
  have h5 := (Matrix.posSemidef_self_mul_conjTranspose (S * m * S⁻¹)).trace_nonneg
  rw [h3]
  exact (Complex.pos_iff.1 (h5.lt_of_ne' fun h6 =>
    h4 (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 h6))).1

end Norm

open scoped Matrix.Norms.Frobenius

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The flat potential plus the square of the norm of a matrix for the Hermitian metric `h`. -/
def matrixPotential (h : V × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (z : V × Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖z.1‖ ^ 2 / 4 + (z.2 * ((h z)⁻¹ * z.2ᴴ * h z)).trace.re

/-- The derivative of the inverse along a curve of matrices. -/
theorem hasDerivAt_inv {H : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {D : Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ}
    (h : HasDerivAt H D s) (hs : IsUnit (H s)) :
    HasDerivAt (fun s => (H s)⁻¹) (-((H s)⁻¹ * D * (H s)⁻¹)) s := by
  obtain ⟨u, hu⟩ := hs
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h1
  have h2 := h1.comp_hasDerivAt s h
  have h3 : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = (H s)⁻¹ := by
    rw [← hu, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
  have h4 : Ring.inverse ∘ H = fun s => (H s)⁻¹ := funext fun s =>
    (Matrix.nonsing_inv_eq_ringInverse (H s)).symm
  rw [h4, h3, _root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply] at h2
  exact h2

/-- The derivative of the square of the norm, when the metric and the matrix move. -/
theorem hasDerivAt_trace_mul_adjoint {H m : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {D m' : Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ} (hH : HasDerivAt H D s) (hs : (H s).PosDef)
    (hm : HasDerivAt m m' s) :
    HasDerivAt (fun s => (m s * ((H s)⁻¹ * (m s)ᴴ * H s)).trace.re)
      (2 * (m' * ((H s)⁻¹ * (m s)ᴴ * H s)).trace.re +
        (D * (m s * ((H s)⁻¹ * (m s)ᴴ * H s) - (H s)⁻¹ * (m s)ᴴ * H s * m s) *
          (H s)⁻¹).trace.re) s := by
  have h1 : HasDerivAt (fun s => (m s)ᴴ) m'ᴴ s := by
    have h1 : HasDerivAt (fun s => star (m s)) (star m') s := hm.star
    exact h1
  have h2 := hm.mul (((hasDerivAt_inv hH hs.isUnit).mul h1).mul hH)
  have h3 := (Complex.reLm.comp
    (Matrix.traceLinearMap (Fin 2) ℝ ℂ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h2
  refine h3.congr_deriv ?_
  change (m' * ((H s)⁻¹ * (m s)ᴴ * H s) + m s * ((-((H s)⁻¹ * D * (H s)⁻¹) * (m s)ᴴ +
    (H s)⁻¹ * m'ᴴ) * H s + (H s)⁻¹ * (m s)ᴴ * D)).trace.re = _
  have h4 : (m s * ((H s)⁻¹ * m'ᴴ * H s)).trace = star (m' * ((H s)⁻¹ * (m s)ᴴ * H s)).trace := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_nonsing_inv, hs.isHermitian.eq]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  have h5 : (m s * ((H s)⁻¹ * D * (H s)⁻¹ * (m s)ᴴ * H s)).trace =
      (D * ((H s)⁻¹ * (m s)ᴴ * H s * m s) * (H s)⁻¹).trace := by
    rw [show m s * ((H s)⁻¹ * D * (H s)⁻¹ * (m s)ᴴ * H s) =
        m s * (H s)⁻¹ * (D * ((H s)⁻¹ * (m s)ᴴ * H s)) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h6 : (m s * ((H s)⁻¹ * (m s)ᴴ * D)).trace =
      (D * (m s * ((H s)⁻¹ * (m s)ᴴ * H s)) * (H s)⁻¹).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).1 hs.isUnit), Matrix.mul_one]
  have h7 : (m s * ((H s)⁻¹ * m'ᴴ * H s)).trace.re =
      (m' * ((H s)⁻¹ * (m s)ᴴ * H s)).trace.re := by rw [h4]; simp
  rw [mul_sub, sub_mul, Matrix.trace_sub, Complex.sub_re, ← h5, ← h6]
  simp only [mul_add, add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg,
    Complex.add_re, Complex.neg_re, h7]
  ring

/-- The square of the norm is smooth in the metric and the matrix. -/
theorem contDiffAt_trace_mul_adjoint {x : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ}
    (hx : IsUnit x.1) :
    ContDiffAt ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      (p.2 * (p.1⁻¹ * p.2ᴴ * p.1)).trace.re) x := by
  obtain ⟨u, hu⟩ := hx
  have h1 : ContDiffAt ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      p.1⁻¹) x := by
    have h1 := contDiffAt_ringInverse ℝ u (n := ∞)
    rw [hu] at h1
    have h4 : Ring.inverse ∘ Prod.fst =
        fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ => p.1⁻¹ :=
      funext fun p => (Matrix.nonsing_inv_eq_ringInverse p.1).symm
    exact h4 ▸ h1.comp x contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      p.2ᴴ) x := (starL' ℝ).contDiff.contDiffAt.comp x contDiffAt_snd
  exact (Complex.reLm.comp
    (Matrix.traceLinearMap (Fin 2) ℝ ℂ)).toContinuousLinearMap.contDiff.contDiffAt.comp x
      (contDiffAt_snd.mul ((h1.mul h2).mul contDiffAt_fst))

/-- The potential is differentiable where the metric is. -/
theorem differentiableAt_matrixPotential
    {h : V × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {z : V × Matrix (Fin 2) (Fin 2) ℂ} (hh : DifferentiableAt ℝ h z) (hz : (h z).PosDef) :
    DifferentiableAt ℝ (matrixPotential h) z := by
  have h1 : DifferentiableAt ℝ (fun y : V => ‖y‖ ^ 2 / 4) z.1 := by
    simp only [div_eq_mul_inv]
    exact ((contDiff_norm_sq ℂ (n := 1)).differentiable (by simp) z.1).mul_const _
  have h2 : DifferentiableAt ℝ (fun z => (h z, z.2)) z := hh.prodMk differentiableAt_snd
  have h3 := (contDiffAt_trace_mul_adjoint (x := (h z, z.2)) hz.isUnit).differentiableAt (by simp)
  have h4 := h1.comp z differentiableAt_fst
  have h5 := h3.comp z h2
  exact h4.add h5

/-- The derivative of the potential. -/
theorem fderiv_matrixPotential {h : V × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {z : V × Matrix (Fin 2) (Fin 2) ℂ} (hh : DifferentiableAt ℝ h z) (hz : (h z).PosDef)
    (w : V × Matrix (Fin 2) (Fin 2) ℂ) : fderiv ℝ (matrixPotential h) z w =
      (inner ℂ z.1 w.1).re / 2 + (2 * (w.2 * ((h z)⁻¹ * z.2ᴴ * h z)).trace.re +
        (fderiv ℝ h z w * (z.2 * ((h z)⁻¹ * z.2ᴴ * h z) - (h z)⁻¹ * z.2ᴴ * h z * z.2) *
          (h z)⁻¹).trace.re) := by
  let := InnerProductSpace.complexToReal (G := V)
  have hL : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    rw [one_smul] at h
    exact h
  have h0 : z + (0 : ℝ) • w = z := by simp
  have h1 := (h0.symm ▸ (differentiableAt_matrixPotential hh hz).hasFDerivAt :
    HasFDerivAt (matrixPotential h) _ (z + (0 : ℝ) • w)).comp_hasDerivAt 0 hL
  have h2 : HasDerivAt (fun s : ℝ => h (z + s • w)) (fderiv ℝ h z w) 0 :=
    (h0.symm ▸ hh.hasFDerivAt : HasFDerivAt h _ (z + (0 : ℝ) • w)).comp_hasDerivAt 0 hL
  have h3 : HasDerivAt (fun s : ℝ => (z + s • w).2) w.2 0 := hL.snd
  have h4 : HasDerivAt (fun s : ℝ => (z + s • w).1) w.1 0 := hL.fst
  have h5 : HasDerivAt (fun s : ℝ => ‖(z + s • w).1‖ ^ 2 / 4) _ 0 := h4.norm_sq.div_const (4 : ℝ)
  have h6 : HasDerivAt (fun s : ℝ => matrixPotential h (z + s • w)) _ 0 :=
    HasDerivAt.add h5 (hasDerivAt_trace_mul_adjoint h2 (by rwa [h0]) h3)
  have h7 := HasDerivAt.unique h1 h6
  rw [h0] at h7
  refine h7.trans ?_
  rw [real_inner_eq_re_inner ℂ, RCLike.re_eq_complex_re]
  ring

/-- Where `m` is `ζ` times its adjoint, the summand of `m` does not contribute. -/
theorem neg_fderiv_matrixPotential {h : V × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {z : V × Matrix (Fin 2) (Fin 2) ℂ} (hh : DifferentiableAt ℝ h z) (hz : (h z).PosDef) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) (hm : z.2 = ζ • ((h z)⁻¹ * z.2ᴴ * h z)) {w : V × Matrix (Fin 2) (Fin 2) ℂ}
    (hw : (conj ζ * (z.2 * w.2).trace).im = 0) :
    -fderiv ℝ (matrixPotential h) z (Complex.I • w) = liouvilleForm z.1 w.1 := by
  rw [fderiv_matrixPotential hh hz]
  have h1 : conj ζ * ζ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hζ]
    simp
  have h2 : (h z)⁻¹ * z.2ᴴ * h z = conj ζ • z.2 := by
    nth_rewrite 2 [hm]
    rw [smul_smul, h1, one_smul]
  simp only [h2, Matrix.mul_smul, Matrix.smul_mul, sub_self, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.trace_zero, Matrix.trace_smul, Prod.smul_fst, Prod.smul_snd, inner_smul_right,
    Matrix.trace_mul_comm w.2, smul_eq_mul]
  have h3 : (conj ζ * (Complex.I * (z.2 * w.2).trace)).re = 0 := by
    rw [mul_left_comm, Complex.I_mul_re, hw, neg_zero]
  rw [h3, Complex.I_mul_re, liouvilleForm, symplecticForm, Complex.zero_re]
  ring

/-- The second derivative along a line. -/
theorem fderiv_fderiv_of_line {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Z → ℝ}
    (hf : ContDiff ℝ ∞ f) {x w : Z} {a b : ℝ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (h : ∀ s : ℝ, f (x + s • w) = a + b * s + s ^ 2 * ρ s) :
    fderiv ℝ (fderiv ℝ f) x w w = 2 * ρ 0 := by
  have hL : ∀ s, HasDerivAt (fun s : ℝ => x + s • w) w s := fun s => by
    have h := ((hasDerivAt_id s).smul_const w).const_add x
    rw [one_smul] at h
    exact h
  have h1 : ∀ s : ℝ, fderiv ℝ f (x + s • w) w = b + (2 * s * ρ s + s ^ 2 * deriv ρ s) := fun s => by
    have h1 := (hf.differentiable (by simp) (x + s • w)).hasFDerivAt.comp_hasDerivAt s (hL s)
    have h2 : HasDerivAt (fun s : ℝ => a + b * s + s ^ 2 * ρ s)
        (b * 1 + ((2 : ℕ) * s ^ (2 - 1) * ρ s + s ^ 2 * deriv ρ s)) s :=
      (((hasDerivAt_id s).const_mul b).const_add a).add
        ((hasDerivAt_pow 2 s).mul (hρ.differentiable (by simp) s).hasDerivAt)
    have h3 : f ∘ (fun s : ℝ => x + s • w) = fun s : ℝ => a + b * s + s ^ 2 * ρ s := funext h
    rw [h3] at h1
    rw [h1.unique h2]
    simp
  have hd : Differentiable ℝ (deriv ρ) :=
    ((contDiff_infty_iff_deriv.1 hρ).2).differentiable (by simp)
  have h2 : HasDerivAt (fun s : ℝ => 2 * s * ρ s) (2 * 1 * ρ 0 + 2 * 0 * deriv ρ 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul (hρ.differentiable (by simp) 0).hasDerivAt
  have h3 : HasDerivAt (fun s : ℝ => s ^ 2 * deriv ρ s)
      ((2 : ℕ) * 0 ^ (2 - 1) * deriv ρ 0 + 0 ^ 2 * deriv (deriv ρ) 0) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul (hd 0).hasDerivAt
  have h4 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h5 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • w))
      (fderiv ℝ (fderiv ℝ f) (x + (0 : ℝ) • w) w) 0 := (h4 _).hasFDerivAt.comp_hasDerivAt 0 (hL 0)
  have h6 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • w) w)
      (fderiv ℝ (fderiv ℝ f) (x + (0 : ℝ) • w) w w) 0 := by
    simpa using h5.clm_apply (hasDerivAt_const 0 w)
  rw [funext h1] at h6
  have h7 := h6.unique ((h2.add h3).const_add b)
  simpa using h7

/-- The potential is smooth where the metric is. -/
theorem contDiff_matrixPotential {h : V × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hh : ContDiff ℝ ∞ h) (hz : ∀ z, (h z).PosDef) : ContDiff ℝ ∞ (matrixPotential h) := by
  have h1 : ContDiff ℝ ∞ fun z : V × Matrix (Fin 2) (Fin 2) ℂ => ‖z.1‖ ^ 2 / 4 := by
    simp only [div_eq_mul_inv]
    exact ((contDiff_norm_sq ℂ).comp contDiff_fst).mul contDiff_const
  have h2 : ContDiff ℝ ∞ fun z => (h z, z.2) := hh.prodMk contDiff_snd
  have h3 : ContDiff ℝ ∞ fun z => (z.2 * ((h z)⁻¹ * z.2ᴴ * h z)).trace.re :=
    contDiff_iff_contDiffAt.2 fun z => by
      have h4 := (contDiffAt_trace_mul_adjoint (x := (h z, z.2)) (hz z).isUnit).comp z h2.contDiffAt
      exact h4
  exact h1.add h3

/-- At `m = 0` it is strictly plurisubharmonic. -/
theorem matrixPotential_pos {h : V × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hh : ContDiff ℝ ∞ h) {Q : V} (hz : ∀ z, (h z).PosDef) {w : V × Matrix (Fin 2) (Fin 2) ℂ}
    (hw : w ≠ 0) : 0 < fderiv ℝ (fderiv ℝ (matrixPotential h)) (Q, 0) w w +
      fderiv ℝ (fderiv ℝ (matrixPotential h)) (Q, 0) (Complex.I • w) (Complex.I • w) := by
  have h1 : ∀ u : V × Matrix (Fin 2) (Fin 2) ℂ,
      fderiv ℝ (fderiv ℝ (matrixPotential h)) (Q, 0) u u =
        2 * (‖u.1‖ ^ 2 / 4 + (u.2 * ((h (Q, 0))⁻¹ * u.2ᴴ * h (Q, 0))).trace.re) := fun u => by
    have h2 : ContDiff ℝ ∞ fun s : ℝ => ((h ((Q, 0) + s • u)), u.2) := by fun_prop
    have h3 : ContDiff ℝ ∞ fun s : ℝ => ‖u.1‖ ^ 2 / 4 +
        (u.2 * ((h ((Q, 0) + s • u))⁻¹ * u.2ᴴ * h ((Q, 0) + s • u))).trace.re :=
      contDiff_const.add (contDiff_iff_contDiffAt.2 fun s => by
        have h4 := (contDiffAt_trace_mul_adjoint (x := (h ((Q, 0) + s • u), u.2))
          (hz _).isUnit).comp s h2.contDiffAt
        exact h4)
    refine (fderiv_fderiv_of_line (contDiff_matrixPotential hh hz) (a := ‖Q‖ ^ 2 / 4)
      (b := (inner ℂ Q u.1).re / 2) h3 fun s => ?_).trans ?_
    · have h4 : ‖Q + s • u.1‖ ^ 2 = ‖Q‖ ^ 2 + 2 * (s * (inner ℂ Q u.1).re) + s ^ 2 * ‖u.1‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ), norm_smul, ← Complex.coe_smul, inner_smul_right, mul_pow,
          Real.norm_eq_abs, sq_abs, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
      simp only [matrixPotential, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        zero_add, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, Complex.smul_re, smul_eq_mul, h4]
      ring
    · simp
  have h2 : ∀ u : V × Matrix (Fin 2) (Fin 2) ℂ, u ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (matrixPotential h)) (Q, 0) u u := fun u hu => by
    rw [h1]
    rcases eq_or_ne u.2 0 with h3 | h3
    · have h4 : u.1 ≠ 0 := fun h4 => hu (Prod.ext h4 h3)
      have h5 := norm_pos_iff.2 h4
      simp only [h3, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
      positivity
    · have h5 := trace_mul_adjoint_pos (hz (Q, 0)) h3
      positivity
  exact add_pos (h2 w hw) (h2 _ (smul_ne_zero Complex.I_ne_zero hw))

end SeidelSmith
