/-
On the flat three-torus the operators of the connections `c J dx₀` and `(c - π) J dx₀` of `SU(2)`
are conjugate.
-/
import Canon.Lemmas.Gauge.SpectralFlowConjugation
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Manifold.TorusFrame

/-!
# The shift by `π` of the diagonal connections on the three-torus

Let `J = diag(i, -i)` and let `x₀` be the first coordinate of the flat three-torus `ℝ³ / ℤ³`.
The function `u = diag(e^{2πi x₀}, 1)` is well defined on the torus, with values in the unitary
two-by-two matrices, and `u (c J) u⁻¹ dx₀ + u d(u⁻¹) = (c - π) J dx₀ - πi dx₀`.  The last term
is central, so it does not enter the covariant derivative of forms with values in the matrices,
on which a connection acts by commutators.  Hence the map `(η, ζ) ↦ (u η u⁻¹, u ζ u⁻¹)` carries
the operator `(η, ζ) ↦ (⋆d_A η - d_A ⋆ζ, d_A ⋆η)` of `A = c J dx₀` to that of
`A' = (c - π) J dx₀`, although `u` is not a gauge transformation of `SU(2)`: its determinant is
not one, and no central multiple of it is a function on the torus with values in `SU(2)`.

## Main definitions

* `Gauge.torusTwist`: the function `diag(e^{2πi x₀}, 1)` on the flat three-torus.
* `Gauge.torusShiftEquiv`: the conjugation by `torusTwist` of pairs of forms.

## Main results

* `Gauge.conjugates_torusTwist`: `torusTwist` conjugates `c J dx₀` to `(c - π) J dx₀`, up to
  central elements.
* `Gauge.eigenspace_oddSignatureOperator_torusShift`: `torusShiftEquiv` carries every eigenspace
  of the operator of `c J dx₀` onto the eigenspace, for the same number, of the operator of
  `(c - π) J dx₀`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- The diagonal matrix `diag(e^{2πis}, 1)`, for a real number `s`. -/
def twistMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (2 * Real.pi * s * Complex.I), 0; 0, 1]

/-- The matrix `diag(e^{2πis}, 1)` is `e^{2πis} diag(1, 0) + diag(0, 1)`. -/
theorem twistMatrix_eq_smul_add : twistMatrix = fun s : ℝ =>
    Complex.exp (2 * Real.pi * s * Complex.I) • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
      !![0, 0; 0, 1] := by
  funext s
  ext a b
  fin_cases a <;> fin_cases b <;> simp [twistMatrix]

/-- The matrices `diag(e^{2πis}, 1)` and `diag(e^{-2πis}, 1)` are inverse to each other. -/
theorem twistMatrix_mul_neg (s : ℝ) : twistMatrix s * twistMatrix (-s) = 1 := by
  have h : Complex.exp (2 * Real.pi * s * Complex.I) *
      Complex.exp (-(2 * Real.pi * s * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [twistMatrix, Matrix.mul_apply, Fin.sum_univ_two, h]

/-- The matrix `diag(e^{2πis}, 1)` does not change when an integer is added to `s`. -/
theorem twistMatrix_add_intCast (s : ℝ) (n : ℤ) : twistMatrix (s + n) = twistMatrix s := by
  have h : Complex.exp (2 * Real.pi * ((s + n : ℝ) : ℂ) * Complex.I) =
      Complex.exp (2 * Real.pi * s * Complex.I) := by
    have e : 2 * Real.pi * ((s + n : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * s * Complex.I + n * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold twistMatrix
  rw [h]

/-- The conjugate transpose of `diag(e^{2πis}, 1)` is `diag(e^{-2πis}, 1)`. -/
theorem conjTranspose_twistMatrix (s : ℝ) : (twistMatrix s).conjTranspose = twistMatrix (-s) := by
  have h : (starRingEnd ℂ) (Complex.exp (2 * Real.pi * s * Complex.I)) =
      Complex.exp (-(2 * Real.pi * s * Complex.I)) := by
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, mul_neg]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [twistMatrix, Matrix.conjTranspose_apply, h]

/-- Conjugation by `diag(e^{2πis}, 1)` preserves the traceless skew-Hermitian matrices. -/
theorem twistMatrix_mul_mul_mem_su2 (s : ℝ) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ SU2Rep.su2) : twistMatrix s * X * twistMatrix (-s) ∈ SU2Rep.su2 := by
  rw [SU2Rep.mem_su2_iff] at hX ⊢
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_twistMatrix,
      conjTranspose_twistMatrix, neg_neg, hX.1, Matrix.neg_mul, Matrix.mul_neg, ← mul_assoc]
  · rw [Matrix.trace_mul_comm, ← mul_assoc]
    have h := twistMatrix_mul_neg (-s)
    rw [neg_neg] at h
    rw [h, one_mul, hX.2]

/-- The derivative of `s ↦ diag(e^{2πis}, 1)` is `diag(2πi e^{2πis}, 0)`. -/
theorem hasDerivAt_twistMatrix (s : ℝ) :
    HasDerivAt twistMatrix
      (!![2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * s * Complex.I), 0; 0, 0] :
        Matrix (Fin 2) (Fin 2) ℂ) s := by
  have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * s * Complex.I : ℂ)) (2 * Real.pi * Complex.I)
      s := by
    have h := ((hasDerivAt_id s).ofReal_comp.const_mul (2 * Real.pi : ℂ)).mul_const Complex.I
    simpa using h
  have h2 := (h1.cexp.smul_const (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)).add_const
    (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)
  have e : (Complex.exp (2 * Real.pi * s * Complex.I) * (2 * Real.pi * Complex.I)) •
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * s * Complex.I), 0; 0, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [mul_comm]
  rw [← twistMatrix_eq_smul_add, e] at h2
  exact h2

/-- The function `s ↦ diag(e^{2πis}, 1)` is smooth. -/
theorem contDiff_twistMatrix : ContDiff ℝ ∞ twistMatrix := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => Complex.exp (2 * Real.pi * s * Complex.I)) :=
    Complex.contDiff_exp.comp
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)
  rw [twistMatrix_eq_smul_add]
  exact (h.smul contDiff_const).add contDiff_const

/-- The function `q ↦ diag(e^{2πi q₀}, 1)` on the flat three-torus: it does not depend on the
choice of the coordinate `q₀` of the point `q`, which is determined up to integers. -/
def torusTwist (q : FlatTorus 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  twistMatrix (FlatTorus.lift q 0)

/-- The function `q ↦ diag(e^{-2πi q₀}, 1)` on the flat three-torus, the inverse of
`torusTwist`. -/
def torusTwistInv (q : FlatTorus 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  twistMatrix (-(FlatTorus.lift q 0))

/-- The product of `torusTwist` and `torusTwistInv` is one. -/
theorem torusTwist_mul_torusTwistInv (q : FlatTorus 3) : torusTwist q * torusTwistInv q = 1 :=
  twistMatrix_mul_neg _

/-- The product of `torusTwistInv` and `torusTwist` is one. -/
theorem torusTwistInv_mul_torusTwist (q : FlatTorus 3) : torusTwistInv q * torusTwist q = 1 := by
  have h := twistMatrix_mul_neg (-(FlatTorus.lift q 0))
  rwa [neg_neg] at h

/-- The value of `torusTwist` at the image of a point `z` of `ℝ³`. -/
theorem torusTwist_proj (z : EuclideanSpace ℝ (Fin 3)) :
    torusTwist (FlatTorus.proj z) = twistMatrix (z 0) := by
  obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 (FlatTorus.proj_lift (FlatTorus.proj z)) 0
  have h : z 0 = FlatTorus.lift (FlatTorus.proj z) 0 + n := by linarith
  rw [torusTwist, h, twistMatrix_add_intCast]

/-- The value of `torusTwistInv` at the image of a point `z` of `ℝ³`. -/
theorem torusTwistInv_proj (z : EuclideanSpace ℝ (Fin 3)) :
    torusTwistInv (FlatTorus.proj z) = twistMatrix (-(z 0)) := by
  obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 (FlatTorus.proj_lift (FlatTorus.proj z)) 0
  have h : -(FlatTorus.lift (FlatTorus.proj z) 0) = -(z 0) + n := by linarith
  rw [torusTwistInv, h, twistMatrix_add_intCast]

/-- The function `torusTwist` is smooth. -/
theorem contMDiff_torusTwist :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ torusTwist := by
  rw [FlatTorus.contMDiff_iff_contDiff_comp_proj]
  have e : torusTwist ∘ FlatTorus.proj = fun z : EuclideanSpace ℝ (Fin 3) => twistMatrix (z 0) :=
    funext torusTwist_proj
  rw [e]
  exact contDiff_twistMatrix.comp
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

/-- The function `torusTwistInv` is smooth. -/
theorem contMDiff_torusTwistInv :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ torusTwistInv := by
  rw [FlatTorus.contMDiff_iff_contDiff_comp_proj]
  have e : torusTwistInv ∘ FlatTorus.proj =
      fun z : EuclideanSpace ℝ (Fin 3) => twistMatrix (-(z 0)) := funext torusTwistInv_proj
  rw [e]
  exact contDiff_twistMatrix.comp
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.neg

/-- The derivative of `torusTwistInv` at the image of a point `z` of `ℝ³`, along a vector `v`:
`-v₀ diag(2πi e^{-2πi z₀}, 0)`. -/
theorem mfderiv_torusTwistInv (z v : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.fromTangentSpace (torusTwistInv (FlatTorus.proj z))
        (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) torusTwistInv (FlatTorus.proj z) v) =
      (-(v 0)) • (!![2 * Real.pi * Complex.I *
        Complex.exp (2 * Real.pi * ((-(z 0) : ℝ) : ℂ) * Complex.I), 0; 0, 0] :
          Matrix (Fin 2) (Fin 2) ℂ) := by
  have e : torusTwistInv ∘ FlatTorus.proj =
      twistMatrix ∘ fun z : EuclideanSpace ℝ (Fin 3) => -(z 0) := funext torusTwistInv_proj
  have h : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => -(z 0))
      (-(EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) z :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.neg
  rw [FlatTorus.mfderiv_proj_eq_fderiv, e,
    ((hasDerivAt_twistMatrix (-(z 0))).hasFDerivAt.comp z h).fderiv]
  rfl

/-- On the flat three-torus the function `u = diag(e^{2πi q₀}, 1)` and its inverse conjugate
the connection `c J dx₀` of `SU(2)`, `J = diag(i, -i)`, to the connection `(c - π) J dx₀`: one
has `u (c J) u⁻¹ dx₀ + u d(u⁻¹) = (c - π) J dx₀ - πi dx₀`, and the last term is central. -/
theorem conjugates_torusTwist (c : ℝ)
    {A A' : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A q ![v] =
      (c * v 0) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
    (hA' : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A' q ![v] =
      ((c - Real.pi) * v 0) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) :
    Conjugates torusTwist torusTwistInv A A' where
  contMDiff_left := contMDiff_torusTwist
  contMDiff_right := contMDiff_torusTwistInv
  mul_eq_one := torusTwist_mul_torusTwistInv
  mul_eq_one' := torusTwistInv_mul_torusTwist
  carries q v Y := by
    obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
    change EuclideanSpace ℝ (Fin 3) at v
    have e : A' (FlatTorus.proj z) ![v] - (torusTwist (FlatTorus.proj z) *
        A (FlatTorus.proj z) ![v] * torusTwistInv (FlatTorus.proj z) +
        torusTwist (FlatTorus.proj z) *
          NormedSpace.fromTangentSpace (torusTwistInv (FlatTorus.proj z))
            (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) torusTwistInv (FlatTorus.proj z) v)) =
        ((Real.pi * v 0 : ℝ) * Complex.I : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [mfderiv_torusTwistInv z v, hA', hA, torusTwist_proj, torusTwistInv_proj]
      have h : Complex.exp (2 * Real.pi * (z 0 : ℝ) * Complex.I) *
          Complex.exp (-(2 * Real.pi * (z 0 : ℝ) * Complex.I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [twistMatrix]
      · linear_combination (-(c : ℂ) * ((v 0 : ℝ) : ℂ) * Complex.I +
          2 * Real.pi * ((v 0 : ℝ) : ℂ) * Complex.I) * h
      · ring
    rw [e]
    exact (Commute.one_left Y).smul_left _
  mem_span q X hX := by
    rw [span_lieAlgebra_specialUnitaryGroup_two] at hX ⊢
    exact twistMatrix_mul_mul_mem_su2 _ hX

/-- The linear equivalence `(η, ζ) ↦ (u η u⁻¹, u ζ u⁻¹)`, for `u = diag(e^{2πi q₀}, 1)`, of the
pairs of a one-form and a three-form on the flat three-torus with values in the complex
two-by-two matrices. -/
def torusShiftEquiv :
    (((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
        ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) ≃ₗ[ℝ]
      (((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
        ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) :=
  (conjFormEquiv torusTwist torusTwistInv torusTwist_mul_torusTwistInv
      torusTwistInv_mul_torusTwist 1).prodCongr
    (conjFormEquiv torusTwist torusTwistInv torusTwist_mul_torusTwistInv
      torusTwistInv_mul_torusTwist 3)

/-- **The shift by `π` on the torus.**  Let `J = diag(i, -i)`.  On the flat three-torus the
linear equivalence `torusShiftEquiv`, which does not depend on `c`, carries every eigenspace of
the operator `(η, ζ) ↦ (⋆d_A η - d_A ⋆ζ, d_A ⋆η)` of the connection `A = c J dx₀` of `SU(2)`
onto the eigenspace, for the same number, of the operator of the connection
`A' = (c - π) J dx₀`. -/
theorem eigenspace_oddSignatureOperator_torusShift (c μ : ℝ)
    {A A' : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A q ![v] =
      (c * v 0) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
    (hA' : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A' q ![v] =
      ((c - Real.pi) * v 0) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) :
    SpectralFlow.eigenspace
        (IsSpectralFlow.oddSignatureOperator A' (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ =
      (SpectralFlow.eigenspace
        (IsSpectralFlow.oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3))
          μ).map (torusShiftEquiv : _ →ₗ[ℝ] _) := by
  have h := conjugates_torusTwist c hA hA'
  have h' : Conjugates torusTwistInv torusTwist A' A := h.symm fun q X hX => by
    rw [span_lieAlgebra_specialUnitaryGroup_two] at hX ⊢
    have h1 := twistMatrix_mul_mul_mem_su2 (-(FlatTorus.lift q 0)) hX
    rwa [neg_neg] at h1
  exact h.eigenspace_oddSignatureOperator h' (FlatTorus.metric 3) (FlatTorus.orientation 3) μ

end Gauge
