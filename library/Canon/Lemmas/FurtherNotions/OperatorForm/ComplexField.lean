/-
Covariant derivatives along complex vector fields on the moduli space.
-/
import Canon.Lemmas.FurtherNotions.OperatorForm.Products

/-!
# Complex vector fields on the moduli space

The sections of the powers of the prequantum line bundle have covariant derivatives `∇_X s` along
the complex vector fields `X` on the moduli space, the smooth sections of its complexified tangent
bundle.

## Main definitions

* `QuantumRep.SUn.QuantumModuli.ComplexField`: smooth complex vector fields.
* `QuantumRep.SUn.QuantumModuli.covField`: the covariant derivative.

## Main results

* `QuantumRep.SUn.QuantumModuli.covField_mul`: the rule of Leibniz.
* `QuantumRep.SUn.QuantumModuli.covField_mem`: the derivatives are smooth sections.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open FurtherNotions.ExplicitFormula FurtherNotions.OperatorForm
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- A smooth complex vector field `re + √-1 im` on the moduli space: a section of the complexified
tangent bundle. -/
structure ComplexField where
  /-- The real part. -/
  re : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))
  /-- The imaginary part. -/
  im : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))
  contMDiff_re : letI := Q.charted; letI := Q.isManifold;
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, re m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))
  contMDiff_im : letI := Q.charted; letI := Q.isManifold;
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, im m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))

/-- The covariant derivative `∇_X s` of a section of the `k`-th power of the line bundle along the
complex vector field `X`. -/
def covField (k : ℕ+) (X : Q.ComplexField) (s : Q.CircleBundle → ℂ) (p : Q.CircleBundle) : ℂ :=
  Q.covAlong k s p (X.re (Q.projIrr p)) + Complex.I * Q.covAlong k s p (X.im (Q.projIrr p))

variable {Q} {k : ℕ+} {s : Q.CircleBundle → ℂ} {φ : irreducibleModuli g n d → ℂ}

/-- **The rule of Leibniz** for the covariant derivative along a tangent vector. -/
theorem covAlong_mul (hφ : letI := Q.charted; ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ φ)
    (hs : s ∈ Q.smoothSections k) (p : Q.CircleBundle)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) : letI := Q.charted
    Q.covAlong k (fun q => φ (Q.projIrr q) * s q) p v =
      dComplex (𝓡 (moduliDim g n)) φ (Q.projIrr p) v * s p +
        φ (Q.projIrr p) * Q.covAlong k s p v := by
  let := Q.charted
  refine (covDeriv_mul_base Q.θ k (Q.contMDiff_proj.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp)) (hs.1.mdifferentiableAt (by simp)) _).trans ?_
  exact congrArg (fun w => dComplex (𝓡 (moduliDim g n)) φ (Q.projIrr p) w * s p +
    φ (Q.projIrr p) * Q.covAlong k s p v) (Function.surjInv_eq (Q.surjective_mfderiv_proj p) v)

/-- The covariant derivative along a tangent vector is additive. -/
theorem covAlong_add {s' : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k)
    (hs' : s' ∈ Q.smoothSections k) (p : Q.CircleBundle)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.covAlong k (s + s') p v = Q.covAlong k s p v + Q.covAlong k s' p v :=
  Q.cov_add k hs.1 hs'.1 p _

/-- The covariant derivative along a tangent vector is homogeneous. -/
theorem covAlong_smul (hs : s ∈ Q.smoothSections k) (a : ℂ) (p : Q.CircleBundle)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.covAlong k (a • s) p v = a * Q.covAlong k s p v :=
  Q.cov_smul k hs.1 a p _

/-- **The rule of Leibniz** for the covariant derivative along a complex vector field. -/
theorem covField_mul (hφ : letI := Q.charted; ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ φ)
    (hs : s ∈ Q.smoothSections k) (X : Q.ComplexField) (p : Q.CircleBundle) : letI := Q.charted
    Q.covField k X (fun q => φ (Q.projIrr q) * s q) p =
      (dComplex (𝓡 (moduliDim g n)) φ (Q.projIrr p) (X.re (Q.projIrr p)) +
        Complex.I * dComplex (𝓡 (moduliDim g n)) φ (Q.projIrr p) (X.im (Q.projIrr p))) * s p +
          φ (Q.projIrr p) * Q.covField k X s p := by
  rw [covField, covField, covAlong_mul hφ hs, covAlong_mul hφ hs]
  ring

/-- The covariant derivative along a complex vector field is additive. -/
theorem covField_add {s' : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k)
    (hs' : s' ∈ Q.smoothSections k) (X : Q.ComplexField) (p : Q.CircleBundle) :
    Q.covField k X (s + s') p = Q.covField k X s p + Q.covField k X s' p := by
  rw [covField, covField, covField, covAlong_add hs hs', covAlong_add hs hs']
  ring

/-- The covariant derivative of a product vanishes where both factors do. -/
theorem covField_mul_eq_zero (hφ : letI := Q.charted; ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ φ)
    (hs : s ∈ Q.smoothSections k) (X : Q.ComplexField) {p : Q.CircleBundle}
    (hφp : φ (Q.projIrr p) = 0) (hsp : s p = 0) :
    Q.covField k X (fun q => φ (Q.projIrr q) * s q) p = 0 := by
  rw [covField_mul hφ hs, hφp, hsp, mul_zero, zero_mul, add_zero]

variable {ι : Type*} [Fintype ι] {H : ι → irreducibleModuli g n d → ℝ}
  {V Y : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H V Y W)

include hF

/-- The covariant derivative of a smooth section along a smooth vector field is a smooth
section. -/
theorem covAlong_mem {X : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hX : letI := Q.charted; letI := Q.isManifold;
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        fun m => (⟨m, X m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)))
    (hs : s ∈ Q.smoothSections k) :
    (fun p => Q.covAlong k s p (X (Q.projIrr p))) ∈ Q.smoothSections k := by
  convert (Q.smoothSections k).smul_mem (1 + Complex.I)
    (partOneZero_covAlong_mem (J := fun _ v => v) hF hX hX hs) using 1
  funext p
  rw [Pi.smul_apply, partOneZero, smul_eq_mul]
  linear_combination (Q.covAlong k s p (X (Q.projIrr p)) / 2) * Complex.I_sq

/-- The covariant derivative of a smooth section along a complex vector field is a smooth
section. -/
theorem covField_mem (X : Q.ComplexField) (hs : s ∈ Q.smoothSections k) :
    Q.covField k X s ∈ Q.smoothSections k :=
  (Q.smoothSections k).add_mem (covAlong_mem hF X.contMDiff_re hs)
    ((Q.smoothSections k).smul_mem Complex.I (covAlong_mem hF X.contMDiff_im hs))

end QuantumRep.SUn.QuantumModuli

end
