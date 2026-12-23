import Canon.Lemmas.Algebra.Lie.Bialgebra.OfAbelian
import Canon.Lemmas.LieGroup.UnitsComplex.Abelian
import Canon.Lemmas.LieGroup.UnitsComplex.Derivation
import Canon.Lemmas.LieGroup.UnitsComplex.Translation
import Canon.Lemmas.Poisson.CommutingDerivations
import Mathlib.LinearAlgebra.Contraction

/-!
# A Poisson–Lie structure on `ℂˣ` and a Lie bialgebra structure on its Lie algebra

The group `ℂˣ` of nonzero complex numbers is a real Lie group of dimension two. The two invariant
derivations `D₁ φ (z) = dφ_z(z)` and `D_i φ (z) = dφ_z(z i)` of `C^∞(ℂˣ)` commute, so for every
smooth function `h` the bracket `{φ, ψ} = h (D₁ φ · D_i ψ - D_i φ · D₁ ψ)` is a Poisson bracket.
For `h = log |z|` it is compatible with the multiplication of `ℂˣ`; for `h = 1` its value at the
identity on the real and the imaginary part is `1`. On the Lie algebra `ℂ` of `ℂˣ`, which is
abelian, the cocommutator `δ(X) = Re X • (1 ⊗ i - i ⊗ 1)` is a Lie bialgebra structure.
-/

open scoped Manifold ContDiff TensorProduct LieGroup

noncomputable section

/-- Two Poisson algebra structures with the same bracket are equal. -/
theorem PoissonAlgebra.ext_bracket {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {P Q : PoissonAlgebra R A} (h : P.bracket = Q.bracket) : P = Q := by
  cases P
  cases Q
  congr

namespace LieGroup.UnitsComplex

/-- The Poisson bracket `{φ, ψ} = h (D₁ φ · D_i ψ - D_i φ · D₁ ψ)` on `C^∞(ℂˣ)`, where
`D_v φ (z) = dφ_z(z v)`. -/
def weightedPoisson (h : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯ :=
  PoissonAlgebra.ofCommutingDerivations (invariantDerivation 1) (invariantDerivation Complex.I)
    (invariantDerivation_comm 1 Complex.I) h

theorem weightedPoisson_bracket_apply (h φ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (z : ℂˣ) :
    (weightedPoisson h).bracket φ ψ z =
      h z * (invariantDerivation 1 φ z * invariantDerivation Complex.I ψ z -
        invariantDerivation Complex.I φ z * invariantDerivation 1 ψ z) := by
  rw [weightedPoisson, PoissonAlgebra.ofCommutingDerivations_bracket]
  rfl

/-- The value at `z` of the bracket `h (D₁ φ · D_i ψ - D_i φ · D₁ ψ)` in terms of the
differentials `a` and `b` of `φ` and `ψ` at `z`. -/
theorem weightedPoisson_bracket_apply_of_hasMFDerivAt (h : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯)
    {φ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯} {z : ℂˣ} {a b : ℂ →L[ℝ] ℝ}
    (ha : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z a) (hb : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ψ z b) :
    (weightedPoisson h).bracket φ ψ z =
      h z * (a z * b (z * Complex.I) - a (z * Complex.I) * b z) := by
  rw [weightedPoisson_bracket_apply, invariantDerivation_apply, invariantDerivation_apply,
    invariantDerivation_apply, invariantDerivation_apply, mul_one, ha.mfderiv, hb.mfderiv]
  rfl

/-- A Poisson bracket on `C^∞(ℂˣ)` with the values
`h(z) (dφ_z(z) dψ_z(z i) - dφ_z(z i) dψ_z(z))` is the bracket
`h (D₁ φ · D_i ψ - D_i φ · D₁ ψ)`. -/
theorem eq_weightedPoisson {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯}
    {h : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯}
    (hP : ∀ (φ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (z : ℂˣ) (a b : ℂ →L[ℝ] ℝ),
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z a → HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ψ z b →
      P.bracket φ ψ z = h z * (a z * b (z * Complex.I) - a (z * Complex.I) * b z)) :
    P = weightedPoisson h :=
  PoissonAlgebra.ext_bracket <| LinearMap.ext fun φ => LinearMap.ext fun ψ =>
    ContMDiffMap.ext fun z => by
      rw [hP φ ψ z _ _ (φ.mdifferentiable z).hasMFDerivAt (ψ.mdifferentiable z).hasMFDerivAt,
        weightedPoisson_bracket_apply_of_hasMFDerivAt h (φ.mdifferentiable z).hasMFDerivAt
          (ψ.mdifferentiable z).hasMFDerivAt]

theorem invariantDerivation_comp_smoothLeftMul (v : ℂ) (φ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (x y : ℂˣ) :
    invariantDerivation v (φ.comp (𝑳 𝓘(ℝ, ℂ) x)) y = invariantDerivation v φ (x * y) := by
  rw [invariantDerivation_apply, invariantDerivation_apply, mfderiv_comp_smoothLeftMul,
    Units.val_mul, mul_assoc]

theorem invariantDerivation_comp_smoothRightMul (v : ℂ) (φ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (x y : ℂˣ) :
    invariantDerivation v (φ.comp (𝑹 𝓘(ℝ, ℂ) y)) x = invariantDerivation v φ (x * y) := by
  rw [invariantDerivation_apply, invariantDerivation_apply, mfderiv_comp_smoothRightMul,
    Units.val_mul, mul_right_comm]

/-- A functional `γ` on the Lie algebra `ℂ` of `ℂˣ` that is the differential of `φ` at `z`
carried back by the right translation by `z` has the values `γ(v) = D_v φ (z)`. -/
theorem apply_eq_invariantDerivation {φ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯} {z : ℂˣ}
    {γ : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ)}
    (hγ : ∀ v, γ v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => a * z) 1 v)) (v : ℂ) :
    γ v = invariantDerivation v φ z := by
  rw [hγ v, mfderiv_mul_right_one, invariantDerivation_apply, mul_comm]

theorem invariantDerivation_logNorm (v : ℂ) (z : ℂˣ) : invariantDerivation v logNorm z = v.re := by
  rw [invariantDerivation_apply, mfderiv_logNorm, mul_div_cancel_left₀ v z.ne_zero]

theorem invariantDerivation_reVal (v : ℂ) (z : ℂˣ) :
    invariantDerivation v reVal z = ((z : ℂ) * v).re := by
  rw [invariantDerivation_apply, mfderiv_reVal]

theorem invariantDerivation_imVal (v : ℂ) (z : ℂˣ) :
    invariantDerivation v imVal z = ((z : ℂ) * v).im := by
  rw [invariantDerivation_apply, mfderiv_imVal]

theorem logNorm_mul (x y : ℂˣ) : logNorm (x * y) = logNorm x + logNorm y := by
  rw [logNorm_apply, logNorm_apply, logNorm_apply, Units.val_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 x.ne_zero) (norm_ne_zero_iff.2 y.ne_zero)]

/-- The Poisson bracket `{φ, ψ} = log |z| (D₁ φ · D_i ψ - D_i φ · D₁ ψ)` on `C^∞(ℂˣ)`. -/
def logPoisson : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯ :=
  weightedPoisson logNorm

/-- The bracket `log |z| (D₁ φ · D_i ψ - D_i φ · D₁ ψ)` is compatible with the multiplication of
`ℂˣ`. -/
theorem logPoisson_bracket_mul (φ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (x y : ℂˣ) :
    logPoisson.bracket φ ψ (x * y) =
      logPoisson.bracket (φ.comp (𝑳 𝓘(ℝ, ℂ) x)) (ψ.comp (𝑳 𝓘(ℝ, ℂ) x)) y +
        logPoisson.bracket (φ.comp (𝑹 𝓘(ℝ, ℂ) y)) (ψ.comp (𝑹 𝓘(ℝ, ℂ) y)) x := by
  simp only [logPoisson, weightedPoisson_bracket_apply, invariantDerivation_comp_smoothLeftMul,
    invariantDerivation_comp_smoothRightMul, logNorm_mul]
  ring

/-- The real part, as a functional on the Lie algebra `ℂ` of `ℂˣ`, is the differential of
`log |z|` at `z` carried back by the right translation by `z`. -/
theorem reLm_apply_eq_mfderiv_logNorm (z : ℂˣ) (v : ℂ) :
    Complex.reLm v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) logNorm z
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => a * z) 1 v) := by
  rw [mfderiv_mul_right_one z v, mfderiv_logNorm, mul_div_cancel_right₀ _ z.ne_zero]
  rfl

/-- The imaginary part, as a functional on the Lie algebra `ℂ` of `ℂˣ`, is the differential at
`z` of `w ↦ Im (w z⁻¹)` carried back by the right translation by `z`. -/
theorem imLm_apply_eq_mfderiv_imVal_comp (z : ℂˣ) (v : ℂ) :
    Complex.imLm v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (imVal.comp (𝑹 𝓘(ℝ, ℂ) z⁻¹)) z
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => a * z) 1 v) := by
  rw [mfderiv_mul_right_one z v, mfderiv_comp_smoothRightMul, mfderiv_imVal, mul_assoc,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rfl

/-- The bracket `log |z| (D₁ φ · D_i ψ - D_i φ · D₁ ψ)` of `log |z|` and `w ↦ Im (w z⁻¹)` has the
value `log |z|` at `z`. -/
theorem logPoisson_bracket_logNorm_imVal_comp (z : ℂˣ) :
    logPoisson.bracket logNorm (imVal.comp (𝑹 𝓘(ℝ, ℂ) z⁻¹)) z = logNorm z := by
  rw [logPoisson, weightedPoisson_bracket_apply, invariantDerivation_comp_smoothRightMul,
    invariantDerivation_comp_smoothRightMul, invariantDerivation_logNorm,
    invariantDerivation_logNorm, invariantDerivation_imVal, invariantDerivation_imVal,
    mul_inv_cancel]
  simp

/-- The bracket `log |z| (D₁ φ · D_i ψ - D_i φ · D₁ ψ)` of `w ↦ Im (w z⁻¹)` and `log |z|` has the
value `-log |z|` at `z`. -/
theorem logPoisson_bracket_imVal_comp_logNorm (z : ℂˣ) :
    logPoisson.bracket (imVal.comp (𝑹 𝓘(ℝ, ℂ) z⁻¹)) logNorm z = -logNorm z := by
  rw [logPoisson, weightedPoisson_bracket_apply, invariantDerivation_comp_smoothRightMul,
    invariantDerivation_comp_smoothRightMul, invariantDerivation_logNorm,
    invariantDerivation_logNorm, invariantDerivation_imVal, invariantDerivation_imVal,
    mul_inv_cancel]
  simp

/-- The Poisson bracket `{φ, ψ} = D₁ φ · D_i ψ - D_i φ · D₁ ψ` on `C^∞(ℂˣ)`, with constant
coefficient. -/
def constPoisson : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯ :=
  weightedPoisson 1

/-- The bracket with constant coefficient of the real and the imaginary part is `1` at the
identity of `ℂˣ`. -/
theorem constPoisson_bracket_reVal_imVal_one : constPoisson.bracket reVal imVal 1 = 1 := by
  simp [constPoisson, weightedPoisson_bracket_apply, invariantDerivation_reVal,
    invariantDerivation_imVal]

/-- The bracket with constant coefficient has the values
`dφ_z(z) dψ_z(z i) - dφ_z(z i) dψ_z(z)`. -/
theorem constPoisson_bracket_apply_of_hasMFDerivAt {φ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯} {z : ℂˣ}
    {a b : ℂ →L[ℝ] ℝ} (ha : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z a)
    (hb : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ψ z b) :
    constPoisson.bracket φ ψ z = a z * b (z * Complex.I) - a (z * Complex.I) * b z := by
  rw [constPoisson, weightedPoisson_bracket_apply_of_hasMFDerivAt 1 ha hb, ContMDiffMap.coe_one,
    Pi.one_apply, one_mul]

/-- A Poisson bracket on `C^∞(ℂˣ)` with the values `dφ_z(z) dψ_z(z i) - dφ_z(z i) dψ_z(z)` is
the bracket with constant coefficient. -/
theorem eq_constPoisson {P : PoissonAlgebra ℝ C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯}
    (hP : ∀ (φ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (z : ℂˣ) (a b : ℂ →L[ℝ] ℝ),
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z a → HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ψ z b →
      P.bracket φ ψ z = a z * b (z * Complex.I) - a (z * Complex.I) * b z) :
    P = constPoisson :=
  eq_weightedPoisson fun φ ψ z a b ha hb => by
    rw [hP φ ψ z a b ha hb, ContMDiffMap.coe_one, Pi.one_apply, one_mul]

/-- The Lie bialgebra structure `δ(X) = Re X • (1 ⊗ i - i ⊗ 1)` on the Lie algebra `ℂ` of
`ℂˣ`. -/
def logBialgebra : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ) :=
  haveI := isLieAbelian
  LieBialgebra.ofAbelian (L := GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ) Complex.reLm (1 : ℂ) Complex.I
    Complex.I_re

theorem logBialgebra_cobracket (X : ℂ) :
    logBialgebra.cobracket X = X.re • ((1 : ℂ) ⊗ₜ[ℝ] Complex.I - Complex.I ⊗ₜ[ℝ] (1 : ℂ)) := by
  have := isLieAbelian
  exact LieBialgebra.ofAbelian_cobracket (L := GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ) Complex.reLm (1 : ℂ)
    Complex.I Complex.I_re X

/-- A Lie bialgebra structure on the Lie algebra `ℂ` of `ℂˣ` with the cocommutator
`δ(X) = Re X • (1 ⊗ i - i ⊗ 1)` is `logBialgebra`. -/
theorem eq_logBialgebra {B : LieBialgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ)}
    (hB : ∀ X : ℂ, B.cobracket X =
      X.re • ((1 : ℂ) ⊗ₜ[ℝ] Complex.I - Complex.I ⊗ₜ[ℝ] (1 : ℂ))) : B = logBialgebra :=
  LieBialgebra.ext_cobracket <| LinearMap.ext fun X =>
    (hB X).trans (logBialgebra_cobracket X).symm

/-- The pairing of `α ⊗ β` with the cocommutator `δ(X) = Re X • (1 ⊗ i - i ⊗ 1)`. -/
theorem dualDistrib_logBialgebra_cobracket (α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ))
    (X : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ) :
    TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (logBialgebra.cobracket X) =
      Complex.re X * (α (1 : ℂ) * β Complex.I - α Complex.I * β (1 : ℂ)) := by
  have := isLieAbelian
  have h := LieBialgebra.ofAbelian_cobracket (L := GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ) Complex.reLm
    (1 : ℂ) Complex.I Complex.I_re X
  rw [logBialgebra, h, map_smul, map_sub]
  rfl

/-- The cocommutator `δ(X) = Re X • (1 ⊗ i - i ⊗ 1)` is not zero: its pairing with `Re ⊗ Im`
at `X = 1` is `1`. -/
theorem logBialgebra_cobracket_ne_zero : logBialgebra.cobracket ≠ 0 := by
  intro h
  have h1 := dualDistrib_logBialgebra_cobracket Complex.reLm Complex.imLm (1 : ℂ)
  have h0 : logBialgebra.cobracket (1 : ℂ) = 0 := by
    rw [h]
    rfl
  rw [h0, map_zero] at h1
  change (0 : ℝ) = (1 : ℂ).re * ((1 : ℂ).re * Complex.I.im - Complex.I.re * (1 : ℂ).im) at h1
  norm_num at h1

/-- The derivative at the identity of a function `c log |z|` on `ℂˣ` is `X ↦ c Re X`. -/
theorem mfderiv_one_of_forall_eq_mul_logNorm {f : ℂˣ → ℝ} {c : ℝ}
    (hf : ∀ x, f x = c * logNorm x) (X : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f 1 X = c * X.re := by
  have h : f = c • (logNorm : ℂˣ → ℝ) :=
    funext fun x => by rw [hf, Pi.smul_apply, smul_eq_mul]
  rw [h, ((logNorm.mdifferentiable 1).hasMFDerivAt.const_smul c).mfderiv]
  have hX := mfderiv_logNorm 1 X
  rw [Units.val_one, div_one] at hX
  rw [← hX]
  rfl

/-- The function `η(z) = log |z| • (1 ⊗ i - i ⊗ 1)` on `ℂˣ` with values in `ℂ ⊗ ℂ`. -/
def logTensor (z : ℂˣ) : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ :=
  logNorm z • logBialgebra.cobracket (1 : ℂ)

theorem dualDistrib_logTensor (α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ)) (z : ℂˣ) :
    TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (logTensor z) =
      (α (1 : ℂ) * β Complex.I - α Complex.I * β (1 : ℂ)) * logNorm z := by
  rw [logTensor, map_smul, dualDistrib_logBialgebra_cobracket α β (1 : ℂ), Complex.one_re,
    one_mul, smul_eq_mul, mul_comm]

/-- The coefficient functions of `η(z) = log |z| • (1 ⊗ i - i ⊗ 1)` are smooth. -/
theorem contMDiff_dualDistrib_logTensor (α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ)) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      fun z => TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (logTensor z) := by
  have h : (fun z => TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (logTensor z)) =
      fun z : ℂˣ => (α (1 : ℂ) * β Complex.I - α Complex.I * β (1 : ℂ)) * logNorm z :=
    funext (dualDistrib_logTensor α β)
  rw [h]
  exact contMDiff_const.mul logNorm.contMDiff

/-- The bracket `log |z| (D₁ φ · D_i ψ - D_i φ · D₁ ψ)` is given by
`η(z) = log |z| • (1 ⊗ i - i ⊗ 1)` in the right-invariant trivialisation of `ℂˣ`. -/
theorem logPoisson_bracket_eq_dualDistrib_logTensor {φ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯} {z : ℂˣ}
    {α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ)}
    (hα : ∀ v, α v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => a * z) 1 v))
    (hβ : ∀ v, β v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ψ z
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => a * z) 1 v)) :
    logPoisson.bracket φ ψ z = TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (logTensor z) := by
  rw [logPoisson, weightedPoisson_bracket_apply, dualDistrib_logTensor,
    apply_eq_invariantDerivation hα 1, apply_eq_invariantDerivation hα Complex.I,
    apply_eq_invariantDerivation hβ 1, apply_eq_invariantDerivation hβ Complex.I, mul_comm]

/-- The bracket `D₁ φ · D_i ψ - D_i φ · D₁ ψ` with constant coefficient is given by the constant
function `1 ⊗ i - i ⊗ 1` in the right-invariant trivialisation of `ℂˣ`. -/
theorem constPoisson_bracket_eq_dualDistrib {φ ψ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯} {z : ℂˣ}
    {α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ)}
    (hα : ∀ v, α v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => a * z) 1 v))
    (hβ : ∀ v, β v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ψ z
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => a * z) 1 v)) :
    constPoisson.bracket φ ψ z =
      TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (logBialgebra.cobracket (1 : ℂ)) := by
  rw [constPoisson, weightedPoisson_bracket_apply, dualDistrib_logBialgebra_cobracket α β (1 : ℂ),
    apply_eq_invariantDerivation hα 1, apply_eq_invariantDerivation hα Complex.I,
    apply_eq_invariantDerivation hβ 1, apply_eq_invariantDerivation hβ Complex.I, Complex.one_re,
    ContMDiffMap.coe_one, Pi.one_apply]

/-- The derivative of `η(z) = log |z| • (1 ⊗ i - i ⊗ 1)` at the identity of `ℂˣ` is the
cocommutator `X ↦ Re X • (1 ⊗ i - i ⊗ 1)`. -/
theorem mfderiv_dualDistrib_logTensor_one (α β : Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ))
    (X : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (logTensor z)) 1 X =
      TensorProduct.dualDistrib ℝ _ _ (α ⊗ₜ β) (logBialgebra.cobracket X) := by
  rw [dualDistrib_logBialgebra_cobracket, mul_comm]
  exact mfderiv_one_of_forall_eq_mul_logNorm (dualDistrib_logTensor α β) X

end LieGroup.UnitsComplex
