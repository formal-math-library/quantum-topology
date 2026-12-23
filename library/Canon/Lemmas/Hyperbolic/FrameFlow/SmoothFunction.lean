import Canon.Lemmas.Hyperbolic.FrameFlow.Elements
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Smooth functions on a space with an action of `SL(2, ℂ)` and their derivatives

A function `φ` is smooth if `A ↦ φ ((nrm A)⁻¹ • q)` is smooth on the matrices with determinant of
positive real part, where `nrm` scales a matrix to determinant one. Derivatives at the identity
give the Lie algebra action; no manifold structure is needed.
-/

noncomputable section

open Matrix Complex Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff

namespace Hyperbolic.FrameFlow

/-- The matrices whose determinant has positive real part. -/
def posDet : Set (Matrix (Fin 2) (Fin 2) ℂ) := {A | 0 < A.det.re}

lemma isOpen_posDet : IsOpen posDet :=
  isOpen_lt continuous_const (by fun_prop)

lemma coe_mem_posDet (g : G) : (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ posDet := by
  simp [posDet]

lemma one_mem_posDet : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ posDet := by
  simp [posDet]

/-- The scale factor `det⁻¹ᐟ²`, principal branch. -/
def scaleFactor (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := cexp (-(Complex.log A.det) / 2)

/-- A matrix scaled to determinant one (the identity if it is singular). -/
def nrm (A : Matrix (Fin 2) (Fin 2) ℂ) : G :=
  if h : A.det = 0 then (1 : G) else (Subtype.mk (scaleFactor A • A) : _ → G) (by
    rw [det_smul, Fintype.card_fin, scaleFactor, sq, ← Complex.exp_add]
    nth_rw 3 [← Complex.exp_log h]
    rw [← Complex.exp_add]
    simp [← Complex.exp_zero])

lemma coe_nrm {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.det ≠ 0) :
    (nrm A : Matrix (Fin 2) (Fin 2) ℂ) = scaleFactor A • A := by
  exact congrArg Subtype.val (dif_neg h)

lemma det_ne_zero_of_mem_posDet {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A ∈ posDet) : A.det ≠ 0 :=
  fun h0 => by simp [posDet, h0] at h

@[simp] lemma nrm_coe (g : G) : nrm (g : Matrix (Fin 2) (Fin 2) ℂ) = g := by
  apply SpecialLinearGroup.ext
  intro i j
  rw [coe_nrm (det_ne_zero_of_mem_posDet (coe_mem_posDet g))]
  simp [scaleFactor]

@[simp] lemma nrm_one : nrm (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := nrm_coe 1

/-- `nrm` is equivariant for left multiplication by the group. -/
lemma nrm_coe_mul (g : G) {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.det ≠ 0) :
    nrm ((g : Matrix (Fin 2) (Fin 2) ℂ) * A) = g * nrm A := by
  have hd : ((g : Matrix (Fin 2) (Fin 2) ℂ) * A).det = A.det := by simp
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, coe_nrm (hd ▸ h), coe_nrm h, scaleFactor, hd, Matrix.mul_smul, scaleFactor]

/-- `nrm` is equivariant for right multiplication by the group. -/
lemma nrm_mul_coe (g : G) {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.det ≠ 0) :
    nrm (A * (g : Matrix (Fin 2) (Fin 2) ℂ)) = nrm A * g := by
  have hd : (A * (g : Matrix (Fin 2) (Fin 2) ℂ)).det = A.det := by simp
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, coe_nrm (hd ▸ h), coe_nrm h, scaleFactor, hd, Matrix.smul_mul, scaleFactor]

/-- `nrm` is multiplicative on `posDet`. -/
lemma nrm_mul {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ posDet) (hB : B ∈ posDet) :
    nrm (A * B) = nrm A * nrm B := by
  have hA0 := det_ne_zero_of_mem_posDet hA
  have hB0 := det_ne_zero_of_mem_posDet hB
  have hAB : (A * B).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hA0 hB0
  have harg : arg A.det + arg B.det ∈ Set.Ioc (-Real.pi) Real.pi := by
    have a1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hA))
    have a2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hB))
    exact ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
  have hs : scaleFactor (A * B) = scaleFactor A * scaleFactor B := by
    rw [scaleFactor, det_mul, Complex.log_mul hA0 hB0 harg, scaleFactor, scaleFactor,
      ← Complex.exp_add]
    congr 1; ring
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, coe_nrm hA0, coe_nrm hB0, coe_nrm hAB, hs, smul_mul_smul_comm]

lemma contDiffOn_coe_nrm :
    ContDiffOn ℝ ∞ (fun A => (nrm A : Matrix (Fin 2) (Fin 2) ℂ)) posDet := by
  have hd : ContDiff ℝ ∞ fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det := by
    simp only [det_fin_two]; fun_prop
  have hlog : ContDiffOn ℝ ∞ (fun A : Matrix (Fin 2) (Fin 2) ℂ => Complex.log A.det) posDet :=
    fun A hA => by
      have hlC : ContDiffAt ℂ ∞ Complex.log A.det := Complex.contDiffAt_log (.inl hA)
      have hl : ContDiffAt ℝ ∞ Complex.log A.det := hlC.restrict_scalars ℝ
      exact (hl.comp A hd.contDiffAt).contDiffWithinAt
  have hs : ContDiffOn ℝ ∞ (fun A => scaleFactor A • A) posDet := by
    have hexp : ContDiffOn ℝ ∞ scaleFactor posDet :=
      (Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).comp_contDiffOn (hlog.neg.div_const 2)
    exact hexp.smul contDiffOn_id
  exact hs.congr fun A hA => coe_nrm (det_ne_zero_of_mem_posDet hA)

variable {X : Type*} [MulAction G X]

/-- The function `A ↦ φ ((nrm A)⁻¹ • q)` of a matrix. -/
def orbitFun (φ : X → ℝ) (q : X) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  φ ((nrm A)⁻¹ • q)

/-- Smooth functions: those whose orbit functions are smooth. -/
def smoothFunctions (X : Type*) [MulAction G X] : Submodule ℝ (X → ℝ) where
  carrier := {φ | ∀ q, ContDiffOn ℝ ∞ (orbitFun φ q) posDet}
  add_mem' h₁ h₂ q := (h₁ q).add (h₂ q)
  zero_mem' _ := contDiffOn_const
  smul_mem' c _ h q := (h q).const_smul c

lemma mem_smoothFunctions {φ : X → ℝ} :
    φ ∈ smoothFunctions X ↔ ∀ q, ContDiffOn ℝ ∞ (orbitFun φ q) posDet := Iff.rfl

lemma const_mem_smoothFunctions (c : ℝ) : (fun _ : X => c) ∈ smoothFunctions X := fun _ =>
  contDiffOn_const

lemma orbitFun_inv_smul (φ : X → ℝ) (q : X) (g : G) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.det ≠ 0) : orbitFun φ (g⁻¹ • q) A = orbitFun φ q ((g : Matrix (Fin 2) (Fin 2) ℂ) * A) := by
  simp [orbitFun, nrm_coe_mul g hA, smul_smul]

/-- The derivative of a function in the direction of a matrix. -/
def derivFun (X₀ : Matrix (Fin 2) (Fin 2) ℂ) (φ : X → ℝ) : X → ℝ := fun q =>
  fderiv ℝ (orbitFun φ q) 1 X₀

lemma hasFDerivAt_orbitFun {φ : X → ℝ} (hφ : φ ∈ smoothFunctions X) (q : X)
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ posDet) :
    HasFDerivAt (orbitFun φ q) (fderiv ℝ (orbitFun φ q) A) A :=
  (((hφ q).contDiffAt (isOpen_posDet.mem_nhds hA)).differentiableAt (by simp)).hasFDerivAt

/-- Derivatives transported along an orbit. -/
lemma derivFun_smul_nrm {φ : X → ℝ} (hφ : φ ∈ smoothFunctions X) (q : X)
    (X₀ : Matrix (Fin 2) (Fin 2) ℂ) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ posDet) :
    orbitFun (derivFun X₀ φ) q A = fderiv ℝ (orbitFun φ q) A (A * X₀) := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ A)
  have hev : orbitFun φ ((nrm A)⁻¹ • q) =ᶠ[𝓝 (1 : Matrix (Fin 2) (Fin 2) ℂ)]
      orbitFun φ q ∘ L := by
    filter_upwards [isOpen_posDet.mem_nhds one_mem_posDet] with B hB
    simp [orbitFun, L, nrm_mul hA hB, smul_smul]
  have hd : HasFDerivAt (orbitFun φ q ∘ L) ((fderiv ℝ (orbitFun φ q) A).comp L) 1 := by
    have hL : L 1 = A := mul_one A
    have h := (hasFDerivAt_orbitFun hφ q (hL.symm ▸ hA : L 1 ∈ posDet)).comp 1 L.hasFDerivAt
    rwa [hL] at h
  rw [orbitFun, derivFun, hev.fderiv_eq, hd.fderiv]
  rfl

lemma derivFun_mem_smoothFunctions (X₀ : Matrix (Fin 2) (Fin 2) ℂ) {φ : X → ℝ}
    (hφ : φ ∈ smoothFunctions X) : derivFun X₀ φ ∈ smoothFunctions X := fun q => by
  let R : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ X₀)
  refine (ContDiffOn.clm_apply ((hφ q).fderiv_of_isOpen isOpen_posDet (m := ∞) (by simp))
    R.contDiff.contDiffOn).congr fun A hA => ?_
  exact derivFun_smul_nrm hφ q X₀ hA

/-- Translation of functions. -/
def translateFun (g : G) (φ : X → ℝ) : X → ℝ := fun q => φ (g⁻¹ • q)

lemma orbitFun_translateFun (g : G) (φ : X → ℝ) (q : X) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.det ≠ 0) :
    orbitFun (translateFun g φ) q A = orbitFun φ q (A * (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
  simp [orbitFun, translateFun, nrm_mul_coe g hA, smul_smul]

lemma translateFun_mem_smoothFunctions (g : G) {φ : X → ℝ} (hφ : φ ∈ smoothFunctions X) :
    translateFun g φ ∈ smoothFunctions X := fun q => by
  let R : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ (g : Matrix (Fin 2) (Fin 2) ℂ))
  refine ((hφ q).comp R.contDiff.contDiffOn fun A hA => ?_).congr fun A hA => ?_
  · show 0 < (A * (g : Matrix (Fin 2) (Fin 2) ℂ)).det.re
    simpa [posDet] using! hA
  · exact orbitFun_translateFun g φ q (det_ne_zero_of_mem_posDet hA)

/-- The derivatives are equivariant. -/
lemma derivFun_translateFun (g : G) (X₀ : Matrix (Fin 2) (Fin 2) ℂ) {φ : X → ℝ}
    (hφ : φ ∈ smoothFunctions X) :
    derivFun X₀ (translateFun g φ) = translateFun g (derivFun (conjMat g⁻¹ X₀) φ) := by
  funext q
  let R : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ (g : Matrix (Fin 2) (Fin 2) ℂ))
  have hev : orbitFun (translateFun g φ) q =ᶠ[𝓝 (1 : Matrix (Fin 2) (Fin 2) ℂ)]
      orbitFun φ q ∘ R := by
    filter_upwards [isOpen_posDet.mem_nhds one_mem_posDet] with A hA
    exact orbitFun_translateFun g φ q (det_ne_zero_of_mem_posDet hA)
  have hd : HasFDerivAt (orbitFun φ q ∘ R)
      ((fderiv ℝ (orbitFun φ q) (g : Matrix (Fin 2) (Fin 2) ℂ)).comp R) 1 := by
    have hR : R 1 = (g : Matrix (Fin 2) (Fin 2) ℂ) := one_mul _
    have h := (hasFDerivAt_orbitFun hφ q (hR.symm ▸ coe_mem_posDet g : R 1 ∈ posDet)).comp 1
      R.hasFDerivAt
    rwa [hR] at h
  have h := derivFun_smul_nrm hφ q (conjMat g⁻¹ X₀) (coe_mem_posDet g)
  simp only [orbitFun, nrm_coe] at h
  rw [translateFun, h, derivFun, hev.fderiv_eq, hd.fderiv]
  simp [R, conjMat, ← mul_assoc, mul_adjugate]

/-- The derivatives respect brackets. -/
lemma derivFun_bracket (X₀ Y₀ : Matrix (Fin 2) (Fin 2) ℂ) {φ : X → ℝ}
    (hφ : φ ∈ smoothFunctions X) :
    derivFun X₀ (derivFun Y₀ φ) - derivFun Y₀ (derivFun X₀ φ) =
      derivFun (X₀ * Y₀ - Y₀ * X₀) φ := by
  funext q
  set F := orbitFun φ q
  have h1 : ∀ Z W : Matrix (Fin 2) (Fin 2) ℂ, derivFun Z (derivFun W φ) q =
      fderiv ℝ (fderiv ℝ F) 1 Z W + fderiv ℝ F 1 (Z * W) := fun Z W => by
    let R : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ W)
    have hev : orbitFun (derivFun W φ) q =ᶠ[𝓝 (1 : Matrix (Fin 2) (Fin 2) ℂ)]
        fun A => fderiv ℝ F A (R A) := by
      filter_upwards [isOpen_posDet.mem_nhds one_mem_posDet] with A hA
      exact derivFun_smul_nrm hφ q W hA
    have h2 : DifferentiableAt ℝ (fderiv ℝ F) 1 :=
      (((hφ q).fderiv_of_isOpen isOpen_posDet (m := ∞) (by simp)).contDiffAt
        (isOpen_posDet.mem_nhds one_mem_posDet)).differentiableAt (by simp)
    show fderiv ℝ (orbitFun (derivFun W φ) q) 1 Z = _
    have h3 := (h2.hasFDerivAt.clm_apply R.hasFDerivAt).fderiv
    rw [hev.fderiv_eq]
    refine (congrArg (fun L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ => L Z) h3).trans ?_
    simp [R]
    exact add_comm _ _
  have hsym : IsSymmSndFDerivAt ℝ F 1 :=
    ((hφ q).contDiffAt (isOpen_posDet.mem_nhds one_mem_posDet)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  rw [Pi.sub_apply, h1, h1]
  show _ = fderiv ℝ F 1 (X₀ * Y₀ - Y₀ * X₀)
  erw [hsym X₀ Y₀, add_sub_add_left_eq_sub, map_sub]

/-- The derivative as a linear map on smooth functions, linear in the direction. -/
def derivLin : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] smoothFunctions X →ₗ[ℝ] smoothFunctions X where
  toFun X₀ :=
    { toFun := fun φ => ⟨derivFun X₀ φ, derivFun_mem_smoothFunctions X₀ φ.2⟩
      map_add' := fun φ ψ => Subtype.ext <| funext fun q => by
        have he : orbitFun ((φ : X → ℝ) + (ψ : X → ℝ)) q = orbitFun φ q + orbitFun ψ q := rfl
        show fderiv ℝ (orbitFun ((φ : X → ℝ) + (ψ : X → ℝ)) q) 1 X₀ = _
        rw [he]
        exact congrArg (fun L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ => L X₀)
          ((hasFDerivAt_orbitFun φ.2 q one_mem_posDet).add
            (hasFDerivAt_orbitFun ψ.2 q one_mem_posDet)).fderiv
      map_smul' := fun c φ => Subtype.ext <| funext fun q => by
        have he : orbitFun (c • (φ : X → ℝ)) q = c • orbitFun φ q := rfl
        show fderiv ℝ (orbitFun (c • (φ : X → ℝ)) q) 1 X₀ = _
        rw [he]
        exact congrArg (fun L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ => L X₀)
          ((hasFDerivAt_orbitFun φ.2 q one_mem_posDet).const_smul c).fderiv }
  map_add' X₀ Y₀ := LinearMap.ext fun φ => Subtype.ext <| funext fun q => map_add _ X₀ Y₀
  map_smul' c X₀ := LinearMap.ext fun φ => Subtype.ext <| funext fun q => map_smul _ c X₀

@[simp] lemma coe_derivLin (X₀ : Matrix (Fin 2) (Fin 2) ℂ) (φ : smoothFunctions X) :
    (derivLin X₀ φ : X → ℝ) = derivFun X₀ (φ : X → ℝ) := rfl

end Hyperbolic.FrameFlow
