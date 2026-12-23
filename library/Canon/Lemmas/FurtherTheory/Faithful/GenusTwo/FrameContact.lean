/-
The covector of the connection in homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFrame
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FormCovector
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameClauses

/-!
# The covector of the connection in homogeneous coordinates

In homogeneous coordinates of the moduli space the connection of the prequantum line bundle is given
by a covector, which depends smoothly on the point of Teichmüller space and is moved by the twists
as the coordinates are.

## Main definitions and results

* `FurtherTheory.Faithful.frameCovector`: the covector.
* `FurtherTheory.Faithful.IsHitchinFrame.isContactFrameAt`
* `FurtherTheory.Faithful.IsHitchinFrame.frameCovector_vecMul`: the action of the twists.
-/

open FlatConnection Matrix QuantumRep.SUn Disproofs Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- The covariant derivatives of a family of sections. -/
theorem cov_pi {ζ : IrrTotal Q → Fin m → ℂ} {p : IrrTotal Q}
    (hζ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ζ p)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    (fun a => Q.cov 1 (fun p => ζ p a) p v) =
      rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ζ p v +
        ((Q.θ p v : ℝ) * Complex.I : ℂ) • ζ p := funext fun a => by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) a).hasMFDerivAt
    (x := ζ p)).comp p hζ.hasMFDerivAt
  have h1 : rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ζ p v a =
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun p => ζ p a) p v) : ℂ) :=
    (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v) h.mfderiv).symm
  rw [Pi.add_apply, h1, Pi.smul_apply, smul_eq_mul]
  simp [QuantumModuli.cov, covDeriv]

/-- Where a map that preserves the connection form changes the coordinates by a matrix, it changes
the covector by the transposed inverse matrix. -/
theorem IsContactFrameAt.formCovector_vecMul {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace P] [ChartedSpace F P] {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}
    {f : P → Fin m → ℂ} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) ∞ f)
    (h : ∀ p, IsContactFrameAt θ f p) {φ : P → P} (hφ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ φ)
    (hφθ : PreservesForm 𝓘(ℝ, F) θ φ) {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ p, f (φ p) = A *ᵥ f p) (p : P) :
    formCovector θ f (φ p) ᵥ* A = formCovector θ f p := by
  refine IsContactFrame.eq_contactCovector (h p) ?_ fun v => ?_
  · rw [← dotProduct_mulVec, ← hA]
    exact IsContactFrame.dotProduct_self (h _)
  · have h1 := (hf.mdifferentiable (by simp) (φ p)).hasMFDerivAt.comp p
      (hφ.mdifferentiable (by simp) p).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) (fun p => A *ᵥ f p) p
        (((LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).restrictScalars ℝ).comp
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) f p)) :=
      (((LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).restrictScalars ℝ).hasMFDerivAt
        (x := f p)).comp p (hf.mdifferentiable (by simp) p).hasMFDerivAt
    have h3 : f ∘ φ = fun p => A *ᵥ f p := funext hA
    rw [h3] at h1
    have h4 : A *ᵥ rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) f p v = rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) f (φ p)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) φ p v) :=
      congrArg (fun L : F →L[ℝ] Fin m → ℂ => L v) (h2.mfderiv.symm.trans h1.mfderiv)
    rw [← dotProduct_mulVec, h4]
    exact (IsContactFrame.dotProduct_apply (h _) _).trans
      (congrArg (fun t : ℝ => -((t : ℂ) * Complex.I)) (hφθ p v))

variable {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

/-- The covector of the connection in the coordinates `Z y`. -/
def frameCovector (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ)
    (y : EuclideanSpace ℝ (Fin N)) : IrrTotal Q → Fin m → ℂ :=
  formCovector Q.θ fun p : IrrTotal Q => Z y p.1

namespace IsHitchinFrame

variable (hF : IsHitchinFrame Q C W Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W)
include hF hy

/-- The derivatives of the coordinates are complex linear. -/
theorem rawDeriv_frame_eq {p : IrrTotal Q} {v v' : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (h : Q.dproj p v' = Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)
      (Q.dproj p v)) :
    rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v' +
        ((Q.θ p v' : ℝ) * Complex.I : ℂ) • Z y p.1 =
      Complex.I • (rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v + ((Q.θ p v : ℝ) * Complex.I : ℂ) • Z y p.1) := by
  rw [← cov_pi ((hF.contMDiff_frame hy).mdifferentiable (by simp) p),
    ← cov_pi ((hF.contMDiff_frame hy).mdifferentiable (by simp) p)]
  exact funext fun a => (hF.mem_verlindeFibre y hy a).2.1 p v v' h

variable (hm : moduliDim g n + 2 = 2 * m)
include hm

/-- The coordinates are coordinates of the cone over the circle bundle. -/
theorem isContactFrameAt (p : IrrTotal Q) :
    IsContactFrameAt Q.θ (fun p : IrrTotal Q => Z y p.1) p := by
  refine ⟨exists_equiv_of_injective ((injective_iff_map_eq_zero _).2 fun x hx => ?_) (by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, finrank_fin_fun]
    omega), fun r v => ?_⟩
  · obtain ⟨h1, h2⟩ := hF.eq_zero_of_smul_add hy p x.1 x.2 hx
    exact Prod.ext h1 h2
  · obtain ⟨v', hv'⟩ := (bijective_dproj_θ Q p).2
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p v), -r)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv'
    refine ⟨v', h2, ?_⟩
    have h3 := hF.rawDeriv_frame_eq hy h1
    have h4 : Q.θ p v' = -r := h2
    rw [h4] at h3
    funext a
    have h5 := congrFun h3 a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul] at h5 ⊢
    push_cast at h5
    linear_combination h5 + ((Q.θ p v : ℝ) : ℂ) * Z y p.1 a * Complex.I_sq

/-- The covector has the value one at the coordinates. -/
theorem frameCovector_dotProduct_self (p : IrrTotal Q) : frameCovector Z y p ⬝ᵥ Z y p.1 = 1 :=
  IsContactFrame.dotProduct_self (hF.isContactFrameAt hy hm p)

/-- The connection form in terms of its covector. -/
theorem frameCovector_dotProduct_rawDeriv (p : IrrTotal Q)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    frameCovector Z y p ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
      (fun p : IrrTotal Q => Z y p.1) p v = -((Q.θ p v : ℝ) * Complex.I) :=
  IsContactFrame.dotProduct_apply (hF.isContactFrameAt hy hm p) v

/-- The covector depends smoothly on the point. -/
theorem contMDiff_frameCovector :
    ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ∞ (frameCovector (Q := Q) Z y) :=
  contMDiff_formCovector_of_contMDiff Q.contMDiff_θ (hF.contMDiff_frame hy)
    (hF.isContactFrameAt hy hm)

/-- The covector at points whose coordinates differ by a rotation. -/
theorem frameCovector_smul {c : Circle} {p p' : IrrTotal Q} (h : c • p.1 = p'.1) :
    frameCovector Z y p' = (c : ℂ) • frameCovector Z y p := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  obtain rfl : rotation Q.toPrequantumModuli t p = p' := Subtype.ext h
  have h1 := IsContactFrameAt.formCovector_vecMul (hF.contMDiff_frame hy)
    (hF.isContactFrameAt hy hm) (φ := rotation Q.toPrequantumModuli t)
    (Q.contMDiff_rotation.comp (contMDiff_const.prodMk contMDiff_id)) (Q.θ_invariant t)
    (A := (Circle.exp t : ℂ)⁻¹ • 1) (fun p => ?_) p
  · rw [vecMul_smul, vecMul_one] at h1
    exact (inv_smul_eq_iff₀ (Circle.coe_ne_zero _)).1 h1
  · rw [smul_mulVec, one_mulVec]
    exact ((inv_smul_eq_iff₀ (Circle.coe_ne_zero _)).2 (hF.frame_smul hy rfl)).symm

/-- The twists change the covector by the transposed inverse matrix. -/
theorem frameCovector_vecMul {χ : Fin g × Fin 2 → ZMod n}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ p, Z y (Ψ.toHomeomorph p) = A *ᵥ Z y p) (p : IrrTotal Q) :
    frameCovector Z y (Ψ.restrict p) ᵥ* A = frameCovector Z y p :=
  IsContactFrameAt.formCovector_vecMul (hF.contMDiff_frame hy) (hF.isContactFrameAt hy hm)
    Ψ.contMDiff_restrict Ψ.map_θ (fun p => by rw [Ψ.restrict_apply, hA]) p

end IsHitchinFrame

end FurtherTheory.Faithful
