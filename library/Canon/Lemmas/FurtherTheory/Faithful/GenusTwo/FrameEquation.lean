/-
The derivatives of homogeneous coordinates of the moduli space in Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameContact
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameField
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameSymbol
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameDeformation
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Global
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Operator

/-!
# The derivatives of homogeneous coordinates in Teichmüller space

Homogeneous coordinates of the moduli space for the points of Teichmüller space, in which the twists
act by constant matrices, change with the complex structure by the tensor of its variation, applied
to the connection, up to multiples of the coordinates.

## Main results

* `FurtherTheory.Faithful.IsHitchinFrame.exists_frameVelocity_eq`
-/

open FlatConnection Matrix QuantumRep.SUn Disproofs Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

/-- The covectors of sums of vectors. -/
theorem IsFrameCovector.add {Z : Q.Total → Fin m → ℂ} {p : IrrTotal Q}
    {J : EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n))}
    {X X' : EuclideanSpace ℝ (Fin (moduliDim g n))} {β β' : Fin m → ℂ}
    (hβ : IsFrameCovector Q Z p J X β) (hβ' : IsFrameCovector Q Z p J X' β') :
    IsFrameCovector Q Z p J (X + X') (β + β') := by
  have h : ∀ X Y, Q.curvatureForm (Q.projIrr p) X Y = curvatureMap Q (Q.projIrr p) X Y :=
    fun _ _ => rfl
  refine ⟨by rw [add_dotProduct, hβ.apply_self, hβ'.apply_self, add_zero], fun v => ?_⟩
  simp only [add_dotProduct, hβ.apply_mfderiv, hβ'.apply_mfderiv, h, map_add, _root_.add_apply]
  push_cast
  ring

/-- Products of smooth sections are smooth, the levels adding up. -/
theorem mul_mem_smoothSections {k l : ℕ+} {s s' : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)
    (hs' : s' ∈ Q.smoothSections l) : s * s' ∈ Q.smoothSections (k + l) := by
  refine ⟨contDiff_mul.contMDiff.comp (hs.1.prodMk_space hs'.1), fun c p q h => ?_⟩
  rw [PNat.add_coe, pow_add, Pi.mul_apply, Pi.mul_apply, ← hs.2 c p q h, ← hs'.2 c p q h]
  ring

/-- The rule of Leibniz for products of smooth sections. -/
theorem cov_mul {k l : ℕ+} {s s' : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)
    (hs' : s' ∈ Q.smoothSections l) (p : IrrTotal Q)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov (k + l) (s * s') p v = Q.cov k s p v * s' p + s p * Q.cov l s' p v := by
  simp only [QuantumModuli.cov, PNat.add_coe]
  exact covDeriv_mul Q.θ k l (hs.1.mdifferentiable (by simp) p)
    (hs'.1.mdifferentiable (by simp) p) v

/-- The velocity of the coordinates without the part that is given by the connection. -/
def frameError (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ)
    (q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ)
    (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) (p : IrrTotal Q) : Fin m → ℂ :=
  frameVelocity Z y i p - evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p

namespace IsHitchinFrame

variable (hF : IsHitchinFrame Q C W Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W)
  (hm : moduliDim g n + 2 = 2 * m)
include hF hy hm

/-- The operators on the coordinates. -/
theorem frameOperator_frame (i : Fin N) (a : Fin m) :
    frameOperator Z q (1 : ℕ+) 0 y i (fun p : IrrTotal Q => Z y p.1 a) =
      fun p => frameVelocity Z y i p a := funext fun p => by
  rw [hF.frameOperator_eval hy hm 0 i (k := 1) (MvPolynomial.isHomogeneous_X ℂ a)
    (fun p => (MvPolynomial.eval_X a).symm)]
  simp [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]

/-- The velocity of the coordinates is a smooth section. -/
theorem frameVelocity_mem (i : Fin N) (a : Fin m) :
    (fun p : IrrTotal Q => frameVelocity Z y i p a) ∈ Q.smoothSections 1 := by
  rw [← hF.frameOperator_frame hy hm]
  exact hF.frameOperator_mem hy hm 0 i (hF.mem_verlindeFibre y hy a).1

/-- The velocity of the coordinates satisfies the derivative of the equation for holomorphic
sections. -/
theorem satisfiesDeformationEquation_frameVelocity
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) (i : Fin N)
    (p : IrrTotal Q) (a : Fin m) : SatisfiesDeformationEquation (Q.dproj p)
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
      (coordVariation Q C y i (Q.projIrr p)) (Q.cov 1 (fun p : IrrTotal Q => Z y p.1 a) p)
      (Q.cov 1 (fun p => frameVelocity Z y i p a) p) := by
  have h1 := hF.holdsWhereLocally_frameOperator hy hm hD 0 i (k := 1) _
    (hF.mem_verlindeFibre y hy a).1 Set.univ isOpen_univ
    (fun p _ => (hF.mem_verlindeFibre y hy a).2.1 p) p (Set.mem_univ p)
  beta_reduce at h1
  rwa [hF.frameOperator_frame hy hm] at h1

omit hm in
/-- The derivatives of the coordinates, with the values of a covector that vanishes at the
coordinates. -/
theorem dotProduct_rawDeriv_rotated {p : IrrTotal Q} {δ : Fin m → ℂ} (hδ : δ ⬝ᵥ Z y p.1 = 0)
    {v v' : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (h : Q.dproj p v' = Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)
      (Q.dproj p v)) :
    δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v' =
      Complex.I * δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v := by
  have h1 := congrArg (fun ζ => δ ⬝ᵥ ζ) (hF.rawDeriv_frame_eq hy h)
  simpa [dotProduct_add, dotProduct_smul, hδ] using h1

omit hm in
/-- Every covector that vanishes at the coordinates is the derivative of a function on the moduli
space. -/
theorem exists_isFrameCovector {p : IrrTotal Q} {δ : Fin m → ℂ} (hδ : δ ⬝ᵥ Z y p.1 = 0) :
    ∃ X, IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)) X δ := by
  obtain ⟨D, hD, hDp⟩ := exists_dprojL Q p
  obtain ⟨R, hR⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hD)
  have hR' : ∀ X, D (R X) = X := fun X => LinearMap.congr_fun hR X
  let L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun v => 2 * (δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v).re
      map_add' := fun v w => by rw [map_add, dotProduct_add, Complex.add_re, mul_add]
      map_smul' := fun t v => by
        rw [map_smul, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]
        exact mul_left_comm _ _ _ }
  obtain ⟨X, hX⟩ := exists_curvatureForm_eq Q (C.isTeichmullerPoint_lift y) (Q.projIrr p) (L ∘ₗ R)
  have hL : ∀ v X, Q.dproj p v = X → L (R X) = L v := by
    rintro v _ rfl
    have h1 : Q.dproj p (R (Q.dproj p v) - v) = 0 := by
      rw [hDp, map_sub, hR', hDp, sub_self]
    have h2 := hF.dotProduct_rawDeriv_rotated hy hδ (v := R (Q.dproj p v) - v)
      (v' := R (Q.dproj p v) - v) (by
        rw [h1]
        exact (map_zero (Q.J (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))).symm)
    have h3 : (1 - Complex.I) * δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p (R (Q.dproj p v) - v) = 0 := by
      linear_combination h2
    have h4 := (mul_eq_zero.1 h3).resolve_left fun h => by simpa using congrArg Complex.im h
    refine sub_eq_zero.1 ?_
    rw [← map_sub]
    change 2 * (δ ⬝ᵥ _).re = 0
    rw [h4, Complex.zero_re, mul_zero]
  refine ⟨X, hδ, fun v => ?_⟩
  obtain ⟨v', hv'⟩ := hD (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)
    (Q.dproj p v))
  rw [← hDp] at hv'
  have h1 := hF.dotProduct_rawDeriv_rotated hy hδ hv'
  rw [hX, hX, LinearMap.comp_apply, LinearMap.comp_apply, hL v _ rfl, hL v' _ hv']
  change δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v =
    (((2 * (δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v).re : ℝ) : ℂ) -
      Complex.I * (2 * (δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v').re : ℝ)) / 2
  rw [h1, Complex.I_mul_re]
  push_cast
  linear_combination -Complex.re_add_im (δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
    (fun p : IrrTotal Q => Z y p.1) p v)

/-- The part of type `(0, 1)` of the derivative of the covector of the connection is given by the
curvature. -/
theorem isFrameCovector_formDbar {p : IrrTotal Q}
    {v v' : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (h : Q.dproj p v' = Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)
      (Q.dproj p v)) :
    IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)) (Q.dproj p v)
      (formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) p v v') := by
  obtain ⟨h1, h2⟩ := formDbar_dotProduct Q.contMDiff_θ (hF.contMDiff_frame hy)
    (hF.isContactFrameAt hy hm) Q.curvature (hF.rawDeriv_frame_eq hy h)
  refine ⟨h1, fun w => (h2 w).trans ?_⟩
  change Real.pi * ((Q.form (Q.projIrr p) (Q.dproj p v) (Q.dproj p w) : ℂ) +
    Complex.I * Q.form (Q.projIrr p) (Q.dproj p v') (Q.dproj p w)) =
      (((2 * Real.pi * Q.form (Q.projIrr p) (Q.dproj p v) (Q.dproj p w) : ℝ) : ℂ) -
        Complex.I * (2 * Real.pi * Q.form (Q.projIrr p) (Q.dproj p v) (Q.complexStructure (C.lift y)
          (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p w)) : ℝ)) / 2
  rw [h, form_complexStructure_comm, form_swap _ (Q.complexStructure _ _ _ (Q.dproj p w))]
  push_cast
  ring

omit hm in
/-- The tensor of the variation of the complex structure as a bilinear form. -/
theorem sum_tensor_mul
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) (i : Fin N)
    {p : IrrTotal Q} {X X' : EuclideanSpace ℝ (Fin (moduliDim g n))} {β β' : Fin m → ℂ}
    (hβ : IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)) X β)
    (hβ' : IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)) X' β') :
    β ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β' = hitchinTensor (Q.curvatureForm (Q.projIrr p))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
        (coordVariation Q C y i (Q.projIrr p)) X X' / 2 := by
  obtain ⟨B, hB⟩ := exists_bilinear_hitchinTensor
    (isLinearMap_complexStructure (Q := Q) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
    (isLinearMap_coordVariation hD y i (Q.projIrr p)) (η := curvatureMap Q (Q.projIrr p))
  have hs : B X' X = B X X' := by
    have h1 := form_coordVariation_comm hD y i (Q.projIrr p) X' X
    have h2 := form_coordVariation_complexStructure_comm hD y i (Q.projIrr p) X' X
    rw [hB, hB]
    change (((2 * Real.pi * Q.form _ _ _ : ℝ) : ℂ) +
      Complex.I * (2 * Real.pi * Q.form _ _ _ : ℝ)) / 2 = _
    rw [h1, h2]
    rfl
  have key : ∀ X β, IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)) X β →
        β ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β = B X X / 2 := fun X β hβ => by
    rw [hB]
    refine Eq.trans ?_ (hF.sum_tensor y hy i p X β hβ)
    simp only [dotProduct, mulVec, Finset.mul_sum, evalMatrix, Matrix.of_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hsymm : β' ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β =
      β ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β' := by
    have h1 : (evalMatrix (q y i) (Z y p.1))ᵀ = evalMatrix (q y i) (Z y p.1) :=
      Matrix.ext fun a b => congrArg (MvPolynomial.eval (Z y p.1)) (hF.tensor_symm y hy i b a)
    rw [dotProduct_comm, dotProduct_mulVec β, ← mulVec_transpose, h1]
  have h1 := key _ _ (hβ.add hβ')
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, key X β hβ, key X' β' hβ', hsymm,
    map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hs] at h1
  refine Eq.trans ?_ (congrArg (· / 2) (hB X X'))
  linear_combination h1 / 2

omit hm in
/-- The derivative of the coordinates along the variation of the complex structure is given by its
tensor. -/
theorem dotProduct_rawDeriv_variation
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) (i : Fin N)
    {p : IrrTotal Q} {X : EuclideanSpace ℝ (Fin (moduliDim g n))} {β δ : Fin m → ℂ}
    (hβ : IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)) X β)
    (hδ : δ ⬝ᵥ Z y p.1 = 0) {v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (hv : Q.dproj p v = coordVariation Q C y i (Q.projIrr p) X) :
    δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v =
      -(2 * (δ ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β)) := by
  obtain ⟨Y, hY⟩ := hF.exists_isFrameCovector hy hδ
  rw [hF.sum_tensor_mul hy hD i hY hβ]
  refine (hY.apply_mfderiv v).trans ?_
  have h1 := form_coordVariation_comm hD y i (Q.projIrr p) Y X
  have h2 := form_coordVariation_complexStructure_comm hD y i (Q.projIrr p) Y X
  have h3 := form_swap (Q := Q) (Q.projIrr p) Y (coordVariation Q C y i (Q.projIrr p) X)
  have h4 : Q.form (Q.projIrr p) Y (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)
      (Q.projIrr p) (coordVariation Q C y i (Q.projIrr p) X)) =
      Q.form (Q.projIrr p) (coordVariation Q C y i (Q.projIrr p) X)
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) Y) := by
    rw [form_swap, form_complexStructure_comm, form_swap, neg_neg]
  rw [hv, hitchinTensor]
  change (((2 * Real.pi * Q.form _ _ _ : ℝ) : ℂ) -
      Complex.I * (2 * Real.pi * Q.form _ _ _ : ℝ)) / 2 =
    -(2 * ((((2 * Real.pi * Q.form _ _ _ : ℝ) : ℂ) +
      Complex.I * (2 * Real.pi * Q.form _ _ _ : ℝ)) / 2 / 2))
  rw [h1, h2, h3, h4]
  push_cast
  ring

omit hm in
/-- The coefficients of the tensor at the coordinates are holomorphic sections. -/
theorem eval_tensor_mem (i : Fin N) (a e : Fin m) :
    (fun p : IrrTotal Q => MvPolynomial.eval (Z y p.1) (q y i a e)) ∈
      Q.verlindeFibre 2 (C.lift y) (C.isTeichmullerPoint_lift y) := by
  have h1 := aeval_mem_verlindeFibre (k := 2) (hF.mem_verlindeFibre y hy)
    (hF.isHomogeneous_tensor y hy i a e)
  rwa [funext (aeval_function_apply _ _)] at h1

/-- A section of the square of the line bundle times the covector is a section of the line
bundle. -/
theorem mul_frameCovector_mem {f : IrrTotal Q → ℂ} (hf : f ∈ Q.smoothSections 2) (e : Fin m) :
    (fun p => f p * frameCovector Z y p e) ∈ Q.smoothSections 1 := by
  refine ⟨contDiff_mul.contMDiff.comp (hf.1.prodMk_space
    (contMDiff_pi_space.1 (hF.contMDiff_frameCovector hy hm) e)), fun c p p' h => ?_⟩
  beta_reduce
  rw [hF.frameCovector_smul hy hm h, ← hf.2 c p p' h, Pi.smul_apply, smul_eq_mul, PNat.one_coe,
    pow_one, show ((2 : ℕ+) : ℕ) = 2 from rfl]
  ring

/-- The part of type `(0, 1)` of the derivative of a section of the square of the line bundle times
the covector. -/
theorem cov_mul_frameCovector {f : IrrTotal Q → ℂ} (hf : f ∈ Q.smoothSections 2) (p : IrrTotal Q)
    (e : Fin m) (v v' : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov 1 (fun p => f p * frameCovector Z y p e) p v' -
        Complex.I * Q.cov 1 (fun p => f p * frameCovector Z y p e) p v =
      (Q.cov 2 f p v' - Complex.I * Q.cov 2 f p v) * frameCovector Z y p e +
        2 * f p * formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) p v v' e := by
  have hb := (hF.contMDiff_frameCovector hy hm).mdifferentiable (by simp) p
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) e).hasMFDerivAt
    (x := frameCovector Z y p)).comp p hb.hasMFDerivAt
  have h2 := ((hf.1.mdifferentiable (by simp) p).hasMFDerivAt.mul h1).mfderiv
  have h3 : ∀ v, Q.cov 1 (fun p => f p * frameCovector Z y p e) p v =
      Q.cov 2 f p v * frameCovector Z y p e + f p * (rawDeriv (𝓡 (moduliDim g n + 1))
        𝓘(ℝ, Fin m → ℂ) (frameCovector Z y) p v - ((Q.θ p v : ℝ) * Complex.I : ℂ) •
          frameCovector Z y p) e := fun v => by
    have h4 : (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
        (fun p => f p * frameCovector Z y p e) p v) : ℂ) =
          f p * rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (frameCovector Z y) p v e +
            frameCovector Z y p e * (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f p v) : ℂ) :=
      congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v) h2
    rw [QuantumModuli.cov, covDeriv, h4, QuantumModuli.cov, covDeriv, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, PNat.one_coe, show ((2 : ℕ+) : ℕ) = 2 from rfl]
    push_cast
    ring
  have h4 : formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) p v v' e =
      2⁻¹ * ((rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (frameCovector Z y) p v' -
        ((Q.θ p v' : ℝ) * Complex.I : ℂ) • frameCovector Z y p) e - Complex.I *
          (rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (frameCovector Z y) p v -
            ((Q.θ p v : ℝ) * Complex.I : ℂ) • frameCovector Z y p) e) := rfl
  rw [h3, h3, h4]
  ring

omit hF hy hm in
/-- The difference of the velocity and its part given by the connection. -/
theorem frameError_apply (i : Fin N) (a : Fin m) : (fun p : IrrTotal Q => frameError Z q y i p a) =
    (fun p => frameVelocity Z y i p a) - ∑ e, (1 : ℂ) • fun p : IrrTotal Q =>
      MvPolynomial.eval (Z y p.1) (q y i a e) * frameCovector Z y p e := funext fun p => by
  simp [frameError, mulVec, dotProduct, evalMatrix]

theorem frameError_mem (i : Fin N) (a : Fin m) :
    (fun p : IrrTotal Q => frameError Z q y i p a) ∈ Q.smoothSections 1 := by
  rw [frameError_apply]
  exact sub_mem (hF.frameVelocity_mem hy hm i a) (Submodule.sum_mem _ fun e _ =>
    Submodule.smul_mem _ _ (hF.mul_frameCovector_mem hy hm (hF.eval_tensor_mem hy i a e).1 e))

/-- The part of type `(0, 1)` of the derivative of the difference. -/
theorem cov_frameError
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) (i : Fin N)
    {p : IrrTotal Q} {v v' w : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (h : Q.dproj p v' = Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)
      (Q.dproj p v)) (hw : Q.dproj p w = coordVariation Q C y i (Q.projIrr p) (Q.dproj p v))
    (a : Fin m) : Q.cov 1 (fun p => frameError Z q y i p a) p v' -
      Complex.I * Q.cov 1 (fun p => frameError Z q y i p a) p v =
        -Q.cov 1 (fun p : IrrTotal Q => Z y p.1 a) p w -
          2 * (evalMatrix (q y i) (Z y p.1) *ᵥ
            formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) p v v') a := by
  have h1 := hF.satisfiesDeformationEquation_frameVelocity hy hm hD i p a v v' w h hw
  have h2 := fun e => hF.mul_frameCovector_mem hy hm (hF.eval_tensor_mem hy i a e).1 e
  have h3 : ∀ e, Q.cov 1 (fun p : IrrTotal Q =>
      MvPolynomial.eval (Z y p.1) (q y i a e) * frameCovector Z y p e) p v' -
        Complex.I * Q.cov 1 (fun p : IrrTotal Q =>
          MvPolynomial.eval (Z y p.1) (q y i a e) * frameCovector Z y p e) p v =
      2 * MvPolynomial.eval (Z y p.1) (q y i a e) *
        formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) p v v' e := fun e => by
    have h4 : Q.cov 2 (fun p : IrrTotal Q => MvPolynomial.eval (Z y p.1) (q y i a e)) p v' =
        Complex.I * Q.cov 2 (fun p : IrrTotal Q => MvPolynomial.eval (Z y p.1) (q y i a e)) p v :=
      (hF.eval_tensor_mem hy i a e).2.1 p v v' h
    rw [hF.cov_mul_frameCovector hy hm (hF.eval_tensor_mem hy i a e).1, h4, sub_self, zero_mul,
      zero_add]
  have h4 : ∀ v, Q.cov 1 (fun p => frameError Z q y i p a) p v =
      Q.cov 1 (fun p => frameVelocity Z y i p a) p v - ∑ e, Q.cov 1 (fun p : IrrTotal Q =>
        MvPolynomial.eval (Z y p.1) (q y i a e) * frameCovector Z y p e) p v := fun v => by
    rw [frameError_apply, cov_sub (hF.frameVelocity_mem hy hm i a) (Submodule.sum_mem _ fun e _ =>
      Submodule.smul_mem _ _ (h2 e)), cov_sum 1 _ _ h2]
    simp only [one_mul]
  have h5 : 2 * (evalMatrix (q y i) (Z y p.1) *ᵥ
      formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) p v v') a =
    ∑ e, Q.cov 1 (fun p : IrrTotal Q =>
        MvPolynomial.eval (Z y p.1) (q y i a e) * frameCovector Z y p e) p v' -
      Complex.I * ∑ e, Q.cov 1 (fun p : IrrTotal Q =>
        MvPolynomial.eval (Z y p.1) (q y i a e) * frameCovector Z y p e) p v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => ((mul_assoc _ _ _).symm.trans (h3 e).symm)
  rw [h4, h4, h5]
  linear_combination h1

/-- The part of type `(0, 1)` of the derivative of the difference is a multiple of the
coordinates. -/
theorem sum_cov_frameError
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) (i : Fin N)
    {p : IrrTotal Q} {v v' : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (h : Q.dproj p v' = Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)
      (Q.dproj p v)) {δ : Fin m → ℂ} (hδ : δ ⬝ᵥ Z y p.1 = 0) :
    ∑ a, δ a * (Q.cov 1 (fun p => frameError Z q y i p a) p v' -
      Complex.I * Q.cov 1 (fun p => frameError Z q y i p a) p v) = 0 := by
  obtain ⟨D, hD', hDp⟩ := exists_dprojL Q p
  obtain ⟨w, hw⟩ := hD' (coordVariation Q C y i (Q.projIrr p) (Q.dproj p v))
  rw [← hDp] at hw
  have h1 := hF.dotProduct_rawDeriv_variation hy hD i (hF.isFrameCovector_formDbar hy hm h) hδ hw
  have h2 := congrArg (δ ⬝ᵥ ·)
    (cov_pi (Q := Q) ((hF.contMDiff_frame hy).mdifferentiable (by simp) p) w)
  beta_reduce at h2
  rw [dotProduct_add, dotProduct_smul, hδ, smul_zero, add_zero, h1] at h2
  have h3 : ∑ a, δ a * (Q.cov 1 (fun p => frameError Z q y i p a) p v' -
      Complex.I * Q.cov 1 (fun p => frameError Z q y i p a) p v) =
      -(δ ⬝ᵥ fun a => Q.cov 1 (fun p : IrrTotal Q => Z y p.1 a) p w) -
        2 * (δ ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ
          formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) p v v') := by
    rw [dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [hF.cov_frameError hy hm hD i h hw]; ring
  rw [h3, h2]
  ring

theorem wedge_frameError_mem (i : Fin N) (a e : Fin m) : (fun p : IrrTotal Q =>
    Z y p.1 a * frameError Z q y i p e - Z y p.1 e * frameError Z q y i p a) ∈
      Q.smoothSections 2 := by
  have h := sub_mem
    (mul_mem_smoothSections (hF.mem_verlindeFibre y hy a).1 (hF.frameError_mem hy hm i e))
    (mul_mem_smoothSections (hF.mem_verlindeFibre y hy e).1 (hF.frameError_mem hy hm i a))
  exact h

/-- **The velocity of the coordinates**: up to multiples of the coordinates it differs from the part
given by the connection by a holomorphic vector field. -/
theorem isHolomorphicAt_wedge_frameError
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) (i : Fin N)
    (a e : Fin m) (p : IrrTotal Q) :
    Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) 2 (fun p : IrrTotal Q =>
      Z y p.1 a * frameError Z q y i p e - Z y p.1 e * frameError Z q y i p a) p := by
  intro v v' h
  have h1 := fun a => (hF.mem_verlindeFibre y hy a).1
  have h2 := fun a => hF.frameError_mem hy hm i a
  have h3 : ∀ v, Q.cov 2 (fun p : IrrTotal Q =>
      Z y p.1 a * frameError Z q y i p e - Z y p.1 e * frameError Z q y i p a) p v =
      Q.cov 1 (fun p : IrrTotal Q => Z y p.1 a) p v * frameError Z q y i p e +
        Z y p.1 a * Q.cov 1 (fun p => frameError Z q y i p e) p v -
      (Q.cov 1 (fun p : IrrTotal Q => Z y p.1 e) p v * frameError Z q y i p a +
        Z y p.1 e * Q.cov 1 (fun p => frameError Z q y i p a) p v) := fun v => by
    have h4 := cov_sub (mul_mem_smoothSections (h1 a) (h2 e))
      (mul_mem_smoothSections (h1 e) (h2 a)) p v
    rwa [cov_mul (h1 a) (h2 e), cov_mul (h1 e) (h2 a)] at h4
  have h4 : ∀ a, Q.cov 1 (fun p : IrrTotal Q => Z y p.1 a) p v' =
      Complex.I * Q.cov 1 (fun p : IrrTotal Q => Z y p.1 a) p v := fun a =>
    (hF.mem_verlindeFibre y hy a).2.1 p v v' h
  have h5 := hF.sum_cov_frameError hy hm hD i h
    (δ := Pi.single e (Z y p.1 a) - Pi.single a (Z y p.1 e)) (by
      rw [sub_dotProduct, single_dotProduct, single_dotProduct, mul_comm, sub_self])
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h5
  change Q.cov 2 _ p v' = Complex.I * Q.cov 2 _ p v
  rw [h3, h3, h4, h4]
  linear_combination h5

/-- The twists act on the difference as on the coordinates. -/
theorem frameError_mulVec {χ : Fin g × Fin 2 → ZMod n}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ y ∈ W, ∀ p, Z y (Ψ.toHomeomorph p) = A *ᵥ Z y p) {i : Fin N}
    (hq : ∀ a b z, MvPolynomial.eval (A *ᵥ z) (q y i a b) =
      ∑ a', ∑ b', A a a' * A b b' * MvPolynomial.eval z (q y i a' b')) (p : IrrTotal Q) :
    frameError Z q y i (Ψ.restrict p) = A *ᵥ frameError Z q y i p := by
  have hA' : ∀ y ∈ W, Z y (Ψ.restrict p).1 = A *ᵥ Z y p.1 := fun y hy => by
    rw [Ψ.restrict_apply, hA y hy]
  have h1 : evalMatrix (q y i) (A *ᵥ Z y p.1) = A * evalMatrix (q y i) (Z y p.1) * Aᵀ := by
    ext a b
    rw [evalMatrix, Matrix.of_apply, hq, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply, evalMatrix,
      Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [frameError, frameError, hF.frameVelocity_mulVec hy hA', hA' y hy, h1, mulVec_sub,
    ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, hF.frameCovector_vecMul hy hm Ψ (hA y hy)]

end IsHitchinFrame

/-- **The velocity of homogeneous coordinates** of the moduli space in Teichmüller space is given by
the tensor of the variation of the complex structure, up to multiples of the coordinates. -/
theorem IsHitchinFrame.exists_frameVelocity_eq {Q : QuantumModuli 2 2 0} [Nonempty (IrrTotal Q)]
    {C : TeichmullerCoordinates 2 N} {W : Set (EuclideanSpace ℝ (Fin N))}
    {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
    {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}
    (hF : IsHitchinFrame Q C W Z q)
    (hΨ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, Nonempty (Q.BundleLift (QuantumModuli.IsTwist χ)))
    (hD : ∀ (m : irreducibleModuli 2 2 0) (X : EuclideanSpace ℝ (Fin (moduliDim 2 2))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W)
    {F : ProjectiveFrame Q (C.lift y) (C.isTeichmullerPoint_lift y) 4} (hFZ : F.toFun = Z y)
    (i : Fin N) (p : IrrTotal Q) : ∃ μ : ℂ, frameVelocity Z y i p =
      evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p + μ • Z y p.1 := by
  have hm : moduliDim 2 2 + 2 = 2 * 4 := rfl
  choose A hA hAq using fun χ => hF.exists_twistMatrix χ (hΨ χ).some
  have hAF : ∀ χ p, F.toFun ((hΨ χ).some.toHomeomorph p) = A χ *ᵥ F.toFun p := fun χ p => by
    rw [hFZ, hA χ y hy]
  have hr : F.restrict = fun p : IrrTotal Q => Z y p.1 := funext fun p => congrFun hFZ p.1
  obtain ⟨μ, hμ⟩ := F.exists_eq_smul_of_isHolomorphicAt hm (fun p p' a => F.proj_eq_of_smul hAF)
    (hF.isHomogeneous_tensor y hy i) (ξ := frameVelocity Z y i) (b := frameCovector Z y)
    (η := frameError Z q y i) (hF.hasContinuousExtension y hy i)
    (fun p => by rw [hr]; exact hF.frameCovector_dotProduct_self hy hm p)
    (fun p v => by
      rw [ProjectiveFrame.differential, hr, neg_mul]
      exact hF.frameCovector_dotProduct_rawDeriv hy hm p v)
    (fun p => by rw [hr]; rfl)
    (fun a e => by rw [hr]; exact hF.wedge_frameError_mem hy hm i a e)
    (fun a e p => by rw [hr]; exact hF.isHolomorphicAt_wedge_frameError hy hm hD i a e p)
    (F.isUnit_twistMatrix hAF) (F.span_twistMatrix hAF) (φ := fun χ => (hΨ χ).some.restrict)
    (fun χ p => by rw [hr]; beta_reduce; rw [(hΨ χ).some.restrict_apply, hA χ y hy])
    (fun χ p => hF.frameError_mulVec hy hm (hΨ χ).some (hA χ) (hAq χ y hy i) p) p
  refine ⟨μ, ?_⟩
  rw [hr] at hμ
  exact (sub_eq_iff_eq_add'.1 hμ)

end FurtherTheory.Faithful
