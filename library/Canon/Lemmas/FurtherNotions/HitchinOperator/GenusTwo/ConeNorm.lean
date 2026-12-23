/-
The norm on the cone over the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameEquation
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeDivergence

/-!
# The norm on the cone over the moduli space

The homogeneous coordinates of the moduli space make the line bundle without its zeros a cone in
`ℂ ^ m`.  The square of the norm is a function on the cone whose Levi form gives the curvature.

## Main definitions and results

* `FurtherNotions.HitchinOperator.coneNorm`: the square of the norm.
-/

open FurtherTheory.Faithful Matrix QuantumRep.SUn Disproofs Topology
open scoped ComplexConjugate ComplexOrder ContDiff Manifold

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

/-- The conjugate of the covector of the connection, as a function on the cone. -/
def coneCovector (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ)
    (y : EuclideanSpace ℝ (Fin N)) (a : Fin m) : (Fin m → ℂ) → ℂ :=
  coneFunction (fun p : IrrTotal Q => Z y p.1) (1 : ℕ+) fun p => conj (frameCovector Z y p a)

/-- The square of the norm, as a function on the cone. -/
def coneNorm (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ) (y : EuclideanSpace ℝ (Fin N))
    (z : Fin m → ℂ) : ℝ :=
  (∑ a, conj (z a) * coneCovector Z y a z).re

variable (hF : IsHitchinFrame Q C W Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W)
  (hm : moduliDim g n + 2 = 2 * m)
include hF hy hm

/-- The conjugate of the covector is a section of the line bundle. -/
theorem conj_frameCovector_mem (a : Fin m) :
    (fun p => conj (frameCovector Z y p a)) ∈ Q.smoothSections 1 := by
  refine ⟨Complex.conjCLE.contDiff.contMDiff.comp
    (contMDiff_pi_space.1 (hF.contMDiff_frameCovector hy hm) a), fun c p p' h => ?_⟩
  beta_reduce
  rw [hF.frameCovector_smul hy hm h, Pi.smul_apply, smul_eq_mul, map_mul, PNat.one_coe, pow_one,
    mul_right_comm, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Circle.norm_coe]
  simp

/-- The values of the covector on the cone. -/
theorem coneCovector_smul (p : IrrTotal Q) {c : ℂ} (hc : c ≠ 0) (a : Fin m) :
    coneCovector Z y a (c • Z y p.1) = c * conj (frameCovector Z y p a) := by
  have h := (hF.isHomogeneousAlong hy (conj_frameCovector_mem hF hy hm a)).coneFunction_apply hc p
  rwa [PNat.one_coe, pow_one] at h

/-- The values of the norm on the cone. -/
theorem coneNorm_smul_frame (p : IrrTotal Q) {c : ℂ} (hc : c ≠ 0) :
    coneNorm Z y (c • Z y p.1) = ‖c‖ ^ 2 := by
  have h1 : ∑ a, conj ((c • Z y p.1) a) * coneCovector Z y a (c • Z y p.1) =
      conj c * c * conj (frameCovector Z y p ⬝ᵥ Z y p.1) := by
    simp only [coneCovector_smul hF hy hm p hc, dotProduct, map_sum, map_mul, Finset.mul_sum,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [coneNorm, h1, hF.frameCovector_dotProduct_self hy hm, map_one, mul_one, mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- The norm is homogeneous. -/
theorem coneNorm_smul {c : ℂ} (hc : c ≠ 0) (z : Fin m → ℂ) :
    coneNorm Z y (c • z) = ‖c‖ ^ 2 * coneNorm Z y z := by
  have h1 : ∀ a, coneCovector Z y a (c • z) = c * coneCovector Z y a z := fun a => by
    have h := (hF.isHomogeneousAlong hy (conj_frameCovector_mem hF hy hm a)).coneFunction_smul_apply
      hc z
    rwa [PNat.one_coe, pow_one] at h
  have h2 : ∑ a, conj ((c • z) a) * coneCovector Z y a (c • z) =
      (‖c‖ ^ 2 : ℝ) * ∑ a, conj (z a) * coneCovector Z y a z := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Finset.mul_sum]
    simp only [h1, Pi.smul_apply, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [coneNorm, h2, Complex.re_ofReal_mul, coneNorm]

/-- The norm is smooth on the cone. -/
theorem contDiffAt_coneNorm (p : IrrTotal Q) {c : ℂ} (hc : c ≠ 0) :
    ContDiffAt ℝ ∞ (coneNorm Z y) (c • Z y p.1) := by
  have h1 : ContDiffAt ℝ ∞ (coneNorm Z y) (Z y p.1) := by
    refine Complex.reCLM.contDiff.contDiffAt.comp (Z y p.1) (ContDiffAt.sum fun a _ =>
      ContDiffAt.mul ?_ (hF.contDiffAt_coneFunction hy hm (conj_frameCovector_mem hF hy hm a) p))
    exact (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ a)).contDiffAt
  have h2 : coneNorm Z y = fun z => ‖c‖ ^ 2 * coneNorm Z y (c⁻¹ • z) := funext fun z => by
    rw [← coneNorm_smul hF hy hm hc, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [h2]
  refine contDiffAt_const.mul (ContDiffAt.comp (c • Z y p.1) (g := coneNorm Z y)
    (f := fun w => c⁻¹ • w) ?_ (contDiffAt_id.const_smul c⁻¹))
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The norm is smooth near the values of the coordinates. -/
theorem eventually_contDiffAt_coneNorm (p : IrrTotal Q) :
    ∀ᶠ z in 𝓝 (Z y p.1), ContDiffAt ℝ ∞ (coneNorm Z y) z :=
  hF.eventually_frame hy hm (.of_forall fun p' _ hc => contDiffAt_coneNorm hF hy hm p' hc)

/-- The derivative of the norm at the values of the coordinates. -/
theorem fderiv_coneNorm_frame (p : IrrTotal Q) (w : Fin m → ℂ) :
    fderiv ℝ (coneNorm Z y) (Z y p.1) w = 2 * (frameCovector Z y p ⬝ᵥ w).re := by
  have hN : DifferentiableAt ℝ (coneNorm Z y) (Z y p.1) :=
    (eventually_contDiffAt_coneNorm hF hy hm p).self_of_nhds.differentiableAt (by simp)
  obtain ⟨r, v, rfl⟩ := hF.exists_eq_smul_add hy hm p w
  have h1 : fderiv ℝ (coneNorm Z y) (Z y p.1) (r • Z y p.1) = 2 * r := by
    have h2 : HasDerivAt (fun t : ℝ => 1 + t * r) r 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const r).const_add 1
    have h0 : (1 : ℝ) + 0 * r = 1 := by simp
    have h3 : HasFDerivAt (coneNorm Z y) (fderiv ℝ (coneNorm Z y) (Z y p.1))
        ((1 + (0 : ℝ) * r) • Z y p.1) := by
      rw [h0, one_smul]
      exact hN.hasFDerivAt
    have h4 : HasDerivAt (fun t : ℝ => (1 + t * r) ^ 2) (2 * r) 0 := by simpa using h2.fun_pow 2
    refine (h3.comp_hasDerivAt (0 : ℝ) (h2.smul_const (Z y p.1))).unique
      (h4.congr_of_eventuallyEq ?_)
    filter_upwards [h2.continuousAt.eventually_ne (by simp : (1 : ℝ) + 0 * r ≠ 0)] with t ht
    have h5 := coneNorm_smul_frame hF hy hm p (Complex.ofReal_ne_zero.2 ht)
    rwa [Complex.coe_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h5
  have h2 : fderiv ℝ (coneNorm Z y) (Z y p.1) (id (mfderiv (𝓡 (moduliDim g n + 1))
      𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v) : Fin m → ℂ) = 0 := by
    have h3 := hN.hasFDerivAt.hasMFDerivAt.comp p
      ((hF.contMDiff_frame hy).mdifferentiable (by simp) p).hasMFDerivAt
    have h4 : (coneNorm Z y ∘ fun p : IrrTotal Q => Z y p.1) = fun _ => 1 := funext fun p => by
      simpa using coneNorm_smul_frame hF hy hm p one_ne_zero
    rw [h4] at h3
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℝ => L v)
      (h3.mfderiv.symm.trans mfderiv_const)
  have h3 := hF.frameCovector_dotProduct_rawDeriv hy hm p v
  have h4 : frameCovector Z y p ⬝ᵥ (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
      (fun p : IrrTotal Q => Z y p.1) p v) : Fin m → ℂ) = -((Q.θ p v : ℝ) * Complex.I) := h3
  rw [map_add, h1, h2, dotProduct_add, dotProduct_smul, hF.frameCovector_dotProduct_self hy hm, h4]
  simp

/-- The derivatives of type `(1, 0)` of the norm. -/
theorem dHol_coneNorm (p : IrrTotal Q) {c : ℂ} (hc : c ≠ 0) (a : Fin m) :
    dHol (Pi.single a 1) (fun z => (coneNorm Z y z : ℂ)) (c • Z y p.1) =
      conj (coneCovector Z y a (c • Z y p.1)) := by
  have hN : ∀ {c : ℂ}, c ≠ 0 → DifferentiableAt ℝ (coneNorm Z y) (c • Z y p.1) := fun hc =>
    (contDiffAt_coneNorm hF hy hm p hc).differentiableAt (by simp)
  have h1 : ∀ w, fderiv ℝ (coneNorm Z y) (c • Z y p.1) (c • w) =
      ‖c‖ ^ 2 * fderiv ℝ (coneNorm Z y) (Z y p.1) w := fun w => by
    have h2 : HasFDerivAt (fun z : Fin m → ℂ => c • z) (c • ContinuousLinearMap.id ℝ (Fin m → ℂ))
        (Z y p.1) := (hasFDerivAt_id (Z y p.1)).const_smul c
    have h3 := (hN hc).hasFDerivAt.comp (Z y p.1) h2
    have h4 : coneNorm Z y ∘ (fun z : Fin m → ℂ => c • z) = fun z => ‖c‖ ^ 2 * coneNorm Z y z :=
      funext fun z => coneNorm_smul hF hy hm hc z
    have h5 := hN one_ne_zero
    rw [one_smul] at h5
    rw [h4] at h3
    exact congrArg (fun L : (Fin m → ℂ) →L[ℝ] ℝ => L w)
      (h3.unique (h5.hasFDerivAt.const_mul (‖c‖ ^ 2)))
  have h2 : ∀ w, fderiv ℝ (fun z => (coneNorm Z y z : ℂ)) (c • Z y p.1) w =
      (2 * (conj c * frameCovector Z y p ⬝ᵥ w).re : ℝ) := fun w => by
    have h3 := h1 (c⁻¹ • w)
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul, fderiv_coneNorm_frame hF hy hm,
      dotProduct_smul, smul_eq_mul] at h3
    rw [fderiv_ofReal_comp (hN hc), h3, mul_left_comm, ← Complex.re_ofReal_mul,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    congr 3
    field_simp
  rw [coneCovector_smul hF hy hm p hc, dHol, wirtinger, h2, h2, dotProduct_smul, dotProduct_single,
    map_mul, Complex.conj_conj, mul_one, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm,
    Complex.I_mul_re]
  push_cast
  linear_combination Complex.re_add_im (conj c * frameCovector Z y p a)

/-- The Levi form of the norm, applied to a conjugate vector. -/
theorem levi_coneNorm_mulVec (p : IrrTotal Q) (w : Fin m → ℂ) (a : Fin m) :
    (levi (coneNorm Z y) (Z y p.1) *ᵥ star w) a =
      conj (dHol w (coneCovector Z y a) (Z y p.1)) := by
  have h1 : dHol (Pi.single a 1) (fun z => (coneNorm Z y z : ℂ)) =ᶠ[𝓝 (Z y p.1)]
      fun z => conj (coneCovector Z y a z) :=
    hF.eventually_frame hy hm (.of_forall fun p' _ hc => dHol_coneNorm hF hy hm p' hc a)
  have h2 : ∀ c, levi (coneNorm Z y) (Z y p.1) a c =
      conj (dHol (Pi.single c 1) (coneCovector Z y a) (Z y p.1)) := fun c => by
    rw [levi, Matrix.of_apply, dBar, wirtinger_congr h1, wirtinger_conj, Complex.conj_I]
  rw [dHol_eq_sum, map_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h2, smul_eq_mul, map_mul, mul_comm]
  rfl

/-- The covector is a differentiable function on the cone. -/
theorem differentiableAt_coneCovector (p : IrrTotal Q) (a : Fin m) :
    DifferentiableAt ℝ (coneCovector Z y a) (Z y p.1) :=
  (hF.contDiffAt_coneFunction hy hm (conj_frameCovector_mem hF hy hm a) p).differentiableAt
    (by simp)

/-- The Levi form of the norm on the coordinates themselves. -/
theorem levi_coneNorm_self (p : IrrTotal Q) :
    levi (coneNorm Z y) (Z y p.1) *ᵥ star (Z y p.1) = frameCovector Z y p := funext fun a => by
  have hs := conj_frameCovector_mem hF hy hm a
  have h1 : ∀ c : ℂ, fderiv ℝ (coneCovector Z y a) (Z y p.1) (c • Z y p.1) =
      c * conj (frameCovector Z y p a) := fun c => by
    have h2 : coneCovector Z y a (Z y p.1) = conj (frameCovector Z y p a) := by
      simpa using coneCovector_smul hF hy hm p one_ne_zero a
    rw [← h2, fderiv_smul_self (k := 1) (differentiableAt_coneCovector hF hy hm p a), Nat.cast_one,
      one_mul]
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with c hc
    exact (hF.isHomogeneousAlong hy hs).coneFunction_smul_apply hc _
  have h2 := h1 1
  rw [one_smul, one_mul] at h2
  rw [levi_coneNorm_mulVec hF hy hm, dHol, wirtinger, h2, h1, smul_eq_mul, smul_eq_mul]
  have h3 : (2 : ℂ)⁻¹ * (conj (frameCovector Z y p a) +
      -Complex.I * (Complex.I * conj (frameCovector Z y p a))) = conj (frameCovector Z y p a) := by
    linear_combination (-2⁻¹ : ℂ) * conj (frameCovector Z y p a) * Complex.I_mul_I
  rw [h3, Complex.conj_conj]

/-- Two covectors with the same values at the coordinates and their derivatives are equal. -/
theorem isFrameCovector_unique {p : IrrTotal Q}
    {J : EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n))}
    {X : EuclideanSpace ℝ (Fin (moduliDim g n))} {β β' : Fin m → ℂ}
    (hβ : IsFrameCovector Q (Z y) p J X β) (hβ' : IsFrameCovector Q (Z y) p J X β') : β = β' := by
  refine dotProduct_eq _ _ fun w => ?_
  obtain ⟨r, v, rfl⟩ := hF.exists_eq_smul_add hy hm p w
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, hβ.apply_self,
    hβ'.apply_self, hβ.apply_mfderiv, hβ'.apply_mfderiv]

/-- The Levi form of the norm on the horizontal derivatives of the coordinates. -/
theorem levi_coneNorm_rawDeriv {p : IrrTotal Q} {v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (hv : Q.θ p v = 0) {β : Fin m → ℂ} (hβ : IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
        (Q.dproj p v) β) :
    levi (coneNorm Z y) (Z y p.1) *ᵥ star (rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v) = Complex.I • β := by
  obtain ⟨v', hv'⟩ := (bijective_dproj_θ Q p).2
    (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p v), 0)
  obtain ⟨h, hv'⟩ := Prod.ext_iff.1 hv'
  have hv' : Q.θ p v' = 0 := hv'
  rw [isFrameCovector_unique hF hy hm hβ (hF.isFrameCovector_formDbar hy hm h)]
  funext a
  have h1 := hF.rawDeriv_frame_eq hy h
  rw [hv, hv'] at h1
  simp only [Complex.ofReal_zero, zero_mul, zero_smul, add_zero] at h1
  have h2 : ∀ v, fderiv ℝ (coneCovector Z y a) (Z y p.1) (rawDeriv (𝓡 (moduliDim g n + 1))
      𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v) =
        conj (rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (frameCovector Z y) p v a) :=
    fun v => by
      have h3 := (differentiableAt_coneCovector hF hy hm p a).hasFDerivAt.hasMFDerivAt.comp p
        ((hF.contMDiff_frame hy).mdifferentiable (by simp) p).hasMFDerivAt
      have h4 : (coneCovector Z y a ∘ fun p : IrrTotal Q => Z y p.1) =
          fun p => conj (frameCovector Z y p a) := funext fun p => by
        simpa using coneCovector_smul hF hy hm p one_ne_zero a
      have h5 := ((Complex.conjCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) a)).hasMFDerivAt
          (x := frameCovector Z y p)).comp p
            ((hF.contMDiff_frameCovector hy hm).mdifferentiable (by simp) p).hasMFDerivAt
      rw [h4] at h3
      exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v)
        (h3.mfderiv.symm.trans h5.mfderiv)
  have h3 : formCovector Q.θ (fun p : IrrTotal Q => Z y p.1) = frameCovector Z y := rfl
  rw [levi_coneNorm_mulVec hF hy hm, dHol, wirtinger, ← h1, h2, h2, Pi.smul_apply, formDbar, hv,
    hv', h3]
  simp only [Complex.ofReal_zero, zero_mul, zero_smul, sub_zero, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_conj, map_inv₀,
    Complex.conj_ofNat]
  linear_combination (2⁻¹ * rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (frameCovector Z y)
    p v a) * Complex.I_mul_I

/-- Every vector is the sum of a multiple of the coordinates and of a horizontal derivative. -/
theorem exists_eq_smul_add_horizontal (p : IrrTotal Q) (w : Fin m → ℂ) :
    ∃ v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)), Q.θ p v = 0 ∧
      w = (frameCovector Z y p ⬝ᵥ w) • Z y p.1 + rawDeriv (𝓡 (moduliDim g n + 1))
        𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v := by
  obtain ⟨r, v, h⟩ := hF.exists_eq_smul_add hy hm p (w - (frameCovector Z y p ⬝ᵥ w) • Z y p.1)
  have h : w - (frameCovector Z y p ⬝ᵥ w) • Z y p.1 = r • Z y p.1 + rawDeriv (𝓡 (moduliDim g n + 1))
    𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v := h
  have h2 := congrArg (frameCovector Z y p ⬝ᵥ ·) h
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul,
    hF.frameCovector_dotProduct_self hy hm, hF.frameCovector_dotProduct_rawDeriv hy hm] at h2
  have h3 : r = 0 := by simpa using (congrArg Complex.re h2).symm
  have h4 : Q.θ p v = 0 := by simpa using (congrArg Complex.im h2).symm
  refine ⟨v, h4, ?_⟩
  rw [h3, zero_smul, zero_add] at h
  rw [← h, add_sub_cancel]

/-- **The Levi form of the norm is positive.** -/
theorem posDef_levi_coneNorm (p : IrrTotal Q) : (levi (coneNorm Z y) (Z y p.1)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_levi
    (eventually_contDiffAt_coneNorm hF hy hm p).self_of_nhds) fun x hx => ?_
  obtain ⟨v, hv, hw⟩ := exists_eq_smul_add_horizontal hF hy hm p (star x)
  obtain ⟨v', hv'⟩ := (bijective_dproj_θ Q p).2
    (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p v), 0)
  have hβ := hF.isFrameCovector_formDbar hy hm (Prod.ext_iff.1 hv').1
  have h1 := levi_coneNorm_rawDeriv hF hy hm hv hβ
  set β := formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) p v v'
  set ξ := rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v
  obtain ⟨r, hr⟩ : ∃ r, frameCovector Z y p ⬝ᵥ star x = r := ⟨_, rfl⟩
  rw [hr] at hw
  have h2 : levi (coneNorm Z y) (Z y p.1) *ᵥ x = conj r • frameCovector Z y p + Complex.I • β := by
    conv_lhs => rw [← star_star x, hw]
    rw [star_add, star_smul, mulVec_add, mulVec_smul, levi_coneNorm_self hF hy hm, h1]
    rfl
  have h3 : β ⬝ᵥ ξ = ((Q.curvatureForm (Q.projIrr p) (Q.dproj p v) (Q.dproj p v) : ℂ) -
      Complex.I * Q.curvatureForm (Q.projIrr p) (Q.dproj p v) (Q.complexStructure (C.lift y)
        (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p v))) / 2 := hβ.apply_mfderiv v
  have h0 : ∀ X Y, Q.curvatureForm (Q.projIrr p) X Y =
    2 * Real.pi * Q.form (Q.projIrr p) X Y := fun _ _ => rfl
  have h4 : Q.form (Q.projIrr p) (Q.dproj p v) (Q.dproj p v) = 0 := by
    linarith [form_swap (Q := Q) (Q.projIrr p) (Q.dproj p v) (Q.dproj p v)]
  have h5 : star x ⬝ᵥ levi (coneNorm Z y) (Z y p.1) *ᵥ x = ((‖r‖ ^ 2 + Real.pi *
      Q.form (Q.projIrr p) (Q.dproj p v) (Q.complexStructure (C.lift y)
        (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p v)) : ℝ) : ℂ) := by
    rw [h2, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm, hr, dotProduct_comm,
      hw, dotProduct_add, dotProduct_smul, hβ.apply_self, h3, h0, h0, h4, smul_eq_mul, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    simp only [smul_eq_mul]
    linear_combination (-Real.pi * Q.form (Q.projIrr p) (Q.dproj p v) (Q.complexStructure (C.lift y)
      (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p v))) * Complex.I_mul_I
  rw [h5, Complex.zero_lt_real]
  by_cases h6 : Q.dproj p v = 0
  · have h7 : r ≠ 0 := fun h7 => by
      have h8 : ξ = 0 := (congrArg (rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p) (eq_zero_of_dproj_of_θ Q h6 hv)).trans (map_zero _)
      rw [h7, zero_smul, zero_add, h8] at hw
      exact hx (star_eq_zero.1 hw)
    have h8 : ∀ X, 2 * Real.pi * Q.form (Q.projIrr p) 0 X = 0 := fun X =>
      congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L X)
        (map_zero (curvatureMap Q (Q.projIrr p)))
    rw [h6, (mul_eq_zero.1 (h8 _)).resolve_left (by positivity), mul_zero, add_zero]
    positivity
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos Real.pi_pos
      (form_complexStructure_pos Q _ _ _ h6))

/-- The determinant of the Levi form of the norm is positive. -/
theorem det_levi_coneNorm_pos (p : IrrTotal Q) : 0 < (levi (coneNorm Z y) (Z y p.1)).det :=
  (posDef_levi_coneNorm hF hy hm p).det_pos

end FurtherNotions.HitchinOperator

end
