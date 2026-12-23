/-
Hitchin's operators in homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeDensity
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeField

/-!
# Hitchin's operators in homogeneous coordinates

With the density of homogeneous coordinates Hitchin's operator is the second order operator that
gives the connection in these coordinates, up to constants.

## Main results

* `FurtherNotions.HitchinOperator.sum_fieldDeriv_frameContraction`
-/

open FurtherTheory.Faithful Matrix QuantumRep.SUn Disproofs Topology
open scoped ComplexConjugate ComplexOrder Manifold

noncomputable section

namespace FurtherNotions.HitchinOperator

section Divergence

variable {m : ℕ}

/-- The divergence of the product of a homogeneous function with the field of multiples. -/
theorem sum_dHol_mul_apply {G : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ} {k : ℕ}
    (hG : DifferentiableAt ℝ G z) (h : ∀ᶠ a in 𝓝 (1 : ℂ), G (a • z) = a ^ k * G z) :
    ∑ a, dHol (Pi.single a 1) (fun w => G w * w a) z = (m + k) * G z := by
  have h1 : ∀ a : Fin m, DifferentiableAt ℂ (fun w : Fin m → ℂ => w a) z := fun a =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) a).differentiableAt
  have h2 : ∀ a : Fin m, dHol (Pi.single a 1) (fun w : Fin m → ℂ => w a) z = 1 := fun a => by
    have h3 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) a).hasFDerivAt (x := z)
    rw [dHol_eq_fderiv (h1 a)]
    exact (congrArg (fun L : (Fin m → ℂ) →L[ℂ] ℂ => L (Pi.single a 1)) h3.fderiv).trans
      (Pi.single_eq_same a 1)
  have h3 : ∑ a, z a * dHol (Pi.single a 1) G z = k * G z := by
    have h4 := fderiv_smul_self hG h 1
    rw [one_smul, mul_one] at h4
    have h5 : dHol z G z = k * G z := by
      rw [dHol, wirtinger, h4, fderiv_smul_self hG h, smul_eq_mul, smul_eq_mul]
      linear_combination (-2⁻¹ : ℂ) * k * G z * Complex.I_mul_I
    rw [← h5, dHol_eq_sum]
    rfl
  have h4 : ∀ a, dHol (Pi.single a 1) (fun w => G w * w a) z =
      z a * dHol (Pi.single a 1) G z + G z := fun a => by
    rw [dHol, wirtinger_mul hG ((h1 a).restrictScalars ℝ), mul_comm (z a)]
    exact congrArg (_ + ·) ((congrArg (G z * ·) (h2 a)).trans (mul_one _))
  rw [Finset.sum_congr rfl fun a _ => h4 a, Finset.sum_add_distrib, h3]
  simp
  ring

/-- The gradient field in terms of the velocity of the coordinates. -/
theorem smul_mulVec_sub_eq {A : Matrix (Fin m) (Fin m) ℂ} (hA : Aᵀ = A) {b D V z : Fin m → ℂ}
    {μ c t : ℂ} (hV : V = A *ᵥ b + μ • z) (hμ : μ + b ⬝ᵥ A *ᵥ b / 2 = c) (hD : z ⬝ᵥ D = t) :
    (2 : ℂ) • A *ᵥ (D - t • b) - (2 * (b ⬝ᵥ A *ᵥ (D - t • b))) • z =
      (2 : ℂ) • (A *ᵥ D - t • V + (2 * c * t - V ⬝ᵥ D) • z) := by
  have h1 : b ⬝ᵥ A *ᵥ D = V ⬝ᵥ D - μ * t := by
    rw [hV, add_dotProduct, smul_dotProduct, hD, smul_eq_mul, add_sub_cancel_right,
      dotProduct_mulVec, ← mulVec_transpose, hA]
  have h2 : b ⬝ᵥ A *ᵥ b = 2 * (c - μ) := by rw [← hμ]; ring
  have h3 : A *ᵥ b = V - μ • z := by rw [hV, add_sub_cancel_right]
  rw [mulVec_sub, dotProduct_sub, mulVec_smul, dotProduct_smul, h1, h2, h3, smul_eq_mul]
  module

end Divergence

variable {g n N m r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
  {H : Fin r → irreducibleModuli g n d → ℝ}
  {X Y : Fin r → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}

/-- The velocity of the coordinates in the `i`-th direction, as a function on the cone. -/
def coneVelocity (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ)
    (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) (a : Fin m) : (Fin m → ℂ) → ℂ :=
  coneFunction (fun p : IrrTotal Q => Z y p.1) (1 : ℕ+) fun p => frameVelocity Z y i p a

/-- The factor of the field of multiples in `gradientField`. -/
def gradientFactor (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ)
    (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) (k : ℕ) (P : MvPolynomial (Fin m) ℂ) (c : ℂ)
    (w : Fin m → ℂ) : ℂ :=
  2 * c * k * MvPolynomial.eval w P - ∑ b, coneVelocity Z y i b w *
    MvPolynomial.eval w (MvPolynomial.pderiv b P)

/-- Half the field of the contraction of Hitchin's tensor with the derivative of the section given
by the polynomial `P` of degree `k`, as functions on the cone. -/
def gradientField (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ)
    (q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ)
    (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) (k : ℕ) (P : MvPolynomial (Fin m) ℂ) (c : ℂ)
    (a : Fin m) (w : Fin m → ℂ) : ℂ :=
  MvPolynomial.eval w (∑ b, q y i a b * MvPolynomial.pderiv b P) -
    k * MvPolynomial.eval w P * coneVelocity Z y i a w + gradientFactor Z y i k P c w * w a

variable (hfr : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
  (hF : IsHitchinFrame Q C V Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ V)
  (hm : moduliDim g n + 2 = 2 * m) {k : ℕ+} {s : IrrTotal Q → ℂ}
  {P : MvPolynomial (Fin m) ℂ} (hP : P.IsHomogeneous k)

include hF hy hm

/-- The velocity of the coordinates is homogeneous of degree one on the cone. -/
theorem coneVelocity_smul (i : Fin N) (a : Fin m) {b : ℂ} (hb : b ≠ 0) (w : Fin m → ℂ) :
    coneVelocity Z y i a (b • w) = b * coneVelocity Z y i a w := by
  have h := (hF.isHomogeneousAlong hy (hF.frameVelocity_mem hy hm i a)).coneFunction_smul_apply hb w
  rwa [PNat.one_coe, pow_one] at h

/-- The values of the velocity of the coordinates on the cone. -/
theorem coneVelocity_frame (i : Fin N) (a : Fin m) (p : IrrTotal Q) :
    coneVelocity Z y i a (Z y p.1) = frameVelocity Z y i p a := by
  have h := (hF.isHomogeneousAlong hy (hF.frameVelocity_mem hy hm i a)).coneFunction_apply
    one_ne_zero p
  rwa [one_smul, one_pow, one_mul] at h

/-- The velocity of the coordinates is differentiable on the cone. -/
theorem differentiableAt_coneVelocity (i : Fin N) (a : Fin m) (p : IrrTotal Q) :
    DifferentiableAt ℝ (coneVelocity Z y i a) (Z y p.1) :=
  (hF.contDiffAt_coneFunction hy hm (hF.frameVelocity_mem hy hm i a) p).differentiableAt (by simp)

include hP

/-- The factor of the field of multiples is homogeneous. -/
theorem gradientFactor_smul (i : Fin N) (c : ℂ) {b : ℂ} (hb : b ≠ 0) (w : Fin m → ℂ) :
    gradientFactor Z y i k P c (b • w) = b ^ (k : ℕ) * gradientFactor Z y i k P c w := by
  obtain ⟨l, hl⟩ : ∃ l, (k : ℕ) = l + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos k.pos).symm⟩
  simp only [gradientFactor, coneVelocity_smul hF hy hm i _ hb, eval_smul_of_isHomogeneous hP,
    eval_smul_of_isHomogeneous hP.pderiv, mul_sub, Finset.mul_sum]
  refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun x _ => ?_)
  rw [hl, Nat.add_sub_cancel]
  ring

/-- The field is homogeneous. -/
theorem gradientField_smul (i : Fin N) (c : ℂ) (a : Fin m) {b : ℂ} (hb : b ≠ 0) (w : Fin m → ℂ) :
    gradientField Z q y i k P c a (b • w) = b ^ (k + 1 : ℕ) * gradientField Z q y i k P c a w := by
  obtain ⟨l, hl⟩ : ∃ l, (k : ℕ) = l + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos k.pos).symm⟩
  have h1 : (∑ b, q y i a b * MvPolynomial.pderiv b P).IsHomogeneous (k + 1 : ℕ) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ => by
      have h2 := (hF.isHomogeneous_tensor y hy i a e).mul (hP.pderiv (i := e))
      rwa [hl, Nat.add_sub_cancel, show 2 + l = l + 1 + 1 by omega, ← hl] at h2
  rw [gradientField, gradientField, gradientFactor_smul hF hy hm hP i c hb,
    coneVelocity_smul hF hy hm i _ hb, eval_smul_of_isHomogeneous hP,
    eval_smul_of_isHomogeneous h1, Pi.smul_apply, smul_eq_mul]
  ring

omit hP in
/-- The field is differentiable on the cone. -/
theorem differentiableAt_gradientField (i : Fin N) (k : ℕ) (c : ℂ) (a : Fin m) (p : IrrTotal Q) :
    DifferentiableAt ℝ (gradientField Z q y i k P c a) (Z y p.1) := by
  have hd : ∀ R : MvPolynomial (Fin m) ℂ, DifferentiableAt ℝ (fun w => MvPolynomial.eval w R)
    (Z y p.1) := fun R => (hasFDerivAt_eval R (Z y p.1)).differentiableAt.restrictScalars ℝ
  have hV := fun a => differentiableAt_coneVelocity hF hy hm i a p
  exact ((hd _).sub (((hd P).const_mul _).mul (hV a))).add ((((hd P).const_mul _).sub
    (DifferentiableAt.fun_sum fun b _ => (hV b).mul (hd _))).mul (by fun_prop))

/-- The divergence of the field. -/
theorem sum_dHol_gradientField (i : Fin N) (c : ℂ) (p : IrrTotal Q) :
    ∑ a, dHol (Pi.single a 1) (gradientField Z q y i k P c a) (Z y p.1) =
      MvPolynomial.eval (Z y p.1)
          (∑ a, ∑ b, q y i a b * MvPolynomial.pderiv a (MvPolynomial.pderiv b P)) -
        (2 * k + m) * ∑ a, MvPolynomial.eval (Z y p.1) (MvPolynomial.pderiv a P) *
          frameVelocity Z y i p a -
        k * MvPolynomial.eval (Z y p.1) P *
          ∑ a, dHol (Pi.single a 1) (coneVelocity Z y i a) (Z y p.1) +
        2 * c * k * (m + k) * MvPolynomial.eval (Z y p.1) P := by
  have hd : ∀ R : MvPolynomial (Fin m) ℂ, DifferentiableAt ℝ (fun w => MvPolynomial.eval w R)
    (Z y p.1) := fun R => (hasFDerivAt_eval R (Z y p.1)).differentiableAt.restrictScalars ℝ
  have hev : ∀ (R : MvPolynomial (Fin m) ℂ) a, wirtinger (-Complex.I) (Pi.single a 1)
      (fun w => MvPolynomial.eval w R) (Z y p.1) =
        MvPolynomial.eval (Z y p.1) (MvPolynomial.pderiv a R) := fun R a =>
    congrFun (dHol_eval R a) _
  have hV := fun a => differentiableAt_coneVelocity hF hy hm i a p
  have hVp := fun a => coneVelocity_frame hF hy hm i a p
  have hG : DifferentiableAt ℝ (gradientFactor Z y i k P c) (Z y p.1) :=
    ((hd P).const_mul _).sub (DifferentiableAt.fun_sum fun b _ => (hV b).mul (hd _))
  have h1 := sum_dHol_mul_apply hG (k := k) (by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with b hb
      using gradientFactor_smul hF hy hm hP i c hb _)
  have hx : ∀ a, DifferentiableAt ℝ (fun w : Fin m → ℂ => w a) (Z y p.1) := fun a => by fun_prop
  have h2 : ∀ a, dHol (Pi.single a 1) (gradientField Z q y i k P c a) (Z y p.1) =
      MvPolynomial.eval (Z y p.1)
          (MvPolynomial.pderiv a (∑ b, q y i a b * MvPolynomial.pderiv b P)) -
        (k * MvPolynomial.eval (Z y p.1) (MvPolynomial.pderiv a P) * frameVelocity Z y i p a +
          k * MvPolynomial.eval (Z y p.1) P *
            dHol (Pi.single a 1) (coneVelocity Z y i a) (Z y p.1)) +
        dHol (Pi.single a 1) (fun w => gradientFactor Z y i k P c w * w a) (Z y p.1) := fun a => by
    have h3 := wirtinger_const_smul (c := -Complex.I) (e := Pi.single a 1) (k : ℂ) (hd P)
    have h4 := (hd P).const_mul (k : ℂ)
    simp only [smul_eq_mul] at h3
    refine (wirtinger_add ((hd _).fun_sub (h4.fun_mul (hV a))) (hG.fun_mul (hx a))).trans ?_
    rw [wirtinger_sub (hd _) (h4.fun_mul (hV a)), wirtinger_mul h4 (hV a), h3, hev, hev, hVp]
  have h3 : ∑ a, MvPolynomial.pderiv a (∑ b, q y i a b * MvPolynomial.pderiv b P) =
      ∑ a, ∑ b, q y i a b * MvPolynomial.pderiv a (MvPolynomial.pderiv b P) := by
    have h4 : ∑ a, ∑ b, MvPolynomial.pderiv b P * MvPolynomial.pderiv a (q y i a b) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun b _ => by
        rw [← Finset.mul_sum, hF.divergence_tensor y hy i b, mul_zero]
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, h4, add_zero]
  rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_add_distrib, h1, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← map_sum, h3, gradientFactor]
  simp only [hVp, mul_assoc, ← Finset.mul_sum, mul_comm (frameVelocity Z y i p _)]
  ring

/-- The gradient field at the points of the circle bundle. -/
theorem exists_smul_gradientField (hs : ∀ p : IrrTotal Q, s p = MvPolynomial.eval (Z y p.1) P)
    (i : Fin N) {c : ℂ} (p : IrrTotal Q) (hμ : ∃ μ : ℂ, frameVelocity Z y i p =
        evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p + μ • Z y p.1 ∧
      μ + frameCovector Z y p ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p / 2 = c) :
    ∃ δ : Fin m → ℂ, δ ⬝ᵥ Z y p.1 = 0 ∧ (∀ v, Q.θ p v = 0 →
        rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v = δ ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1))
          𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v) ∧
      (2 : ℂ) • evalMatrix (q y i) (Z y p.1) *ᵥ δ -
        (2 * (frameCovector Z y p ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ δ)) • Z y p.1 =
          (2 : ℂ) • fun a => gradientField Z q y i k P c a (Z y p.1) := by
  obtain ⟨μ, hμ, hc⟩ := hμ
  have h1 : Z y p.1 ⬝ᵥ (fun a => MvPolynomial.eval (Z y p.1) (MvPolynomial.pderiv a P)) =
      k * MvPolynomial.eval (Z y p.1) P := by
    simpa [dotProduct] using congrArg (MvPolynomial.eval (Z y p.1)) hP.sum_X_mul_pderiv
  have h2 : (evalMatrix (q y i) (Z y p.1))ᵀ = evalMatrix (q y i) (Z y p.1) :=
    Matrix.ext fun a b => congrArg (MvPolynomial.eval (Z y p.1)) (hF.tensor_symm y hy i b a)
  refine ⟨_, ?_, fun v hv => ?_, (smul_mulVec_sub_eq h2 hμ hc h1).trans (congrArg _ ?_)⟩
  · rw [sub_dotProduct, smul_dotProduct, hF.frameCovector_dotProduct_self hy hm, dotProduct_comm,
      h1, smul_eq_mul, mul_one, sub_self]
  · have h3 := ((hasFDerivAt_eval P (Z y p.1)).restrictScalars ℝ).hasMFDerivAt.comp p
      ((hF.contMDiff_frame hy).mdifferentiable (by simp) p).hasMFDerivAt
    have h4 : ((fun z => MvPolynomial.eval z P) ∘ fun p : IrrTotal Q => Z y p.1) = s :=
      funext fun p => (hs p).symm
    rw [h4] at h3
    have h5 := hF.frameCovector_dotProduct_rawDeriv hy hm p v
    rw [hv, Complex.ofReal_zero, zero_mul, neg_zero] at h5
    rw [sub_dotProduct, smul_dotProduct, h5, smul_zero, sub_zero]
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v)
      h3.mfderiv).trans ?_
    change (∑ a, MvPolynomial.eval (Z y p.1) (MvPolynomial.pderiv a P) • ContinuousLinearMap.proj
      (R := ℂ) (φ := fun _ : Fin m => ℂ) a) (rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v) = _
    simp [dotProduct]
  · funext a
    simp only [gradientField, gradientFactor, coneVelocity_frame hF hy hm, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, evalMatrix, of_apply, map_sum,
      map_mul, mul_assoc]

omit hP in
/-- The derivatives of functions on the moduli space at the points of the cone. -/
theorem dHol_coneFunction_smul {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f)
    (p : IrrTotal Q) {b : ℂ} (hb : b ≠ 0) (a : Fin m) :
    b * dHol (Pi.single a 1) (coneFunction (fun p : IrrTotal Q => Z y p.1) 0
        fun p => (f (Q.projIrr p) : ℂ)) (b • Z y p.1) =
      dHol (Pi.single a 1) (coneFunction (fun p : IrrTotal Q => Z y p.1) 0
        fun p => (f (Q.projIrr p) : ℂ)) (Z y p.1) ∧
    conj b * dBar (Pi.single a 1) (coneFunction (fun p : IrrTotal Q => Z y p.1) 0
        fun p => (f (Q.projIrr p) : ℂ)) (b • Z y p.1) =
      conj (dHol (Pi.single a 1) (coneFunction (fun p : IrrTotal Q => Z y p.1) 0
        fun p => (f (Q.projIrr p) : ℂ)) (Z y p.1)) := by
  have h1 := (hF.contDiffAt_coneFunction_projIrr hy hm hf p).differentiableAt (by simp)
  have h2 := fun w =>
    (hF.isHomogeneousAlong_proj hy fun m => (f m : ℂ)).coneFunction_smul_apply hb w
  obtain ⟨φ, hφ⟩ : ∃ φ, coneFunction (fun p : IrrTotal Q => Z y p.1) 0
    (fun p => (f (Q.projIrr p) : ℂ)) = φ := ⟨_, rfl⟩
  have h3 : φ = fun w => conj (φ w) := funext fun w => by
    rw [← hφ, coneFunction]
    split <;> simp
  rw [hφ] at h1 h2 ⊢
  have h4 := fun c => wirtinger_comp_smul hb h1 h2 c (Pi.single a 1)
  constructor
  · rw [← smul_eq_mul, ← dHol_smul]
    simpa using h4 (-Complex.I)
  · rw [← smul_eq_mul, ← dBar_smul]
    have h5 := wirtinger_conj Complex.I (Pi.single a 1) φ (Z y p.1)
    rw [← h3, Complex.conj_I] at h5
    refine Eq.trans ?_ h5
    simpa using h4 Complex.I

include hfr in
/-- **The second order part of Hitchin's operator in homogeneous coordinates**, with the density of
the coordinates. -/
theorem sum_fieldDeriv_frameContraction (hs : ∀ p : IrrTotal Q, s p = MvPolynomial.eval (Z y p.1) P)
    (hsk : s ∈ Q.smoothSections k) (i : Fin N) {c : ℂ}
    (hμ : ∀ p : IrrTotal Q, ∃ μ : ℂ, frameVelocity Z y i p =
        evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p + μ • Z y p.1 ∧
      μ + frameCovector Z y p ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p / 2 = c)
    (p : IrrTotal Q) : ∑ j, (fieldDeriv (W j) (frameContraction Q C Y W y i s j) p +
        frameContraction Q C Y W y i s j p *
          Q.dFunction (coneDensity Z y) (Q.projIrr p) (X j (Q.projIrr p))) =
      2 * ∑ a, dHol (Pi.single a 1) (gradientField Z q y i k P c a) (Z y p.1) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨h, hh⟩ : ∃ h : Fin r → (Fin m → ℂ) → ℂ, ∀ j, h j = coneFunction
    (fun p : IrrTotal Q => Z y p.1) 0 fun p => (H j (Q.projIrr p) : ℂ) := ⟨_, fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin r → (Fin m → ℂ) → ℂ, ∀ j w, φ j w = coneNorm Z y w * coneFunction
    (fun p : IrrTotal Q => Z y p.1) k (frameContraction Q C Y W y i s j) w := ⟨_, fun _ _ => rfl⟩
  have hγ : ∀ (p : IrrTotal Q) j, IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
        (X j (Q.projIrr p)) fun a => dHol (Pi.single a 1) (h j) (Z y p.1) := fun p j => by
    rw [hh]
    exact hF.isFrameCovector_dHol hy hm (hfr.contMDiff_function j)
      fun Y => hfr.form_hamiltonian j (Q.projIrr p) Y
  have hφm := fun j => frameContraction_mem (C := C) hfr (y := y) hsk i j
  have hφr : ∀ j (p : IrrTotal Q) {b : ℂ}, b ≠ 0 → φ j (b • Z y p.1) =
      conj b * b ^ (k + 1 : ℕ) * frameContraction Q C Y W y i s j p := fun j p b hb => by
    rw [hφ, coneNorm_smul_frame hF hy hm p hb, (hF.isHomogeneousAlong hy (hφm j)).coneFunction_apply
      hb p, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    ring
  have hX : ∀ j a, ∑ b, levi (coneNorm Z y) (Z y p.1) a b * conj (rawDeriv (𝓡 (moduliDim g n + 1))
      𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p (W j p) b) =
        Complex.I * dHol (Pi.single a 1) (h j) (Z y p.1) := fun j a => by
    have h1 := hγ p j
    rw [show X j (Q.projIrr p) = Q.dproj p (W j p) from (hfr.proj_lift j p).symm] at h1
    exact congrFun (levi_coneNorm_rawDeriv hF hy hm (hfr.form_lift j p) h1) a
  have hbar : ∀ (p : IrrTotal Q) {b : ℂ}, b ≠ 0 → ∀ j a, dHol (Pi.single a 1) (h j) (b • Z y p.1) =
      b⁻¹ * dHol (Pi.single a 1) (h j) (Z y p.1) ∧ dBar (Pi.single a 1) (h j) (b • Z y p.1) =
        (conj b)⁻¹ * conj (dHol (Pi.single a 1) (h j) (Z y p.1)) := fun p b hb j a => by
    obtain ⟨h1, h2⟩ := dHol_coneFunction_smul hF hy hm (hfr.contMDiff_function j) p hb a
    rw [← hh] at h1 h2
    exact ⟨(eq_inv_mul_iff_mul_eq₀ hb).2 h1,
      (eq_inv_mul_iff_mul_eq₀ ((map_ne_zero conj).2 hb)).2 h2⟩
  have hφd : ∀ j, DifferentiableAt ℝ (φ j) (Z y p.1) := fun j => by
    rw [funext (hφ j)]
    exact ((contDiffAt_ofReal_comp
      (eventually_contDiffAt_coneNorm hF hy hm p).self_of_nhds).differentiableAt (by simp)).mul
        ((hF.contDiffAt_coneFunction hy hm (hφm j) p).differentiableAt (by simp))
  have key := sum_fderiv_sub_log_det (h := h) (φ := φ)
    (U := fun a w => 2 * gradientField Z q y i k P c a w) (X := fun j => rawDeriv
      (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p (W j p))
    (eventually_contDiffAt_coneNorm hF hy hm p) (det_levi_coneNorm_pos hF hy hm p).ne'
    (fun j => by
      rw [hh]
      exact hF.contDiffAt_coneFunction_projIrr hy hm (hfr.contMDiff_function j) p)
    hφd
    (fun a => (differentiableAt_gradientField hF hy hm i k c a p).const_mul 2)
    (fun j b => by
      have h1 := congrArg conj (hX j b)
      have h2 := (hbar p one_ne_zero j b).2
      rw [one_smul, map_one, inv_one, one_mul] at h2
      rw [map_mul, ← h2, Complex.conj_I, map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, Complex.conj_conj, mul_comm]
      exact congrArg (· * _) ((posDef_levi_coneNorm hF hy hm p).1.apply a b).symm)
    hX
    (hF.eventually_frame hy hm (.of_forall fun p' b hb a => by
      obtain ⟨δ, hδ, hsδ, -⟩ := exists_smul_gradientField hF hy hm hP hs i p' (hμ p')
      have h1 := congrFun (sum_frameContraction_smul hfr hF hy hm i hδ hsδ (hγ p')) a
      rw [Finset.sum_apply] at h1
      refine Eq.trans ?_ ((congrArg (conj b * b ^ (k : ℕ) * ·) h1).trans (mul_zero _))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hφr j p' hb, (hbar p' hb j a).1, Pi.smul_apply, smul_eq_mul, pow_succ]
      linear_combination (conj b * b ^ (k : ℕ) * frameContraction Q C Y W y i s j p' *
        dHol (Pi.single a 1) (h j) (Z y p'.1)) * mul_inv_cancel₀ hb))
    (hF.eventually_frame hy hm (.of_forall fun p' b hb a => by
      obtain ⟨δ, hδ, hsδ, hδ'⟩ := exists_smul_gradientField hF hy hm hP hs i p' (hμ p')
      have h1 := congrFun (sum_frameContraction_star hfr hF hy hm i hδ hsδ (hγ p')) a
      rw [hδ', Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h1
      simp only [gradientField_smul hF hy hm hP i c _ hb, levi_coneNorm_smul hF hy hm p' hb]
      refine Eq.trans ?_ ((congrArg (b ^ (k + 1 : ℕ) * ·) h1).trans ?_)
      · rw [mul_left_comm]
        refine congrArg (-Complex.I * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hφr j p' hb, (hbar p' hb j a).2, Pi.smul_apply, smul_eq_mul]
        exact (by
          linear_combination (b ^ (k + 1 : ℕ) * frameContraction Q C Y W y i s j p' *
            conj (dHol (Pi.single a 1) (h j) (Z y p'.1))) *
              mul_inv_cancel₀ ((map_ne_zero conj).2 hb) :
          conj b * b ^ (k + 1 : ℕ) * frameContraction Q C Y W y i s j p' * ((conj b)⁻¹ *
            conj (dHol (Pi.single a 1) (h j) (Z y p'.1))) = b ^ (k + 1 : ℕ) *
              (frameContraction Q C Y W y i s j p' * conj (dHol (Pi.single a 1) (h j) (Z y p'.1))))
      · rw [vecMul, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Pi.smul_apply, smul_eq_mul]
        ring))
  have h1 : ∀ j, fderiv ℝ (φ j) (Z y p.1) (rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
      (fun p : IrrTotal Q => Z y p.1) p (W j p)) =
        fieldDeriv (W j) (frameContraction Q C Y W y i s j) p := fun j => by
    have h2 := (hφd j).hasFDerivAt.hasMFDerivAt.comp p
      ((hF.contMDiff_frame hy).mdifferentiable (by simp) p).hasMFDerivAt
    have h3 : (φ j ∘ fun p : IrrTotal Q => Z y p.1) = frameContraction Q C Y W y i s j :=
      funext fun p => by simpa using hφr j p one_ne_zero
    rw [h3] at h2
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L (W j p))
      h2.mfderiv).symm
  have h2 : ∀ j, fderiv ℝ (fun w => (Real.log (levi (coneNorm Z y) w).det.re : ℂ)) (Z y p.1)
      (rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p (W j p)) =
        -Q.dFunction (coneDensity Z y) (Q.projIrr p) (X j (Q.projIrr p)) := fun j => by
    have h3 := dFunction_coneDensity hF hy hm p (W j p)
    rw [show Q.dproj p (W j p) = X j (Q.projIrr p) from hfr.proj_lift j p] at h3
    rw [h3, fderiv_ofReal_comp ((contDiffAt_log_det_coneNorm hF hy hm p).differentiableAt
      (by simp))]
    push_cast
    ring
  have h3 : ∀ a, dHol (Pi.single a 1) (fun w => 2 * gradientField Z q y i k P c a w) (Z y p.1) =
      2 * dHol (Pi.single a 1) (gradientField Z q y i k P c a) (Z y p.1) := fun a =>
    wirtinger_const_smul 2 (differentiableAt_gradientField hF hy hm i k c a p)
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun a _ => h3 a]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) key
  have h4 := hφr j p one_ne_zero
  rw [one_smul, map_one, one_mul, one_pow, one_mul] at h4
  rw [h1, h2, h4]
  ring

end FurtherNotions.HitchinOperator

end
