/-
Second derivatives of type (2, 0) on a complex coordinate space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Laplacian
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Second derivatives of type `(2, 0)`

Rules of calculus for the iterated derivatives `∂ₑ ∂ₑ' φ` of a smooth function: products that vanish
at a point, linear changes of the variables, polynomials and holomorphic functions.
-/

open Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace FurtherTheory.Faithful

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ ψ f f' : E → ℂ} {z : E}

/-- A smooth function is differentiable near the point. -/
theorem eventually_differentiableAt (h : ContDiffAt ℝ ∞ φ z) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ φ w :=
  ((h.of_le (m := 1) (by norm_cast)).eventually (by simp)).mono fun _ hw =>
    hw.differentiableAt (by simp)

/-- Where two functions agree near a point, so do their second derivatives. -/
theorem wirtinger_wirtinger_congr (h : φ =ᶠ[𝓝 z] ψ) (c c' : ℂ) (e e' : E) :
    wirtinger c e (wirtinger c' e' φ) z = wirtinger c e (wirtinger c' e' ψ) z :=
  wirtinger_congr (h.eventuallyEq_nhds.mono fun _ hw => wirtinger_congr hw)

/-- The second derivatives of a sum. -/
theorem wirtinger_wirtinger_add (hφ : ContDiffAt ℝ ∞ φ z) (hψ : ContDiffAt ℝ ∞ ψ z) (c c' : ℂ)
    (e e' : E) : wirtinger c e (wirtinger c' e' (φ + ψ)) z =
      wirtinger c e (wirtinger c' e' φ) z + wirtinger c e (wirtinger c' e' ψ) z := by
  have h : wirtinger c' e' (φ + ψ) =ᶠ[𝓝 z]
      fun w => wirtinger c' e' φ w + wirtinger c' e' ψ w := by
    filter_upwards [eventually_differentiableAt hφ, eventually_differentiableAt hψ] with w h1 h2
    exact wirtinger_add h1 h2
  rw [wirtinger_congr h]
  exact wirtinger_add ((contDiffAt_wirtinger hφ _ _).differentiableAt (by simp))
    ((contDiffAt_wirtinger hψ _ _).differentiableAt (by simp))

/-- The second derivatives of a multiple. -/
theorem wirtinger_wirtinger_smul (hφ : ContDiffAt ℝ ∞ φ z) (a c c' : ℂ) (e e' : E) :
    wirtinger c e (wirtinger c' e' (a • φ)) z = a * wirtinger c e (wirtinger c' e' φ) z := by
  have h : wirtinger c' e' (a • φ) =ᶠ[𝓝 z] fun w => a • wirtinger c' e' φ w := by
    filter_upwards [eventually_differentiableAt hφ] with w h1
    exact wirtinger_const_smul a h1
  rw [wirtinger_congr h]
  exact wirtinger_const_smul a ((contDiffAt_wirtinger hφ _ _).differentiableAt (by simp))

/-- The second derivatives of a product. -/
theorem wirtinger_wirtinger_mul (hf : ContDiffAt ℝ ∞ f z) (hφ : ContDiffAt ℝ ∞ φ z) (c c' : ℂ)
    (e e' : E) : wirtinger c e (wirtinger c' e' fun w => f w * φ w) z =
      wirtinger c e (wirtinger c' e' f) z * φ z + wirtinger c' e' f z * wirtinger c e φ z +
        (wirtinger c e f z * wirtinger c' e' φ z + f z * wirtinger c e (wirtinger c' e' φ) z) := by
  have h : (wirtinger c' e' fun w => f w * φ w) =ᶠ[𝓝 z]
      fun w => wirtinger c' e' f w * φ w + f w * wirtinger c' e' φ w := by
    filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hφ] with w h1 h2
    exact wirtinger_mul h1 h2
  have hd : ∀ {u : E → ℂ}, ContDiffAt ℝ ∞ u z → DifferentiableAt ℝ u z := fun h =>
    h.differentiableAt (by simp)
  have hf' := hd (contDiffAt_wirtinger hf c' e')
  have hφ' := hd (contDiffAt_wirtinger hφ c' e')
  rw [wirtinger_congr h, wirtinger_add (hf'.fun_mul (hd hφ)) ((hd hf).fun_mul hφ'),
    wirtinger_mul hf' (hd hφ), wirtinger_mul (hd hf) hφ']

/-- The second derivatives after a complex linear change of the variables. -/
theorem wirtinger_wirtinger_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : F →L[ℂ] E) {w : F} (hφ : ContDiffAt ℝ ∞ φ (L w)) (c c' : ℂ) (e e' : F) :
    wirtinger c e (wirtinger c' e' fun x => φ (L x)) w =
      wirtinger c (L e) (wirtinger c' (L e') φ) (L w) := by
  have h1 : ∀ {u : E → ℂ} {x : F}, DifferentiableAt ℝ u (L x) → ∀ c e,
      wirtinger c e (fun x => u (L x)) x = wirtinger c (L e) u (L x) := fun hu c e => by
    rw [wirtinger_comp hu L.differentiableAt, L.fderiv]
  have h : (wirtinger c' e' fun x => φ (L x)) =ᶠ[𝓝 w] fun x => wirtinger c' (L e') φ (L x) :=
    (L.continuous.continuousAt.eventually (eventually_differentiableAt hφ)).mono fun x hx =>
      h1 hx c' e'
  rw [wirtinger_congr h, h1 ((contDiffAt_wirtinger hφ _ _).differentiableAt (by simp))]

/-- The derivatives of a function that is holomorphic near a point are holomorphic there. -/
theorem dBar_dHol_eq_zero (hφ : ContDiffAt ℝ ∞ φ z) (h : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ φ w)
    (e e' : E) : dBar e (dHol e' φ) z = 0 := by
  refine (wirtinger_comm hφ _ _ _ _).trans ?_
  rw [wirtinger_congr (f' := fun _ => 0) (h.mono fun w hw => dBar_eq_zero hw e)]
  simp [wirtinger]

end General

section Coordinates

variable {m : ℕ} {φ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}

/-- The derivatives of a function that is holomorphic near a point are holomorphic there. -/
theorem differentiableAt_dHol (hφ : ContDiffAt ℝ ∞ φ z) (h : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ φ w)
    (e : Fin m → ℂ) : DifferentiableAt ℂ (dHol e φ) z :=
  differentiableAt_of_dBar_eq_zero ((contDiffAt_wirtinger hφ _ _).differentiableAt (by simp))
    fun _ => dBar_dHol_eq_zero hφ h _ _

/-- The differential of a polynomial. -/
theorem hasFDerivAt_eval (P : MvPolynomial (Fin m) ℂ) (z : Fin m → ℂ) :
    HasFDerivAt (𝕜 := ℂ) (fun z => MvPolynomial.eval z P)
      (∑ a, MvPolynomial.eval z (MvPolynomial.pderiv a P) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) a) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine (hasFDerivAt_const (𝕜 := ℂ) a z).congr_fderiv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun w => by simp)
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    rw [MvPolynomial.pderiv_C, map_zero]
    exact ContinuousLinearMap.ext fun v => zero_mul (v b)
  | add P P' hP hP' =>
    refine ((hP.add hP').congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun w => by simp)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [← add_smul, map_add, map_add]
  | mul_X P i hP =>
    refine ((hP.mul (hasFDerivAt_apply (𝕜 := ℂ) i z)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq (.of_forall fun w => by simp)
    have h : ∀ a, MvPolynomial.eval z (MvPolynomial.pderiv a (P * MvPolynomial.X i)) =
        z i * MvPolynomial.eval z (MvPolynomial.pderiv a P) +
          if i = a then MvPolynomial.eval z P else 0 := fun a => by
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        MvPolynomial.eval_X, MvPolynomial.pderiv_X, Pi.single_apply, add_comm]
      split_ifs <;> simp
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, h,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact add_comm _ _

/-- The derivatives of type `(1, 0)` of a polynomial. -/
theorem dHol_eval (P : MvPolynomial (Fin m) ℂ) (a : Fin m) :
    (dHol (Pi.single a 1) fun z => MvPolynomial.eval z P) =
      fun z => MvPolynomial.eval z (MvPolynomial.pderiv a P) := funext fun z => by
  have h := hasFDerivAt_eval P z
  rw [dHol_eq_fderiv h.differentiableAt, h.fderiv]
  simp [Pi.single_apply]

/-- The differential operator of order two without terms of lower order whose coefficients are the
polynomials `q a b`. -/
def polynomialOperator (q : Fin m → Fin m → MvPolynomial (Fin m) ℂ) (φ : (Fin m → ℂ) → ℂ)
    (z : Fin m → ℂ) : ℂ :=
  ∑ a, ∑ b, MvPolynomial.eval z (q a b) * dHol (Pi.single a 1) (dHol (Pi.single b 1) φ) z

variable {q : Fin m → Fin m → MvPolynomial (Fin m) ℂ} {ψ f f' f'' : (Fin m → ℂ) → ℂ}

theorem polynomialOperator_congr (h : φ =ᶠ[𝓝 z] ψ) :
    polynomialOperator q φ z = polynomialOperator q ψ z :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg _ (wirtinger_wirtinger_congr h _ _ _ _)

theorem polynomialOperator_add (hφ : ContDiffAt ℝ ∞ φ z) (hψ : ContDiffAt ℝ ∞ ψ z) :
    polynomialOperator q (φ + ψ) z = polynomialOperator q φ z + polynomialOperator q ψ z := by
  simp only [polynomialOperator, dHol, wirtinger_wirtinger_add hφ hψ, mul_add,
    Finset.sum_add_distrib]

theorem polynomialOperator_smul (hφ : ContDiffAt ℝ ∞ φ z) (a : ℂ) :
    polynomialOperator q (a • φ) z = a * polynomialOperator q φ z := by
  simp only [polynomialOperator, dHol, wirtinger_wirtinger_smul hφ, mul_left_comm _ a,
    Finset.mul_sum]

/-- The operator on polynomials. -/
theorem polynomialOperator_eval (P : MvPolynomial (Fin m) ℂ) :
    polynomialOperator q (fun z => MvPolynomial.eval z P) z = MvPolynomial.eval z
      (∑ a, ∑ b, q a b * MvPolynomial.pderiv a (MvPolynomial.pderiv b P)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [dHol_eval, dHol_eval, map_mul]

/-- The chain rule for a linear change of the variables. -/
theorem fderiv_comp_mulVec {A : Matrix (Fin m) (Fin m) ℂ} (hφ : DifferentiableAt ℝ φ (A *ᵥ z))
    (v : Fin m → ℂ) : fderiv ℝ (fun w => φ (A *ᵥ w)) z v = fderiv ℝ φ (A *ᵥ z) (A *ᵥ v) := by
  let L : (Fin m → ℂ) →L[ℝ] Fin m → ℂ :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).restrictScalars ℝ
  exact congrArg (fun M : (Fin m → ℂ) →L[ℝ] ℂ => M v)
    (HasFDerivAt.comp z (f := L) hφ.hasFDerivAt L.hasFDerivAt).fderiv

/-- The operator commutes with the linear changes of the variables that preserve its
coefficients. -/
theorem polynomialOperator_comp {A : Matrix (Fin m) (Fin m) ℂ}
    (hq : ∀ a b, MvPolynomial.eval (A *ᵥ z) (q a b) =
      ∑ a', ∑ b', A a a' * A b b' * MvPolynomial.eval z (q a' b'))
    (hφ : ContDiffAt ℝ ∞ φ (A *ᵥ z)) :
    polynomialOperator q (fun w => φ (A *ᵥ w)) z = polynomialOperator q φ (A *ᵥ z) := by
  let L : (Fin m → ℂ) →L[ℂ] Fin m → ℂ := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ a, L (Pi.single a 1) = fun a' => A a' a := fun a => by
    change A *ᵥ Pi.single a 1 = _
    rw [Matrix.mulVec_single_one]
    rfl
  have h1 : ∀ a b, dHol (Pi.single a 1) (dHol (Pi.single b 1) fun w => φ (A *ᵥ w)) z =
      ∑ a', ∑ b', A a' a * A b' b * dHol (Pi.single a' 1) (dHol (Pi.single b' 1) φ) (A *ᵥ z) := by
    intro a b
    have h2 : dHol (L (Pi.single b 1)) φ = fun w => ∑ b', A b' b • dHol (Pi.single b' 1) φ w :=
      funext fun w => by rw [dHol_eq_sum, hL]
    have hd : ∀ b' ∈ Finset.univ, DifferentiableAt ℝ
        (fun w => A b' b • dHol (Pi.single b' 1) φ w) (A *ᵥ z) := fun b' _ =>
      ((contDiffAt_wirtinger hφ _ _).differentiableAt (by simp)).const_smul (A b' b)
    refine (wirtinger_wirtinger_comp L hφ _ _ _ _).trans ?_
    change dHol (L (Pi.single a 1)) (dHol (L (Pi.single b 1)) φ) (A *ᵥ z) = _
    rw [dHol_eq_sum, hL, h2]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [dHol, wirtinger_sum hd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [wirtinger_const_smul _ ((contDiffAt_wirtinger hφ _ _).differentiableAt (by simp)),
      smul_smul, smul_eq_mul]
  simp only [polynomialOperator, h1, hq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

/-- The operator on the product with the square of a function that vanishes at the point. -/
theorem polynomialOperator_sq_mul (hf : ContDiffAt ℝ ∞ f z) (hφ : ContDiffAt ℝ ∞ φ z)
    (h0 : f z = 0) : polynomialOperator q (fun w => f w * (f w * φ w)) z =
      2 * (∑ a, ∑ b, MvPolynomial.eval z (q a b) * dHol (Pi.single a 1) f z *
        dHol (Pi.single b 1) f z) * φ z := by
  simp only [polynomialOperator, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [dHol, dHol, wirtinger_wirtinger_mul hf (hf.mul hφ), wirtinger_mul (hf.differentiableAt
    (by simp)) (hφ.differentiableAt (by simp)), wirtinger_mul (hf.differentiableAt
    (by simp)) (hφ.differentiableAt (by simp)), h0]
  ring

/-- The operator kills the products with three functions that vanish at the point. -/
theorem polynomialOperator_mul_mul_mul (hf : ContDiffAt ℝ ∞ f z) (hf' : ContDiffAt ℝ ∞ f' z)
    (hf'' : ContDiffAt ℝ ∞ f'' z) (hφ : ContDiffAt ℝ ∞ φ z) (h0 : f z = 0) (h0' : f' z = 0)
    (h0'' : f'' z = 0) :
    polynomialOperator q (fun w => f w * (f' w * (f'' w * φ w))) z = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  unfold dHol
  rw [wirtinger_wirtinger_mul hf (hf'.mul (hf''.mul hφ)), wirtinger_mul
    (hf'.differentiableAt (by simp)) ((hf''.mul hφ).differentiableAt (by simp)), wirtinger_mul
    (hf'.differentiableAt (by simp)) ((hf''.mul hφ).differentiableAt (by simp)), h0, h0', h0'']
  ring

/-- The operator preserves the functions that are holomorphic near the point. -/
theorem differentiableAt_polynomialOperator (hφ : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ φ w)
    (h : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ φ w) : DifferentiableAt ℂ (polynomialOperator q φ) z := by
  refine DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    (hasFDerivAt_eval (q a b) z).differentiableAt.mul (differentiableAt_dHol
      (contDiffAt_wirtinger hφ.self_of_nhds _ _) ?_ _)
  filter_upwards [hφ, eventually_eventually_nhds.2 h] with w hw hw'
  exact differentiableAt_dHol hw hw' _

end Coordinates

end FurtherTheory.Faithful

end
