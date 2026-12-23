import Canon.Published2.QuantumTorus.TwoVariable
import Canon.Lemmas.QuantumTorus.Presentation
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The quantum torus in two variables: relation, universal property, expansions

## Main results

* `Published2.QuantumTorus.TwoVariable.L_mul_M`: the relation `L M = q M L`.
* `Published2.QuantumTorus.TwoVariable.M_zpow_mul_L_zpow`: the monomial `M ^ b L ^ a` is the basis
  vector of `(a, b)`.
* `Published2.QuantumTorus.TwoVariable.lift`: the algebra map out of the quantum torus given by two
  units `u`, `v` with `u v = q v u`.
* `Published2.QuantumTorus.TwoVariable.term_mul_term`: the product of `a(M) L ^ k` and `b(M) L ^ l`.
* `Published2.QuantumTorus.TwoVariable.expansion`: the expansions `∑ a_k(M) L ^ k`, as a linear
  isomorphism.
-/

namespace Published2.QuantumTorus.TwoVariable

open scoped LaurentPolynomial
open Skein.QuantumTorus LaurentPolynomial

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- The form of the quantum torus in two variables sends `(a, b)` and `(c, d)` to `a d`. -/
theorem form_apply (a b : ℤ × ℤ) :
    ((AddMonoidHom.mul.comp (AddMonoidHom.fst ℤ ℤ)).compl₂ (AddMonoidHom.snd ℤ ℤ)) a b =
      a.1 * b.2 :=
  rfl

/-- The power `k` of the generator `L` is the basis vector of `(k, 0)`. -/
theorem L_zpow (k : ℤ) : ((L q ^ k : (TwoVariable R q)ˣ) : TwoVariable R q) = e q _ (k, 0) := by
  rw [L, eUnit_zpow _ (by rw [form_apply, mul_zero]), coe_eUnit]
  simp

/-- The power `k` of the generator `M` is the basis vector of `(0, k)`. -/
theorem M_zpow (k : ℤ) : ((M q ^ k : (TwoVariable R q)ˣ) : TwoVariable R q) = e q _ (0, k) := by
  rw [M, eUnit_zpow _ (by rw [form_apply, zero_mul]), coe_eUnit]
  simp

/-- The monomial `M ^ b L ^ a` is the basis vector of `(a, b)`. -/
theorem M_zpow_mul_L_zpow (a b : ℤ) :
    ((M q ^ b * L q ^ a : (TwoVariable R q)ˣ) : TwoVariable R q) = e q _ (a, b) := by
  rw [Units.val_mul, M_zpow, L_zpow, e_mul_e, form_apply, zero_mul, zpow_zero, Units.val_one,
    one_smul, Prod.mk_add_mk, zero_add, add_zero]

/-- The relation of the quantum torus in two variables: `L M = q M L`. -/
theorem L_mul_M : (L q * M q : TwoVariable R q) = (q : R) • (M q * L q : TwoVariable R q) := by
  have h1 : (L q : TwoVariable R q) = e q _ (1, 0) := rfl
  have h2 : (M q : TwoVariable R q) = e q _ (0, 1) := rfl
  rw [h1, h2, e_mul_e, e_mul_e, form_apply, form_apply, mul_one, zpow_one, mul_zero, zpow_zero,
    Units.val_one, one_smul, add_comm]

section Lift

variable {B : Type*} [Ring B] [Algebra R B]

/-- The universal property of the quantum torus in two variables: two units `u`, `v` of an
`R`-algebra with `u v = q v u` give an algebra map that sends `L` to `u` and `M` to `v`. -/
noncomputable def lift (u v : Bˣ) (h : (u * v : B) = (q : R) • (v * u : B)) :
    TwoVariable R q →ₐ[R] B :=
  Skein.QuantumTorus.lift (fun a => ((v ^ a.2 * u ^ a.1 : Bˣ) : B))
    (fun a b => by
      have h1 := zpow_mul_zpow_of_mul q u v 1 (by rwa [zpow_one]) a.1 b.2
      rw [mul_one] at h1
      have h2 : ((v ^ a.2 * u ^ a.1 : Bˣ) : B) * ((v ^ b.2 * u ^ b.1 : Bˣ) : B) =
          (v ^ a.2 : Bˣ) * (((u ^ a.1 : Bˣ) : B) * ((v ^ b.2 : Bˣ) : B)) * (u ^ b.1 : Bˣ) := by
        simp only [Units.val_mul, mul_assoc]
      have h3 : ((v ^ (a + b).2 * u ^ (a + b).1 : Bˣ) : B) =
          (v ^ a.2 : Bˣ) * (((v ^ b.2 : Bˣ) : B) * ((u ^ a.1 : Bˣ) : B)) * (u ^ b.1 : Bˣ) := by
        rw [Prod.fst_add, Prod.snd_add, zpow_add, zpow_add]
        simp only [Units.val_mul, mul_assoc]
      rw [h2, h1, h3, form_apply, mul_smul_comm, smul_mul_assoc])
    (by simp)

/-- The map `lift u v` sends the monomial `M ^ b L ^ a` to `v ^ b u ^ a`. -/
theorem lift_e (u v : Bˣ) (h : (u * v : B) = (q : R) • (v * u : B)) (a : ℤ × ℤ) :
    lift u v h (e q _ a) = ((v ^ a.2 * u ^ a.1 : Bˣ) : B) :=
  Skein.QuantumTorus.lift_e _ _ _ a

/-- The map `lift u v` sends `L` to `u`. -/
theorem lift_L (u v : Bˣ) (h : (u * v : B) = (q : R) • (v * u : B)) :
    lift u v h (L q : TwoVariable R q) = u :=
  (lift_e u v h (1, 0)).trans (by simp)

/-- The map `lift u v` sends `M` to `v`. -/
theorem lift_M (u v : Bˣ) (h : (u * v : B) = (q : R) • (v * u : B)) :
    lift u v h (M q : TwoVariable R q) = v :=
  (lift_e u v h (0, 1)).trans (by simp)

/-- Two algebra maps out of the quantum torus in two variables that agree on `L` and `M` are
equal. -/
theorem algHom_ext {f g : TwoVariable R q →ₐ[R] B}
    (hL : f (L q : TwoVariable R q) = g (L q : TwoVariable R q))
    (hM : f (M q : TwoVariable R q) = g (M q : TwoVariable R q)) : f = g := by
  have key : ∀ x : (TwoVariable R q)ˣ, f x = g x → ∀ k : ℤ,
      f ((x ^ k : (TwoVariable R q)ˣ) : TwoVariable R q) =
        g ((x ^ k : (TwoVariable R q)ˣ) : TwoVariable R q) := by
    intro x hx k
    have h : Units.map (f : TwoVariable R q →* B) x = Units.map (g : TwoVariable R q →* B) x :=
      Units.ext hx
    have h1 := congrArg (fun y : Bˣ => ((y ^ k : Bˣ) : B)) h
    simp only [← map_zpow] at h1
    exact h1
  refine Skein.QuantumTorus.algHom_ext fun a => ?_
  rw [← M_zpow_mul_L_zpow a.1 a.2, Units.val_mul, map_mul, map_mul, key _ hL, key _ hM]

end Lift

/-- The element `a(M) L ^ k` for a monomial `a = r T ^ n`. -/
theorem term_C_mul_T (r : R) (n k : ℤ) : term q (C r * T n) k = r • e q _ (k, n) := by
  rw [term, smeval_C_mul_T_n, smul_mul_assoc, ← Units.val_mul, M_zpow_mul_L_zpow]

/-- The element `a(M) L ^ k` is additive in the coefficient `a`. -/
theorem term_add (a b : R[T;T⁻¹]) (k : ℤ) : term q (a + b) k = term q a k + term q b k := by
  rw [term, smeval_add, add_mul]
  rfl

/-- The unit `u T` of the ring of Laurent polynomials, for a unit `u` of `R`: the value of a Laurent
polynomial `b` at it is `b(u T)`. -/
noncomputable def scaledVariable (u : Rˣ) : (R[T;T⁻¹])ˣ where
  val := C (u : R) * T 1
  inv := C ((u⁻¹ : Rˣ) : R) * T (-1)
  val_inv := by
    rw [mul_mul_mul_comm, ← map_mul, ← T_add, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      map_one, one_mul, add_neg_cancel, T_zero]
  inv_val := by
    rw [mul_mul_mul_comm, ← map_mul, ← T_add, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      map_one, one_mul, neg_add_cancel, T_zero]

/-- The power `n` of the unit `u T`. -/
theorem scaledVariable_zpow (u : Rˣ) (n : ℤ) :
    ((scaledVariable u ^ n : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = C ((u ^ n : Rˣ) : R) * T n := by
  have hT : ∀ m : ℤ, (((isUnit_T (R := R) 1).unit ^ m : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = T m := by
    intro m
    induction m using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, T_zero]
    | succ m ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
    | pred m ih =>
      rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, T_add]
      congr 1
      exact Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero])
  have h : scaledVariable u =
      Units.map (C : R →+* R[T;T⁻¹]).toMonoidHom u * (isUnit_T (R := R) 1).unit :=
    Units.ext rfl
  rw [h, mul_zpow, Units.val_mul, hT, ← map_zpow]
  rfl

/-- The product of two elements `a(M) L ^ k` and `b(M) L ^ l` is `a(M) b(q ^ k M) L ^ (k + l)`. -/
theorem term_mul_term (a b : R[T;T⁻¹]) (k l : ℤ) :
    term q a k * term q b l = term q (a * b.smeval (scaledVariable (q ^ k))) (k + l) := by
  induction b using LaurentPolynomial.induction_on' with
  | add b c hb hc => rw [term_add, mul_add, hb, hc, smeval_add, mul_add, term_add]
  | C_mul_T m s =>
    induction a using LaurentPolynomial.induction_on' with
    | add a c ha hc => rw [term_add, add_mul, ha, hc, add_mul, term_add]
    | C_mul_T n r =>
      have h : C r * T n * ((C s * T m : R[T;T⁻¹]).smeval (scaledVariable (q ^ k))) =
          C (r * (s * ((q ^ (k * m) : Rˣ) : R))) * T (n + m) := by
        rw [smeval_C_mul_T_n, scaledVariable_zpow, smul_eq_C_mul, ← zpow_mul, T_add]
        simp only [map_mul]
        ring
      rw [h, term_C_mul_T, term_C_mul_T, term_C_mul_T, smul_mul_smul_comm, e_mul_e, form_apply,
        smul_smul, mul_assoc, Prod.mk_add_mk]

/-- The element `a(M) L ^ k` is linear in the coefficient `a`. -/
noncomputable def termLinearMap (q : Rˣ) (k : ℤ) : R[T;T⁻¹] →ₗ[R] TwoVariable R q :=
  (LinearMap.mulRight R ((L q ^ k : (TwoVariable R q)ˣ) : TwoVariable R q)).comp (leval R (M q))

/-- The values of `termLinearMap`. -/
theorem termLinearMap_apply (k : ℤ) (a : R[T;T⁻¹]) : termLinearMap q k a = term q a k :=
  rfl

/-- The expansion `∑ a_k(M) L ^ k`: the linear isomorphism from the finitely supported families of
Laurent polynomials `a_k` onto the quantum torus in two variables that sends a family to the sum of
the elements `a_k(M) L ^ k`. -/
noncomputable def expansion (q : Rˣ) : (ℤ →₀ R[T;T⁻¹]) ≃ₗ[R] TwoVariable R q :=
  (Finsupp.basis fun _ : ℤ => AddMonoidAlgebra.basis ℤ R).equiv
    (Skein.QuantumTorus.basis q
      ((AddMonoidHom.mul.comp (AddMonoidHom.fst ℤ ℤ)).compl₂ (AddMonoidHom.snd ℤ ℤ)))
    (Equiv.sigmaEquivProd ℤ ℤ)

/-- The expansion of a family is the sum of the elements `a_k(M) L ^ k`. -/
theorem expansion_apply (c : ℤ →₀ R[T;T⁻¹]) :
    expansion q c = c.sum fun k a => term q a k := by
  have h : (expansion q).toLinearMap = Finsupp.lsum R (termLinearMap q) := by
    refine (Finsupp.basis fun _ : ℤ => AddMonoidAlgebra.basis ℤ R).ext fun i => ?_
    rw [LinearEquiv.coe_coe, expansion, Module.Basis.equiv_apply, Finsupp.coe_basis]
    obtain ⟨k, n⟩ := i
    have h1 : AddMonoidAlgebra.basis ℤ R n = (C 1 * T n : R[T;T⁻¹]) := by
      rw [← single_eq_C_mul_T]
      simp [AddMonoidAlgebra.basis]
    simp only [Finsupp.lsum_single, h1, termLinearMap_apply, term_C_mul_T, one_smul]
    exact basis_apply _
  exact congrArg (fun f => f c) h

end Published2.QuantumTorus.TwoVariable
