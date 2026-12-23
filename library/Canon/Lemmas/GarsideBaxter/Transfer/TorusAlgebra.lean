/-
The algebra of Laurent polynomials on the torus and a generic point of the torus.
-/
import Canon.Lemmas.RootSystem.FiniteType
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Laurent polynomials on the torus, and a generic point

A point `v` of the torus over a field gives the values `v^y = ∏ v_i^{y_i}` of the weights and so
the evaluation of the algebra of the weight lattice.  A Laurent polynomial is a monomial times a
polynomial; hence it is determined by its values at the points over `ℂ`, and it is nonzero wherever
some polynomial is.  Over an algebraically closed field with algebraically independent elements
`y_i` there is a generic point with `v^{-α_i} = y_i`.

## Main declarations

* `GarsideBaxter.Transfer.torusEval`: the evaluation at a point of the torus.
* `GarsideBaxter.Transfer.exists_shift`: a monomial times a Laurent polynomial is a polynomial.
* `GarsideBaxter.Transfer.torusAlgebra_ext`, `exists_eval_polynomial`: Laurent polynomials at
  complex points.
* `GarsideBaxter.Transfer.exists_genericPoint`: the generic point.
-/

open QuantumGroup

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I]

variable (I) in
/-- The group algebra of the weight lattice: Laurent polynomials in the `u_i`. -/
abbrev TorusAlgebra : Type := AddMonoidAlgebra ℂ (I → ℤ)

variable {F : Type*} [CommRing F]

/-- The value `v^y = ∏ v_i^{y_i}` of a weight at a point of the torus. -/
def weightValue (v : I → Fˣ) : Multiplicative (I → ℤ) →* F where
  toFun y := ((∏ i, v i ^ Multiplicative.toAdd y i : Fˣ) : F)
  map_one' := by simp
  map_mul' y z := by simp [zpow_add, Finset.prod_mul_distrib]

variable [Algebra ℂ F]

/-- The evaluation of a Laurent polynomial at a point of the torus. -/
noncomputable def torusEval (v : I → Fˣ) : TorusAlgebra I →ₐ[ℂ] F :=
  AddMonoidAlgebra.lift ℂ F (I → ℤ) (weightValue v)

/-- The evaluation of a monomial. -/
theorem torusEval_single (v : I → Fˣ) (y : I → ℤ) (c : ℂ) :
    torusEval v (AddMonoidAlgebra.single y c) = c • ((∏ i, v i ^ y i : Fˣ) : F) := by
  simp [torusEval, weightValue, AddMonoidAlgebra.lift_single]

/-- The coordinate `u_i` as a Laurent polynomial. -/
noncomputable def coordUnit [DecidableEq I] (i : I) : (TorusAlgebra I)ˣ where
  val := AddMonoidAlgebra.single (Pi.single i 1) 1
  inv := AddMonoidAlgebra.single (-Pi.single i 1) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl

variable [DecidableEq I]

omit [Fintype I] in
/-- The powers of a coordinate are monomials. -/
theorem coe_coordUnit_pow (i : I) (k : ℕ) : (coordUnit i : TorusAlgebra I) ^ k =
    AddMonoidAlgebra.single (Pi.single i (k : ℤ)) 1 := by
  simp [coordUnit, AddMonoidAlgebra.single_pow, ← Pi.single_smul]

/-- The evaluation of a coordinate. -/
theorem torusEval_coordUnit (v : I → Fˣ) (i : I) :
    torusEval v (coordUnit i : TorusAlgebra I) = (v i : F) := by
  rw [show (coordUnit i : TorusAlgebra I) = AddMonoidAlgebra.single (Pi.single i 1) 1 from rfl,
    torusEval_single, one_smul]
  congr 1
  exact (Finset.prod_eq_single i (fun j _ hj => by simp [hj]) fun h =>
    absurd (Finset.mem_univ i) h).trans (by simp)

/-- A Laurent polynomial times a monomial is a polynomial. -/
theorem exists_shift (f : TorusAlgebra I) : ∃ (n : I → ℕ) (p : MvPolynomial I ℂ),
    MvPolynomial.aeval (fun i => (coordUnit i : TorusAlgebra I)) p =
      (∏ i, (coordUnit i : TorusAlgebra I) ^ n i) * f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨n, p, hp⟩ := hf
    obtain ⟨m, r, hr⟩ := hg
    refine ⟨n + m, p * ∏ i, MvPolynomial.X i ^ m i + r * ∏ i, MvPolynomial.X i ^ n i, ?_⟩
    simp only [map_add, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, hp, hr,
      Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring
  | single y c =>
    refine ⟨fun i => (-y i).toNat,
      MvPolynomial.C c * ∏ i, MvPolynomial.X i ^ (y i).toNat, ?_⟩
    simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      coe_coordUnit_pow, AddMonoidAlgebra.prod_single, Finset.prod_const_one,
      Finset.univ_sum_single, AddMonoidAlgebra.single_mul_single]
    rw [show algebraMap ℂ (TorusAlgebra I) c = AddMonoidAlgebra.single 0 c from rfl,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one, one_mul]
    congr 1
    funext i
    simp only [Pi.add_apply]
    omega

/-- The polynomial of a shift at a point. -/
theorem eval_shift {f : TorusAlgebra I} {n : I → ℕ} {p : MvPolynomial I ℂ}
    (hp : MvPolynomial.aeval (fun i => (coordUnit i : TorusAlgebra I)) p =
      (∏ i, (coordUnit i : TorusAlgebra I) ^ n i) * f) (v : I → Fˣ) :
    MvPolynomial.aeval (fun i => (v i : F)) p = (∏ i, (v i : F) ^ n i) * torusEval v f := by
  have h := congrArg (torusEval v) hp
  simpa [MvPolynomial.comp_aeval_apply, map_prod, torusEval_coordUnit] using h

/-- The evaluation at a point whose coordinates are algebraically independent is injective. -/
theorem torusEval_injective {v : I → Fˣ}
    (h : Function.Injective (MvPolynomial.aeval (R := ℂ) fun i => (v i : F))) :
    Function.Injective (torusEval v) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, p, hp⟩ := exists_shift f
  have hp0 : p = 0 := h (by rw [eval_shift hp v, hf, mul_zero, map_zero])
  rw [hp0, map_zero] at hp
  exact (∏ i, coordUnit i ^ n i).isUnit.mul_right_eq_zero.1
    (by simpa [Units.coe_prod] using hp.symm)

/-- A Laurent polynomial that vanishes at every complex point of the torus is zero. -/
theorem torusAlgebra_ext {f g : TorusAlgebra I}
    (h : ∀ u : I → ℂˣ, torusEval u f = torusEval u g) : f = g := by
  classical
  rw [← sub_eq_zero]
  obtain ⟨n, p, hp⟩ := exists_shift (f - g)
  have hp0 : p * ∏ i, MvPolynomial.X i = 0 := MvPolynomial.funext fun x => by
    rw [map_mul, map_prod, map_zero]
    by_cases hx : ∀ i, x i ≠ 0
    · have := eval_shift hp fun i => Units.mk0 (x i) (hx i)
      rw [map_sub, h, sub_self, mul_zero] at this
      simp only [Units.val_mk0, MvPolynomial.aeval_def] at this
      rw [show MvPolynomial.eval x p = 0 from this, zero_mul]
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hi))
  have hp' : p = 0 := (mul_eq_zero.1 hp0).resolve_right
    (Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i)
  -- evaluate at the coordinates, seen in the field of rational functions
  let K := FractionRing (MvPolynomial I ℂ)
  let v : I → Kˣ := fun i => Units.mk0 (algebraMap (MvPolynomial I ℂ) K (MvPolynomial.X i))
    (by simp)
  have hv : Function.Injective (MvPolynomial.aeval (R := ℂ) fun i => (v i : K)) := by
    have : (MvPolynomial.aeval (R := ℂ) fun i => (v i : K)) =
        IsScalarTower.toAlgHom ℂ (MvPolynomial I ℂ) K := by
      ext i
      simp [v]
    rw [this]
    exact IsFractionRing.injective (MvPolynomial I ℂ) K
  refine (injective_iff_map_eq_zero _).1 (torusEval_injective hv) _ ?_
  have := eval_shift hp v
  rw [hp', map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left
    (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (v i).ne_zero)

/-- A nonzero Laurent polynomial does not vanish where some nonzero polynomial does not. -/
theorem exists_eval_polynomial {f : TorusAlgebra I} (hf : f ≠ 0) :
    ∃ P : MvPolynomial I ℂ, P ≠ 0 ∧ ∀ u : I → ℂˣ,
      MvPolynomial.eval (fun i => (u i : ℂ)) P ≠ 0 → torusEval u f ≠ 0 := by
  obtain ⟨n, p, hp⟩ := exists_shift f
  have hval : ∀ u : I → ℂˣ, MvPolynomial.eval (fun i => (u i : ℂ)) p =
      (∏ i, (u i : ℂ) ^ n i) * torusEval u f := eval_shift hp
  refine ⟨p, fun h => hf (torusAlgebra_ext fun u => ?_), fun u hu h => hu ?_⟩
  · have := hval u
    rw [h, map_zero] at this
    rw [map_zero]
    exact (mul_eq_zero.1 this.symm).resolve_left
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (u i).ne_zero)
  · rw [hval u, h, mul_zero]

section generic

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω]

omit [Fintype I] [DecidableEq I] [IsAlgClosed Ω] in
/-- Roots of algebraically independent elements are algebraically independent. -/
theorem aeval_injective_of_pow {N : ℕ} (hN : 0 < N) {r : I → Ω} {y : I → Ω}
    (hy : Function.Injective (MvPolynomial.aeval (R := ℂ) y)) (hr : ∀ i, r i ^ N = y i) :
    Function.Injective (MvPolynomial.aeval (R := ℂ) r) := by
  classical
  let ex : MvPolynomial I ℂ →ₐ[ℂ] MvPolynomial I ℂ :=
    MvPolynomial.aeval fun i => MvPolynomial.X i ^ N
  let _ : Algebra (MvPolynomial I ℂ) (MvPolynomial I ℂ) := ex.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial I ℂ) (MvPolynomial I ℂ) := by
    refine ⟨fun p => ?_⟩
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : (MvPolynomial.C c : MvPolynomial I ℂ) =
          algebraMap (MvPolynomial I ℂ) (MvPolynomial I ℂ) (MvPolynomial.C c) := by
        change _ = ex _
        simp [ex]
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq => exact hp.add hq
    | mul_X p i hp =>
      refine hp.mul (IsIntegral.of_pow hN ?_)
      have : (MvPolynomial.X i ^ N : MvPolynomial I ℂ) =
          algebraMap (MvPolynomial I ℂ) (MvPolynomial I ℂ) (MvPolynomial.X i) := by
        change _ = ex _
        simp [ex]
      rw [this]
      exact isIntegral_algebraMap
  rw [RingHom.injective_iff_ker_eq_bot]
  refine Ideal.eq_bot_of_comap_eq_bot (R := MvPolynomial I ℂ) (eq_bot_iff.2 fun p hp => ?_)
  have hcomp : (MvPolynomial.aeval r).comp ex = MvPolynomial.aeval (R := ℂ) y := by
    ext i
    simp [ex, hr]
  exact hy (by
    rw [map_zero, ← hcomp]
    exact RingHom.mem_ker.1 (Ideal.mem_comap.1 hp))

omit [Fintype I] [IsAlgClosed Ω] [Algebra ℂ Ω] [DecidableEq I] in
/-- A power with a sum as exponent is the product of the powers. -/
private theorem zpow_finsetSum {G : Type*} [CommGroup G] (a : G) (s : Finset I) (f : I → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i :=
  map_prod (zpowersHom G a) (fun i => Multiplicative.ofAdd (f i)) s

/-- **A generic point of the torus.** Over an algebraically closed field with algebraically
independent elements `y_i` there is a point with `v^{-α_i} = y_i` at which evaluation of Laurent
polynomials is injective. -/
theorem exists_genericPoint {C : CartanDatum I} (hC : C.IsFiniteType) {y : I → Ω}
    (hy : Function.Injective (MvPolynomial.aeval (R := ℂ) y)) :
    ∃ v : I → Ωˣ, Function.Injective (torusEval v) ∧
      ∀ ν : I → ℤ, ((∏ i, v i ^ C.toWeight ν i : Ωˣ) : Ω) = ∏ i, y i ^ (-ν i) := by
  have hdet : C.cartan.det ≠ 0 := fun h => by
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine hw (hC.toWeight_injective ?_)
    funext i
    rw [C.toWeight_zero, C.toWeight_apply]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hw0 i
  set d := C.cartan.det
  have hN : 0 < d.natAbs := Int.natAbs_pos.2 hdet
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (y i) hN
  have hr0 : ∀ i, r i ≠ 0 := fun i h => by
    have h1 : MvPolynomial.aeval (R := ℂ) y (MvPolynomial.X i) = 0 := by
      rw [MvPolynomial.aeval_X, ← hr i, h, zero_pow hN.ne']
    exact MvPolynomial.X_ne_zero i (hy (h1.trans (map_zero _).symm))
  have hΛ : Function.Injective (torusEval fun i => Units.mk0 (r i) (hr0 i)) :=
    torusEval_injective (aeval_injective_of_pow hN hy hr)
  set w : I → Ωˣ := fun i => Units.mk0 (r i) (hr0 i)
  -- the linear change of variables
  let M : (I → ℤ) →+ (I → ℤ) :=
    { toFun := fun x => -(d.sign : ℤ) • C.cartan.adjugate.mulVec x
      map_zero' := by simp
      map_add' := fun a b => by rw [Matrix.mulVec_add, smul_add] }
  have hM : ∀ x i, M x i = ∑ j, -(d.sign : ℤ) * C.cartan.adjugate i j * x j := fun x i => by
    simp [M, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hroot : ∀ ν, M (C.toWeight ν) = fun i => -(d.natAbs : ℤ) * ν i := by
    intro ν
    have h1 : C.toWeight ν = C.cartan.mulVec ν := funext fun i => by
      simp [C.toWeight_apply, Matrix.mulVec, dotProduct, mul_comm]
    funext i
    change (-(d.sign : ℤ) • C.cartan.adjugate.mulVec (C.toWeight ν)) i = _
    rw [h1, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, neg_mul,
      Int.sign_mul_self_eq_natAbs]
  have hMinj : Function.Injective M := by
    refine (injective_iff_map_eq_zero M).2 fun x hx => ?_
    have h1 : C.cartan.mulVec (C.cartan.adjugate.mulVec x) = 0 := by
      have : C.cartan.adjugate.mulVec x = 0 :=
        (smul_eq_zero.1 hx).resolve_left
          (neg_ne_zero.2 fun h => hdet (Int.sign_eq_zero_iff_zero.1 h))
      rw [this, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    exact (smul_eq_zero.1 h1).resolve_left hdet
  refine ⟨fun i => ∏ k, w k ^ M (Pi.single i 1) k, ?_, fun ν => ?_⟩
  · have key : torusEval (fun i => ∏ k, w k ^ M (Pi.single i 1) k) =
        (torusEval w).comp (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ M) := by
      refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (by ext)
      simp only [AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single, torusEval_single]
      congr 2
      simp only [← Finset.prod_zpow, ← zpow_mul]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_finsetSum]
      congr 1
      simp [hM, Pi.single_apply]
    rw [key]
    exact hΛ.comp (AddMonoidAlgebra.mapDomain_injective hMinj)
  · have h1 : (∏ i, (∏ k, w k ^ M (Pi.single i 1) k) ^ C.toWeight ν i) =
        ∏ k, w k ^ M (C.toWeight ν) k := by
      simp only [← Finset.prod_zpow, ← zpow_mul]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_finsetSum]
      congr 1
      simp [hM, Pi.single_apply, mul_comm]
    rw [h1, hroot, Units.coe_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← hr k, ← zpow_natCast, ← zpow_mul, mul_neg,
      ← neg_mul]

end generic

end GarsideBaxter.Transfer
