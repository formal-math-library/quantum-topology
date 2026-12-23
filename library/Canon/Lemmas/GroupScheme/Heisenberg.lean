/-
The Heisenberg group as an affine group scheme: the commutative Hopf algebra of polynomials in
three variables with the comultiplication of upper unitriangular matrices, its tangent vectors at
the unit and their right-invariant and left-invariant vector fields.
-/
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.FinCases

/-!
# The Heisenberg group

The Heisenberg group over a commutative ring `R` is the group of the upper unitriangular
`3 × 3` matrices with entries `x`, `y` above the diagonal and `z` in the corner. It is a
noncommutative affine group scheme whose ring of functions is the polynomial ring `R[x, y, z]`:
a commutative Hopf algebra that is not cocommutative.

* `HeisenbergGroup.CoordRing R`: the ring `R[x, y, z]` with the Hopf algebra structure
  `Δ x = x ⊗ 1 + 1 ⊗ x`, `Δ y = y ⊗ 1 + 1 ⊗ y`, `Δ z = z ⊗ 1 + 1 ⊗ z + x ⊗ y`, counit
  `x, y, z ↦ 0` and antipode `x ↦ -x`, `y ↦ -y`, `z ↦ -z + x y`.
* `HeisenbergGroup.derivAt R i`: the tangent vector `f ↦ (∂f/∂X_i)(0)` at the unit; it has the
  Leibniz rule at the counit (`derivAt_mul`).
* `HeisenbergGroup.rightField D`, `leftField D`: the vector fields `(D ⊗ id) ∘ Δ` and
  `(id ⊗ D) ∘ Δ` of a linear form `D` on a bialgebra; they are derivations when `D` has the
  Leibniz rule at the counit (`rightField_mul`, `leftField_mul`).
* `HeisenbergGroup.rightField_derivAt_X_two`, `leftField_derivAt_X_two`: the right-invariant
  field of `∂_x` sends `z` to `y` and the left-invariant one sends it to `0`, so the two differ
  (`rightField_derivAt_zero_ne`), while those of the central direction `∂_z` are equal
  (`rightField_derivAt_two`).
-/

universe u

open TensorProduct

noncomputable section

namespace HeisenbergGroup

variable (R : Type u) [CommRing R]

/-- The ring `R[x, y, z]` of functions on the Heisenberg group, a copy of the polynomial ring in
three variables that carries its own comultiplication. -/
def CoordRing : Type u := MvPolynomial (Fin 3) R

/-- The ring structure of `R[x, y, z]`. -/
instance : CommRing (CoordRing R) := inferInstanceAs (CommRing (MvPolynomial (Fin 3) R))

/-- The algebra structure of `R[x, y, z]` over `R`. -/
instance : Algebra R (CoordRing R) := inferInstanceAs (Algebra R (MvPolynomial (Fin 3) R))

/-- The coordinate functions `x = X 0`, `y = X 1`, `z = X 2` of the Heisenberg group. -/
def X (i : Fin 3) : CoordRing R := (MvPolynomial.X i : MvPolynomial (Fin 3) R)

variable {R}

/-- Two algebra maps out of `R[x, y, z]` that agree on the three coordinates are equal. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra R B] {f g : CoordRing R →ₐ[R] B}
    (h : ∀ i, f (X R i) = g (X R i)) : f = g :=
  MvPolynomial.algHom_ext (σ := Fin 3) h

variable (R)

/-- The algebra map out of `R[x, y, z]` with given values at the three coordinates. -/
def lift {B : Type*} [CommSemiring B] [Algebra R B] (v : Fin 3 → B) : CoordRing R →ₐ[R] B :=
  MvPolynomial.aeval (σ := Fin 3) v

/-- The algebra map with given values sends the coordinate `X i` to the `i`-th value. -/
theorem lift_X {B : Type*} [CommSemiring B] [Algebra R B] (v : Fin 3 → B) (i : Fin 3) :
    lift R v (X R i) = v i :=
  MvPolynomial.aeval_X v i

/-- The comultiplication of the Heisenberg group: the product of upper unitriangular matrices,
`Δ x = x ⊗ 1 + 1 ⊗ x`, `Δ y = y ⊗ 1 + 1 ⊗ y`, `Δ z = z ⊗ 1 + 1 ⊗ z + x ⊗ y`. -/
def comulAlgHom : CoordRing R →ₐ[R] CoordRing R ⊗[R] CoordRing R :=
  lift R ![X R 0 ⊗ₜ 1 + 1 ⊗ₜ X R 0, X R 1 ⊗ₜ 1 + 1 ⊗ₜ X R 1,
    X R 2 ⊗ₜ 1 + 1 ⊗ₜ X R 2 + X R 0 ⊗ₜ X R 1]

/-- The counit of the Heisenberg group: the value at the unit matrix, `x, y, z ↦ 0`. -/
def counitAlgHom : CoordRing R →ₐ[R] R :=
  lift R fun _ => 0

/-- The antipode of the Heisenberg group: the inverse of an upper unitriangular matrix,
`x ↦ -x`, `y ↦ -y`, `z ↦ -z + x y`. -/
def antipodeAlgHom : CoordRing R →ₐ[R] CoordRing R :=
  lift R ![-X R 0, -X R 1, -X R 2 + X R 0 * X R 1]

/-- The bialgebra of functions on the Heisenberg group. -/
instance : Bialgebra R (CoordRing R) :=
  Bialgebra.ofAlgHom (comulAlgHom R) (counitAlgHom R)
    (by
      apply algHom_ext
      intro i
      fin_cases i <;>
        simp [comulAlgHom, lift_X, Algebra.TensorProduct.one_def, tmul_add, add_tmul] <;> abel)
    (by
      apply algHom_ext
      intro i
      fin_cases i <;> simp [comulAlgHom, counitAlgHom, lift_X])
    (by
      apply algHom_ext
      intro i
      fin_cases i <;> simp [comulAlgHom, counitAlgHom, lift_X])

/-- The Hopf algebra of functions on the Heisenberg group. -/
instance : HopfAlgebra R (CoordRing R) :=
  HopfAlgebra.ofAlgHom (antipodeAlgHom R)
    (by
      apply algHom_ext
      intro i
      fin_cases i <;>
        simp [Bialgebra.comulAlgHom, Bialgebra.counitAlgHom, Coalgebra.comul, Coalgebra.counit,
          comulAlgHom, counitAlgHom, antipodeAlgHom, lift_X])
    (by
      apply algHom_ext
      intro i
      fin_cases i <;>
        simp [Bialgebra.comulAlgHom, Bialgebra.counitAlgHom, Coalgebra.comul, Coalgebra.counit,
          comulAlgHom, counitAlgHom, antipodeAlgHom, lift_X])

/-- `Δ x = x ⊗ 1 + 1 ⊗ x`. -/
theorem comul_X_zero :
    Coalgebra.comul (R := R) (X R 0) = X R 0 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] X R 0 :=
  lift_X R _ 0

/-- `Δ y = y ⊗ 1 + 1 ⊗ y`. -/
theorem comul_X_one :
    Coalgebra.comul (R := R) (X R 1) = X R 1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] X R 1 :=
  lift_X R _ 1

/-- `Δ z = z ⊗ 1 + 1 ⊗ z + x ⊗ y`. -/
theorem comul_X_two :
    Coalgebra.comul (R := R) (X R 2) =
      X R 2 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] X R 2 + X R 0 ⊗ₜ[R] X R 1 :=
  lift_X R _ 2

/-- The three coordinates vanish at the unit. -/
theorem counit_X (i : Fin 3) : Coalgebra.counit (R := R) (X R i) = 0 :=
  lift_X R _ i

/-- `S x = -x`. -/
theorem antipode_X_zero : HopfAlgebra.antipode R (X R 0) = -X R 0 :=
  lift_X R _ 0

/-- `S y = -y`. -/
theorem antipode_X_one : HopfAlgebra.antipode R (X R 1) = -X R 1 :=
  lift_X R _ 1

/-- `S z = -z + x y`. -/
theorem antipode_X_two : HopfAlgebra.antipode R (X R 2) = -X R 2 + X R 0 * X R 1 :=
  lift_X R _ 2

section Field

variable {R} {A : Type*} [CommRing A] [Bialgebra R A]

/-- The vector field `(D ⊗ id) ∘ Δ` on a bialgebra `A` attached to a linear form `D` on `A`: the
right-invariant field of `D` when `A` is the ring of functions of a group and `D` a tangent
vector at the unit. -/
def rightField (D : A →ₗ[R] R) : A →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ D.rTensor A ∘ₗ Coalgebra.comul

/-- The vector field `(id ⊗ D) ∘ Δ` on a bialgebra `A` attached to a linear form `D` on `A`,
written as `(D ⊗ id)` after the exchange of the two factors: the left-invariant field of `D`. -/
def leftField (D : A →ₗ[R] R) : A →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ D.rTensor A ∘ₗ (TensorProduct.comm R A A).toLinearMap ∘ₗ
    Coalgebra.comul

/-- The right-invariant field of `D` is `f ↦ (D ⊗ id)(Δ f)`. -/
theorem rightField_apply (D : A →ₗ[R] R) (f : A) :
    rightField D f = TensorProduct.lid R A (D.rTensor A (Coalgebra.comul f)) :=
  rfl

/-- The left-invariant field of `D` is `f ↦ (D ⊗ id)(τ (Δ f))`, with `τ` the exchange of the two
factors. -/
theorem leftField_apply (D : A →ₗ[R] R) (f : A) :
    leftField D f =
      TensorProduct.lid R A (D.rTensor A (TensorProduct.comm R A A (Coalgebra.comul f))) :=
  rfl

/-- The Leibniz rule of `D ⊗ id` on `A ⊗ A` for a form `D` with the Leibniz rule at the counit. -/
theorem lid_rTensor_mul {D : A →ₗ[R] R}
    (hD : ∀ a b, D (a * b) = Coalgebra.counit a * D b + D a * Coalgebra.counit b)
    (u v : A ⊗[R] A) :
    TensorProduct.lid R A (D.rTensor A (u * v)) =
      TensorProduct.lid R A ((Coalgebra.counit (R := R) (A := A)).rTensor A u) *
          TensorProduct.lid R A (D.rTensor A v) +
        TensorProduct.lid R A (D.rTensor A u) *
          TensorProduct.lid R A ((Coalgebra.counit (R := R) (A := A)).rTensor A v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simp only [add_mul, map_add, hu, hu']; ring
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' => simp only [mul_add, map_add, hv, hv']; ring
    | tmul a' b' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, hD, add_smul, smul_mul_smul_comm]

/-- The right-invariant field of a form with the Leibniz rule at the counit is a derivation. -/
theorem rightField_mul {D : A →ₗ[R] R}
    (hD : ∀ a b, D (a * b) = Coalgebra.counit a * D b + D a * Coalgebra.counit b) (a b : A) :
    rightField D (a * b) = a * rightField D b + rightField D a * b := by
  rw [rightField_apply, Bialgebra.comul_mul, lid_rTensor_mul hD, Coalgebra.rTensor_counit_comul,
    Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul,
    one_smul]
  rfl

/-- The left-invariant field of a form with the Leibniz rule at the counit is a derivation. -/
theorem leftField_mul {D : A →ₗ[R] R}
    (hD : ∀ a b, D (a * b) = Coalgebra.counit a * D b + D a * Coalgebra.counit b) (a b : A) :
    leftField D (a * b) = a * leftField D b + leftField D a * b := by
  have hcomm : ∀ u v : A ⊗[R] A,
      TensorProduct.comm R A A (u * v) = TensorProduct.comm R A A u * TensorProduct.comm R A A v :=
    fun u v => map_mul (Algebra.TensorProduct.comm R A A) u v
  have hcounit : ∀ c : A, TensorProduct.lid R A
      ((Coalgebra.counit (R := R) (A := A)).rTensor A
        (TensorProduct.comm R A A (Coalgebra.comul c))) = c := by
    intro c
    have h1 : ∀ w : A ⊗[R] A, (Coalgebra.counit (R := R) (A := A)).rTensor A
        (TensorProduct.comm R A A w) =
        TensorProduct.comm R A R ((Coalgebra.counit (R := R) (A := A)).lTensor A w) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w w' hw hw' => simp only [map_add, hw, hw']
      | tmul a b => simp
    rw [h1, Coalgebra.lTensor_counit_comul, TensorProduct.comm_tmul, TensorProduct.lid_tmul,
      one_smul]
  rw [leftField_apply, Bialgebra.comul_mul, hcomm, lid_rTensor_mul hD, hcounit, hcounit]
  rfl

end Field

/-- The derivative at the unit of the Heisenberg group in the direction of the `i`-th coordinate:
the form `f ↦ (∂f/∂X_i)(0)` on `R[x, y, z]`. -/
def derivAt (i : Fin 3) : CoordRing R →ₗ[R] R :=
  (MvPolynomial.aeval (σ := Fin 3) (fun _ => (0 : R))).toLinearMap ∘ₗ
    (MvPolynomial.pderiv (R := R) i).toLinearMap

/-- The derivative at the unit in the direction `i` of the coordinate `X j` is `1` for `i = j`
and `0` otherwise. -/
theorem derivAt_X (i j : Fin 3) : derivAt R i (X R j) = if i = j then 1 else 0 := by
  change MvPolynomial.aeval (σ := Fin 3) (fun _ => (0 : R))
    (MvPolynomial.pderiv (R := R) i (MvPolynomial.X j)) = _
  rw [MvPolynomial.pderiv_X]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- The derivative at the unit of the constant function `1` is `0`. -/
theorem derivAt_one (i : Fin 3) : derivAt R i 1 = 0 := by
  change MvPolynomial.aeval (σ := Fin 3) (fun _ => (0 : R))
    (MvPolynomial.pderiv (R := R) i 1) = _
  rw [Derivation.map_one_eq_zero, map_zero]

/-- The Leibniz rule at the origin of a partial derivative evaluated at the origin. -/
theorem aeval_zero_pderiv_mul (i : Fin 3) (a b : MvPolynomial (Fin 3) R) :
    MvPolynomial.aeval (fun _ => (0 : R)) (MvPolynomial.pderiv i (a * b)) =
      MvPolynomial.aeval (fun _ => (0 : R)) a *
          MvPolynomial.aeval (fun _ => (0 : R)) (MvPolynomial.pderiv i b) +
        MvPolynomial.aeval (fun _ => (0 : R)) (MvPolynomial.pderiv i a) *
          MvPolynomial.aeval (fun _ => (0 : R)) b := by
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  ring

/-- The derivative at the unit has the Leibniz rule at the counit: it is a tangent vector at the
unit of the Heisenberg group. -/
theorem derivAt_mul (i : Fin 3) (a b : CoordRing R) :
    derivAt R i (a * b) =
      Coalgebra.counit (R := R) a * derivAt R i b + derivAt R i a * Coalgebra.counit (R := R) b :=
  aeval_zero_pderiv_mul R i a b

/-- Two linear endomorphisms of `R[x, y, z]` with the Leibniz rule that agree on the three
coordinates are equal. -/
theorem linearMap_ext_of_leibniz {φ ψ : CoordRing R →ₗ[R] CoordRing R}
    (hφ : ∀ a b, φ (a * b) = a * φ b + φ a * b) (hψ : ∀ a b, ψ (a * b) = a * ψ b + ψ a * b)
    (h : ∀ i, φ (X R i) = ψ (X R i)) : φ = ψ := by
  have h1 : ∀ χ : CoordRing R →ₗ[R] CoordRing R,
      (∀ a b, χ (a * b) = a * χ b + χ a * b) → χ 1 = 0 := by
    intro χ hχ
    have h2 := hχ 1 1
    rw [mul_one, one_mul, mul_one] at h2
    exact left_eq_add.1 h2
  refine LinearMap.ext fun f => ?_
  refine MvPolynomial.induction_on (motive := fun f => φ f = ψ f) f ?_ ?_ ?_
  · intro a
    have ha : (MvPolynomial.C a : MvPolynomial (Fin 3) R) = a • (1 : CoordRing R) :=
      (Algebra.algebraMap_eq_smul_one a)
    rw [ha, map_smul, map_smul, h1 φ hφ, h1 ψ hψ]
  · intro p q hp hq
    exact (map_add φ p q).trans ((congrArg₂ (· + ·) hp hq).trans (map_add ψ p q).symm)
  · intro p i hp
    have hp' : ∀ q : CoordRing R, φ q = ψ q → φ (q * X R i) = ψ (q * X R i) := by
      intro q hq
      rw [hφ, hψ, hq, h i]
    exact hp' p hp

/-- The right-invariant fields on the coordinate `x`: `∂_x` gives `1`, the others `0`. -/
theorem rightField_derivAt_X_zero (i : Fin 3) :
    rightField (derivAt R i) (X R 0) = if i = 0 then 1 else 0 := by
  simp only [rightField_apply, comul_X_zero, map_add, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, derivAt_X, derivAt_one, zero_smul, add_zero]
  split_ifs <;> simp

/-- The right-invariant fields on the coordinate `y`: `∂_y` gives `1`, the others `0`. -/
theorem rightField_derivAt_X_one (i : Fin 3) :
    rightField (derivAt R i) (X R 1) = if i = 1 then 1 else 0 := by
  simp only [rightField_apply, comul_X_one, map_add, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, derivAt_X, derivAt_one, zero_smul, add_zero]
  split_ifs <;> simp

/-- The right-invariant fields on the coordinate `z`: `∂_z` gives `1` and `∂_x` gives `y`. -/
theorem rightField_derivAt_X_two (i : Fin 3) :
    rightField (derivAt R i) (X R 2) =
      (if i = 2 then 1 else 0) + if i = 0 then X R 1 else 0 := by
  simp only [rightField_apply, comul_X_two, map_add, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, derivAt_X, derivAt_one, zero_smul, add_zero]
  congr 1 <;> split_ifs <;> simp

/-- The left-invariant fields on the coordinate `x`: `∂_x` gives `1`, the others `0`. -/
theorem leftField_derivAt_X_zero (i : Fin 3) :
    leftField (derivAt R i) (X R 0) = if i = 0 then 1 else 0 := by
  simp only [leftField_apply, comul_X_zero, map_add, TensorProduct.comm_tmul,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul, derivAt_X, derivAt_one, zero_smul, zero_add]
  split_ifs <;> simp

/-- The left-invariant fields on the coordinate `y`: `∂_y` gives `1`, the others `0`. -/
theorem leftField_derivAt_X_one (i : Fin 3) :
    leftField (derivAt R i) (X R 1) = if i = 1 then 1 else 0 := by
  simp only [leftField_apply, comul_X_one, map_add, TensorProduct.comm_tmul,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul, derivAt_X, derivAt_one, zero_smul, zero_add]
  split_ifs <;> simp

/-- The left-invariant fields on the coordinate `z`: `∂_z` gives `1` and `∂_y` gives `x`. -/
theorem leftField_derivAt_X_two (i : Fin 3) :
    leftField (derivAt R i) (X R 2) =
      (if i = 2 then 1 else 0) + if i = 1 then X R 0 else 0 := by
  simp only [leftField_apply, comul_X_two, map_add, TensorProduct.comm_tmul,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul, derivAt_X, derivAt_one, zero_smul, zero_add]
  congr 1 <;> split_ifs <;> simp

/-- The coordinate `z` is central: the right-invariant and the left-invariant field of `∂_z` are
the same vector field on the Heisenberg group. -/
theorem rightField_derivAt_two : rightField (derivAt R 2) = leftField (derivAt R 2) := by
  refine linearMap_ext_of_leibniz R (rightField_mul (derivAt_mul R 2))
    (leftField_mul (derivAt_mul R 2)) fun i => ?_
  fin_cases i
  · exact (rightField_derivAt_X_zero R 2).trans (leftField_derivAt_X_zero R 2).symm
  · exact (rightField_derivAt_X_one R 2).trans (leftField_derivAt_X_one R 2).symm
  · refine (rightField_derivAt_X_two R 2).trans (Eq.trans ?_ (leftField_derivAt_X_two R 2).symm)
    simp

/-- The right-invariant and the left-invariant field of `∂_x` differ: on `z` the first is `y` and
the second is `0`; the Heisenberg group is not commutative. -/
theorem rightField_derivAt_zero_ne [Nontrivial R] :
    rightField (derivAt R 0) (X R 2) ≠ leftField (derivAt R 0) (X R 2) := by
  rw [rightField_derivAt_X_two, leftField_derivAt_X_two]
  have h : X R 1 ≠ 0 := MvPolynomial.X_ne_zero (1 : Fin 3)
  simpa using h

end HeisenbergGroup
