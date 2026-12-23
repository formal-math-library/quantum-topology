import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The linear Poisson structure on the additive group of the plane

`ℚ[u, v]`, with `u` and `v` primitive, is the coordinate ring of the group of the plane under
addition, and the bracket `{u, v} = u` makes it a Poisson group.

* `LinearPoissonGroup.bracket`: the bracket `u (∂ᵤ f ∂ᵥ g - ∂ᵥ f ∂ᵤ g)`.
* `LinearPoissonGroup.group`: the group.
* `LinearPoissonGroup.poisson`: its Poisson group structure.
-/

noncomputable section

open MvPolynomial TensorProduct

namespace LinearPoissonGroup

/-- The coordinate ring `ℚ[u, v]` of the plane. -/
abbrev Coord : Type := MvPolynomial (Fin 2) ℚ

/-- The comultiplication, making the two coordinates primitive. -/
def comulHom : Coord →ₐ[ℚ] Coord ⊗[ℚ] Coord :=
  aeval fun i => X i ⊗ₜ 1 + 1 ⊗ₜ X i

/-- The value at the origin. -/
def counitHom : Coord →ₐ[ℚ] ℚ := aeval fun _ => 0

/-- The bialgebra `ℚ[u, v]` with primitive coordinates. -/
@[reducible]
def bialgebra : Bialgebra ℚ Coord :=
  Bialgebra.ofAlgHom comulHom counitHom
    (by
      ext i
      simp [comulHom, Algebra.TensorProduct.one_def, add_tmul, tmul_add]
      abel)
    (by ext i; simp [comulHom, counitHom])
    (by ext i; simp [comulHom, counitHom])

attribute [local instance] bialgebra

theorem comul_X (i : Fin 2) :
    Coalgebra.comul (R := ℚ) (X i : Coord) = X i ⊗ₜ[ℚ] 1 + 1 ⊗ₜ X i := by
  change comulHom (X i) = _
  simp [comulHom]

theorem counit_X (i : Fin 2) : Coalgebra.counit (R := ℚ) (X i : Coord) = 0 := by
  change counitHom (X i) = _
  simp [counitHom]

/-- The Hopf algebra `ℚ[u, v]`, with antipode the negation of the coordinates. -/
@[reducible]
def hopf : HopfAlgebra ℚ Coord :=
  HopfAlgebra.ofAlgHom (aeval fun i => -X i)
    (by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp [Bialgebra.comulAlgHom, Bialgebra.counitAlgHom, comul_X, counit_X]
      erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
      simp)
    (by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp [Bialgebra.comulAlgHom, Bialgebra.counitAlgHom, comul_X, counit_X])

attribute [local instance] hopf

theorem rTensor_mul (D : Derivation ℚ Coord Coord) (F G : Coord ⊗[ℚ] Coord) :
    D.toLinearMap.rTensor Coord (F * G) =
      D.toLinearMap.rTensor Coord F * G + F * D.toLinearMap.rTensor Coord G := by
  induction F using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]; abel
  | tmul a b =>
    induction G using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]; abel
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
        Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
        add_tmul]
      rw [add_comm, mul_comm c (D a)]

theorem lTensor_mul (D : Derivation ℚ Coord Coord) (F G : Coord ⊗[ℚ] Coord) :
    D.toLinearMap.lTensor Coord (F * G) =
      D.toLinearMap.lTensor Coord F * G + F * D.toLinearMap.lTensor Coord G := by
  induction F using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]; abel
  | tmul a b =>
    induction G using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]; abel
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
        Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
        tmul_add]
      rw [add_comm, mul_comm d (D b)]

theorem rTensor_pderiv_comul (i : Fin 2) (f : Coord) :
    (pderiv i).toLinearMap.rTensor Coord (Coalgebra.comul (R := ℚ) f) =
      Coalgebra.comul (R := ℚ) (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h : Coalgebra.comul (R := ℚ) (C c : Coord) = C c ⊗ₜ[ℚ] 1 := by
      change comulHom (C c) = _
      rw [comulHom, aeval_C, Algebra.TensorProduct.algebraMap_apply]
      rfl
    simp [h]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [Bialgebra.comul_mul, rTensor_mul, hp, comul_X, Derivation.leibniz]
    simp only [map_add, LinearMap.rTensor_tmul, smul_eq_mul, Bialgebra.comul_mul, comul_X]
    rcases eq_or_ne j i with rfl | h
    · simp [← Algebra.TensorProduct.one_def]; ring
    · simp [pderiv_X_of_ne h]; ring

theorem lTensor_pderiv_comul (i : Fin 2) (f : Coord) :
    (pderiv i).toLinearMap.lTensor Coord (Coalgebra.comul (R := ℚ) f) =
      Coalgebra.comul (R := ℚ) (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h : Coalgebra.comul (R := ℚ) (C c : Coord) = C c ⊗ₜ[ℚ] 1 := by
      change comulHom (C c) = _
      rw [comulHom, aeval_C, Algebra.TensorProduct.algebraMap_apply]
      rfl
    simp [h]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [Bialgebra.comul_mul, lTensor_mul, hp, comul_X, Derivation.leibniz]
    simp only [map_add, LinearMap.lTensor_tmul, smul_eq_mul, Bialgebra.comul_mul, comul_X]
    rcases eq_or_ne j i with rfl | h
    · simp [← Algebra.TensorProduct.one_def]; ring
    · simp [pderiv_X_of_ne h]; ring

theorem pderiv_swap (f : Coord) : pderiv 1 (pderiv 0 f) = pderiv 0 (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hp]
    fin_cases j <;> simp [pderiv_X] <;> ring

/-- The bracket `u (∂ᵤ f ∂ᵥ g - ∂ᵥ f ∂ᵤ g)`. -/
def bracket : Coord →ₗ[ℚ] Coord →ₗ[ℚ] Coord :=
  ((LinearMap.mul ℚ Coord).compl₁₂ (pderiv 0).toLinearMap (pderiv 1).toLinearMap -
    (LinearMap.mul ℚ Coord).compl₁₂ (pderiv 1).toLinearMap (pderiv 0).toLinearMap).compr₂
      (LinearMap.mulLeft ℚ (X 0))

theorem bracket_apply (f g : Coord) :
    bracket f g = X 0 * (pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g) := rfl

theorem bracket_X : bracket (X 0) (X 1) = X 0 := by
  simp [bracket_apply, pderiv_X]

/-- The Poisson algebra `ℚ[u, v]`, `{u, v} = u`. -/
def algebra : PoissonAlgebra ℚ Coord where
  bracket := bracket
  bracket_self f := by rw [bracket_apply]; ring
  jacobi f g h := by
    simp only [bracket_apply, Derivation.leibniz, smul_eq_mul, map_sub, pderiv_X_self,
      pderiv_X_of_ne (zero_ne_one (α := Fin 2)), pderiv_swap]
    ring
  leibniz f g h := by
    simp only [bracket_apply, Derivation.leibniz, smul_eq_mul]
    ring

theorem tensorBracket_apply (F G : Coord ⊗[ℚ] Coord) :
    algebra.tensorBracket F G =
      (1 ⊗ₜ X 0) * ((pderiv 0).toLinearMap.lTensor Coord F * (pderiv 1).toLinearMap.lTensor Coord G -
          (pderiv 1).toLinearMap.lTensor Coord F * (pderiv 0).toLinearMap.lTensor Coord G) +
        (X 0 ⊗ₜ 1) *
          ((pderiv 0).toLinearMap.rTensor Coord F * (pderiv 1).toLinearMap.rTensor Coord G -
            (pderiv 1).toLinearMap.rTensor Coord F * (pderiv 0).toLinearMap.rTensor Coord G) := by
  induction F using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; ring
  | tmul a b =>
    induction G using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]; ring
    | tmul c d =>
      change (a * c) ⊗ₜ[ℚ] bracket b d + bracket a c ⊗ₜ[ℚ] (b * d) = _
      simp only [bracket_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
        Derivation.coeFn_coe, mul_sub,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, sub_tmul, tmul_sub]

/-- The Poisson Hopf algebra `ℚ[u, v]`, `{u, v} = u`. -/
def poissonHopf : PoissonHopfAlgebra ℚ Coord where
  toPoissonAlgebra := algebra
  comul_bracket f g := by
    rw [tensorBracket_apply]
    simp only [lTensor_pderiv_comul, rTensor_pderiv_comul, ← Bialgebra.comul_mul, ← map_sub]
    change Coalgebra.comul (R := ℚ) (bracket f g) = _
    rw [bracket_apply, Bialgebra.comul_mul, comul_X, add_mul, add_comm]

open CategoryTheory Opposite

/-- The additive group of the plane. -/
def group : Grp (CommAlgCat.{0} ℚ)ᵒᵖ := Grp.mk (op (CommAlgCat.of ℚ Coord))

/-- The Poisson group of the plane with `{u, v} = u`. -/
def poisson : PoissonGroup ℚ group := poissonHopf

/-- The first coordinate `u`, as a function on the group. -/
def u : HopfAlgebra.FunctionAlgebra ℚ group := (X 0 : Coord)

/-- The second coordinate `v`, as a function on the group. -/
def v : HopfAlgebra.FunctionAlgebra ℚ group := (X 1 : Coord)

/-- `{u, v} = u` and `u ≠ 0`. -/
theorem poisson_bracket_u_v : poisson.bracket u v = u ∧ u ≠ 0 :=
  ⟨bracket_X, X_ne_zero 0⟩

/-- The group term of the Poisson action of the plane on itself takes `u ⊗ 1` at `u`, `v`. -/
theorem groupTerm_ne_zero :
    TensorProduct.map (TensorProduct.lift poisson.bracket)
      (LinearMap.mul' ℚ (HopfAlgebra.FunctionAlgebra ℚ group))
        (tensorTensorTensorComm ℚ _ _ _ _
          (Coalgebra.comul (R := ℚ) u ⊗ₜ[ℚ]
            Coalgebra.comul (R := ℚ) v)) ≠ 0 := by
  intro h
  change TensorProduct.map (TensorProduct.lift bracket) (LinearMap.mul' ℚ Coord)
    (tensorTensorTensorComm ℚ _ _ _ _
      (Coalgebra.comul (R := ℚ) (X 0 : Coord) ⊗ₜ[ℚ] Coalgebra.comul (R := ℚ) (X 1 : Coord))) =
    0 at h
  rw [comul_X, comul_X] at h
  have h' := congrArg (fun z => TensorProduct.rid ℚ Coord
    (LinearMap.lTensor Coord (Coalgebra.counit (R := ℚ) (A := Coord)) z)) h
  simp [bracket_apply, counit_X, add_tmul, tmul_add, pderiv_X] at h'

end LinearPoissonGroup

end
