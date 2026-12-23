/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.UnipotentPoints
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The coordinate ring of the general linear group `GL₂`

The Hopf algebra `k[x₀₀, x₀₁, x₁₀, x₁₁, det⁻¹]` of the group scheme `GL₂` over a commutative
ring `k`: the coproduct is matrix multiplication, the counit the unit matrix and the antipode
the inverse matrix.  Over a field `k` with an extension `K`, the points of the base change
`K ⊗[k] k[GL₂]` with values in a `K`-algebra `R` are the invertible `2 × 2` matrices over `R`.

* `HopfPoint.GLTwo k`: the coordinate ring, with its Hopf algebra structure.
* `HopfPoint.GLTwo.lift`, `HopfPoint.GLTwo.algHom_ext`: the universal property.
* `HopfPoint.GLTwo.matrixEquiv`: the group of points of the base change is the group of
  invertible matrices.
-/

open scoped TensorProduct

open WithConv

noncomputable section

namespace HopfPoint

/-- The determinant `x₀₀ x₁₁ - x₀₁ x₁₀` of the generic `2 × 2` matrix. -/
def GLTwo.det (k : Type*) [CommRing k] : MvPolynomial (Fin 2 × Fin 2) k :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)

/-- The coordinate ring `k[x₀₀, x₀₁, x₁₀, x₁₁, det⁻¹]` of the general linear group `GL₂`. -/
def GLTwo (k : Type*) [CommRing k] : Type _ := Localization.Away (GLTwo.det k)

namespace GLTwo

variable (k : Type*) [CommRing k]

instance : CommRing (GLTwo k) := inferInstanceAs (CommRing (Localization.Away (det k)))

instance : Algebra (MvPolynomial (Fin 2 × Fin 2) k) (GLTwo k) :=
  inferInstanceAs (Algebra _ (Localization.Away (det k)))

instance : IsLocalization.Away (det k) (GLTwo k) :=
  inferInstanceAs (IsLocalization.Away (det k) (Localization.Away (det k)))

instance : Algebra k (GLTwo k) :=
  ((algebraMap (MvPolynomial (Fin 2 × Fin 2) k) (GLTwo k)).comp (algebraMap k _)).toAlgebra

instance : IsScalarTower k (MvPolynomial (Fin 2 × Fin 2) k) (GLTwo k) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {k}

/-- The matrix entry `x i j`, a function on `GL₂`. -/
def x (i j : Fin 2) : GLTwo k :=
  algebraMap (MvPolynomial (Fin 2 × Fin 2) k) (GLTwo k) (MvPolynomial.X (i, j))

/-- The inverse of the determinant, a function on `GL₂`. -/
def dinv : GLTwo k := IsLocalization.Away.invSelf (det k)

/-- The determinant times its inverse is `1`. -/
theorem det_mul_dinv : (x 0 0 * x 1 1 - x 0 1 * x 1 0) * (dinv : GLTwo k) = 1 := by
  have h : algebraMap _ (GLTwo k) (det k) = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
    simp only [det, map_sub, map_mul, x]
  rw [← h]
  exact IsLocalization.Away.mul_invSelf (det k)

/-- Two ring maps out of the coordinate ring of `GL₂` that agree on the constants and on the
matrix entries are equal. -/
theorem ringHom_ext {R : Type*} [CommRing R] {f g : GLTwo k →+* R}
    (hc : ∀ c : k, f (algebraMap k (GLTwo k) c) = g (algebraMap k (GLTwo k) c))
    (hx : ∀ i j, f (x i j) = g (x i j)) : f = g := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (det k)) (MvPolynomial.ringHom_ext hc ?_)
  rintro ⟨i, j⟩
  exact hx i j

/-- Two algebra maps out of the coordinate ring of `GL₂` that agree on the matrix entries are
equal. -/
theorem algHom_ext {R : Type*} [CommRing R] [Algebra k R] {f g : GLTwo k →ₐ[k] R}
    (h : ∀ i j, f (x i j) = g (x i j)) : f = g :=
  AlgHom.coe_ringHom_injective
    (ringHom_ext (fun c => (f.commutes c).trans (g.commutes c).symm) h)

/-- The algebra map out of the coordinate ring of `GL₂` given by a matrix with invertible
determinant: it sends the entry `x i j` to the entry `v i j`. -/
def lift {R : Type*} [CommRing R] [Algebra k R] (v : Fin 2 → Fin 2 → R)
    (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) : GLTwo k →ₐ[k] R :=
  IsLocalization.Away.liftAlgHom (det k) (f := MvPolynomial.aeval fun ij => v ij.1 ij.2)
    (by simpa only [det, map_sub, map_mul, MvPolynomial.aeval_X] using hv)

@[simp]
theorem lift_x {R : Type*} [CommRing R] [Algebra k R] (v : Fin 2 → Fin 2 → R)
    (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) (i j : Fin 2) :
    lift v hv (x i j : GLTwo k) = v i j := by
  simp [lift, x]

/-- The matrix product of the generic matrix with itself in the tensor square has an
invertible determinant. -/
theorem isUnit_comul :
    IsUnit ((∑ l, x 0 l ⊗ₜ[k] x l 0) * (∑ l, x 1 l ⊗ₜ[k] x l 1) -
      (∑ l, x 0 l ⊗ₜ[k] x l 1) * (∑ l, x 1 l ⊗ₜ[k] x l 0) : GLTwo k ⊗[k] GLTwo k) := by
  refine IsUnit.of_mul_eq_one (dinv ⊗ₜ[k] dinv) ?_
  have hL := congrArg (Algebra.TensorProduct.includeLeft : GLTwo k →ₐ[k] GLTwo k ⊗[k] GLTwo k)
    (det_mul_dinv (k := k))
  have hR := congrArg (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] GLTwo k ⊗[k] GLTwo k)
    (det_mul_dinv (k := k))
  have e : ∀ a b : GLTwo k, a ⊗ₜ[k] b =
      (Algebra.TensorProduct.includeLeft : GLTwo k →ₐ[k] GLTwo k ⊗[k] GLTwo k) a *
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] GLTwo k ⊗[k] GLTwo k) b := by
    intro a b
    simp
  simp only [map_mul, map_sub, map_one] at hL hR
  simp only [Fin.sum_univ_two, e]
  linear_combination
    ((Algebra.TensorProduct.includeRight (x 0 0) * Algebra.TensorProduct.includeRight (x 1 1) -
      Algebra.TensorProduct.includeRight (x 0 1) * Algebra.TensorProduct.includeRight (x 1 0)) *
        Algebra.TensorProduct.includeRight (dinv : GLTwo k)) * hL + hR

/-- The coproduct of `GL₂`, matrix multiplication: `x i j ↦ ∑ l, x i l ⊗ x l j`. -/
def comulAlgHom : GLTwo k →ₐ[k] GLTwo k ⊗[k] GLTwo k :=
  lift (fun i j => ∑ l, x i l ⊗ₜ x l j) isUnit_comul

/-- The counit of `GL₂`, the unit matrix: `x i j ↦ δ i j`. -/
def counitAlgHom : GLTwo k →ₐ[k] k :=
  lift (fun i j => if i = j then 1 else 0) (by simp)

instance : Bialgebra k (GLTwo k) := Bialgebra.ofAlgHom comulAlgHom counitAlgHom
  (algHom_ext fun i j => by
    simp [comulAlgHom, Fin.sum_univ_two, TensorProduct.tmul_add, TensorProduct.add_tmul]
    abel)
  (algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [comulAlgHom, counitAlgHom, Fin.sum_univ_two])
  (algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [comulAlgHom, counitAlgHom, Fin.sum_univ_two])

/-- The coproduct of a matrix entry. -/
theorem comul_x (i j : Fin 2) :
    Coalgebra.comul (R := k) (x i j : GLTwo k) = ∑ l, x i l ⊗ₜ x l j := by
  have h : Bialgebra.comulAlgHom k (GLTwo k) = comulAlgHom := AlgHom.ext fun _ => rfl
  change Bialgebra.comulAlgHom k (GLTwo k) (x i j) = _
  rw [h, comulAlgHom, lift_x]

/-- The counit of a matrix entry. -/
theorem counit_x (i j : Fin 2) :
    Coalgebra.counit (R := k) (x i j : GLTwo k) = if i = j then 1 else 0 := by
  have h : Bialgebra.counitAlgHom k (GLTwo k) = counitAlgHom := AlgHom.ext fun _ => rfl
  change Bialgebra.counitAlgHom k (GLTwo k) (x i j) = _
  rw [h, counitAlgHom, lift_x]

/-- The antipode of `GL₂`, the inverse matrix: the adjugate times the inverse of the
determinant. -/
def antipodeAlgHom : GLTwo k →ₐ[k] GLTwo k :=
  lift ![![x 1 1 * dinv, -x 0 1 * dinv], ![-x 1 0 * dinv, x 0 0 * dinv]]
    (IsUnit.of_mul_eq_one (x 0 0 * x 1 1 - x 0 1 * x 1 0) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((x 0 0 * x 1 1 - x 0 1 * x 1 0) * dinv + 1) * det_mul_dinv (k := k)))

instance : HopfAlgebra k (GLTwo k) := HopfAlgebra.ofAlgHom antipodeAlgHom
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_x, AlgHom.comp_apply,
      Bialgebra.counitAlgHom_apply, counit_x]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, antipodeAlgHom] <;>
      first | ring1 | linear_combination det_mul_dinv (k := k))
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_x, AlgHom.comp_apply,
      Bialgebra.counitAlgHom_apply, counit_x]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, antipodeAlgHom] <;>
      first | ring1 | linear_combination det_mul_dinv (k := k))

/-- The antipode of a matrix entry: the entry of the inverse matrix. -/
theorem antipode_x (i j : Fin 2) :
    HopfAlgebra.antipode k (x i j : GLTwo k) =
      (![![x 1 1 * dinv, -x 0 1 * dinv], ![-x 1 0 * dinv, x 0 0 * dinv]] :
        Fin 2 → Fin 2 → GLTwo k) i j := by
  have h : HopfAlgebra.antipodeAlgHom k (GLTwo k) = antipodeAlgHom := AlgHom.ext fun _ => rfl
  change HopfAlgebra.antipodeAlgHom k (GLTwo k) (x i j) = _
  rw [h, antipodeAlgHom, lift_x]

section BaseChange

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]
  {R : Type*} [CommRing R] [Algebra K R]

/-- Two `K`-algebra maps out of the base change of the coordinate ring of `GL₂` that agree on
the matrix entries are equal. -/
theorem baseChange_ext {f g : K ⊗[k] GLTwo k →ₐ[K] R}
    (h : ∀ i j, f (1 ⊗ₜ x i j) = g (1 ⊗ₜ x i j)) : f = g := by
  refine baseChange_algHom_ext fun a => ?_
  have key : (f : K ⊗[k] GLTwo k →+* R).comp
      (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k).toRingHom =
      (g : K ⊗[k] GLTwo k →+* R).comp
        (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k).toRingHom := by
    refine ringHom_ext (fun c => ?_) h
    have h1 : (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k).toRingHom
        (algebraMap k (GLTwo k) c) = algebraMap K (K ⊗[k] GLTwo k) (algebraMap k K c) := by
      change (Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] K ⊗[k] GLTwo k)
        (algebraMap k (GLTwo k) c) = _
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    rw [RingHom.comp_apply, RingHom.comp_apply, h1]
    exact (f.commutes _).trans (g.commutes _).symm
  exact RingHom.congr_fun key a

/-- The point of `GL₂` with values in a `K`-algebra `R` given by an invertible matrix. -/
def ofMatrix (M : (Matrix (Fin 2) (Fin 2) R)ˣ) : K ⊗[k] GLTwo k →ₐ[K] R :=
  letI : Algebra k R := ((algebraMap K R).comp (algebraMap k K)).toAlgebra
  haveI : IsScalarTower k K R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  Algebra.TensorProduct.lift (Algebra.ofId K R)
    (lift (fun i j => M.val i j) (by
      rw [← Matrix.det_fin_two]
      exact (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit))
    (fun _ _ => Commute.all _ _)

@[simp]
theorem ofMatrix_one_tmul_x (M : (Matrix (Fin 2) (Fin 2) R)ˣ) (i j : Fin 2) :
    ofMatrix (k := k) (K := K) M (1 ⊗ₜ x i j) = M.val i j := by
  simp [ofMatrix]

/-- The coproduct of a matrix entry in the base change. -/
theorem comul_one_tmul_x (i j : Fin 2) :
    Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[k] (x i j : GLTwo k)) =
      ∑ l, ((1 : K) ⊗ₜ[k] (x i l : GLTwo k)) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] (x l j : GLTwo k)) := by
  rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, comul_x,
    TensorProduct.tmul_sum, map_sum]
  rfl

/-- The product of two points of `GL₂` on a matrix entry: matrix multiplication. -/
theorem mul_apply_one_tmul_x (u v : (WithConv (K ⊗[k] GLTwo k →ₐ[K] R))ˣ) (i j : Fin 2) :
    (u * v).val.ofConv (1 ⊗ₜ x i j) =
      ∑ l, u.val.ofConv (1 ⊗ₜ x i l) * v.val.ofConv (1 ⊗ₜ x l j) := by
  rw [Units.val_mul, AlgHom.convMul_def]
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_one_tmul_x, map_sum,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]

/-- The unit point of `GL₂` on a matrix entry: the unit matrix. -/
theorem one_apply_one_tmul_x (i j : Fin 2) :
    (1 : (WithConv (K ⊗[k] GLTwo k →ₐ[K] R))ˣ).val.ofConv (1 ⊗ₜ x i j) =
      if i = j then 1 else 0 := by
  rw [one_apply, TensorProduct.counit_tmul, counit_x]
  split_ifs <;> simp

/-- The matrix of a point of `GL₂`, as a group homomorphism to the invertible matrices. -/
def matrixHom : (WithConv (K ⊗[k] GLTwo k →ₐ[K] R))ˣ →* (Matrix (Fin 2) (Fin 2) R)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun u => Matrix.of fun i j => u.val.ofConv (1 ⊗ₜ x i j)
      map_one' := by
        ext i j
        rw [Matrix.of_apply, one_apply_one_tmul_x, Matrix.one_apply]
      map_mul' := fun u v => by
        ext i j
        rw [Matrix.of_apply, mul_apply_one_tmul_x, Matrix.mul_apply]
        rfl }

@[simp]
theorem matrixHom_apply (u : (WithConv (K ⊗[k] GLTwo k →ₐ[K] R))ˣ) (i j : Fin 2) :
    (matrixHom u).val i j = u.val.ofConv (1 ⊗ₜ x i j) :=
  rfl

/-- A point of `GL₂` is determined by its matrix. -/
theorem matrixHom_injective :
    Function.Injective (matrixHom : (WithConv (K ⊗[k] GLTwo k →ₐ[K] R))ˣ →* _) := by
  intro u v h
  refine Units.ext (WithConv.ofConv_injective (baseChange_ext fun i j => ?_))
  rw [← matrixHom_apply, ← matrixHom_apply, h]

/-- Every invertible matrix is the matrix of a point of `GL₂`. -/
theorem matrixHom_ofAlgHom_ofMatrix (M : (Matrix (Fin 2) (Fin 2) R)ˣ) :
    matrixHom (ofAlgHom (ofMatrix (k := k) (K := K) M)) = M := by
  refine Units.ext ?_
  ext i j
  rw [matrixHom_apply, ofAlgHom_apply, ofMatrix_one_tmul_x]

/-- The points of `GL₂` with values in `R` are the invertible matrices over `R`. -/
def matrixEquiv : (WithConv (K ⊗[k] GLTwo k →ₐ[K] R))ˣ ≃* (Matrix (Fin 2) (Fin 2) R)ˣ :=
  MulEquiv.ofBijective matrixHom
    ⟨matrixHom_injective, fun M => ⟨_, matrixHom_ofAlgHom_ofMatrix M⟩⟩

@[simp]
theorem matrixEquiv_apply (u : (WithConv (K ⊗[k] GLTwo k →ₐ[K] R))ˣ) (i j : Fin 2) :
    (matrixEquiv u).val i j = u.val.ofConv (1 ⊗ₜ x i j) :=
  rfl

end BaseChange

end GLTwo

end HopfPoint
