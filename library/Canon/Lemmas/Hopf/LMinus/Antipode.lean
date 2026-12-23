/-
The span of the contractions of the monodromy of a quasitriangular Hopf algebra against the
coefficients of the duals of its finite-dimensional modules is stable under the braided
antipode.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.BraidedAntipodeDrinfeld
import Canon.Lemmas.Hopf.DoubleProduct
import Canon.Lemmas.Hopf.LMinus.Mul
import Canon.Lemmas.Hopf.LeftDualCoeff
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The span of the elements `l_V⁻(v ⊗ w)` is closed under the braided antipode

Let `A` be a Hopf algebra over a field `k` with antipode `S`, let `T` be an inverse of `S`, and
let `R` be a universal R-matrix with monodromy `Q = R₂₁ R`. For a finite-dimensional module `V`,
a vector `v` of `V` and a linear form `w` on `V`, the linear form `c : a ↦ w (T a • v)` on `A` is
a coefficient of the dual module `V∨`, and `l_V⁻(v ⊗ w) = (c ⊗ id)(Q)` is the contraction of the
first leg of `Q` against it. These elements span a subspace `u` of `A`, written out below as
`Submodule.span k {a | ∃ V v w, TensorProduct.lid k A (c.rTensor A Q) = a}`.

The braided antipode `γ(x) = u⁻¹ ∑ S(R'') S(x) R'`, with `u` the Drinfeld element, sends
`(c ⊗ id)(Q)` to `(c ⊗ id)(Q⁻¹)`, where `Q⁻¹ = R⁻¹ (R₂₁)⁻¹` and `R⁻¹ = (S ⊗ id)(R)`. For a
basis `b` of `V` with dual basis `bʲ` the coefficients `cᵢⱼ : a ↦ bʲ (T a • bᵢ)` are the entries
of a matrix representation of `A`, so that `X ↦ ((cᵢⱼ ⊗ id)(X))ᵢⱼ` is multiplicative from
`A ⊗ A` to the matrices over `A`. The matrix of `Q` has its entries in the subspace `u`, and the
matrix of `Q⁻¹` is its inverse. The subspace `u` is finite-dimensional, contains `1` and is
closed under the product (`Hopf.mul_mem_span_lid_rTensor_comm_mul`), so the matrices with
entries in it form a finite-dimensional algebra, in which a matrix that is invertible over `A`
is invertible. So the entries `(cᵢⱼ ⊗ id)(Q⁻¹)` lie in `u`, and every `(c ⊗ id)(Q⁻¹)` is a
linear combination of them.

## Main results

* `Hopf.exists_apply_eq_of_apply_mul_eq_one`: an injective homomorphism from a
  finite-dimensional algebra reaches the right inverses of its values.
* `Hopf.leftDualCoeffMatrix_mul`, `Hopf.leftDualCoeffMatrix_one`: the matrix of contractions is
  multiplicative and unital in the two-tensor.
* `Hopf.lid_leftDualCoeff_rTensor_mem_of_mul_eq_one`: a finite-dimensional subalgebra that
  contains the contractions of `Q` against the coefficients of `V∨` contains those of every
  right inverse of `Q`.
* `Hopf.IsUniversalRMatrix.braidedAntipode_lid_rTensor_comm_mul`:
  `γ ((c ⊗ id)(Q)) = (c ⊗ id)(Q⁻¹)`.
* `Hopf.IsUniversalRMatrix.braidedAntipode_mem_span_lid_rTensor_comm_mul`: the span of the
  elements `l_V⁻(v ⊗ w)` is closed under `γ`.
* `Hopf.IsUniversalRMatrix.inverse_drinfeldElement_mul_mem_span_lid_rTensor_comm_mul`: the same
  with `γ(x)` written out as `u⁻¹` times the product of the two legs of
  `(S ⊗ id)((x ⊗ 1) R₂₁)`.
-/

namespace Hopf

universe u v

open TensorProduct HopfAlgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

/-! ### One-sided inverses and finite-dimensional algebras -/

/-- An injective homomorphism from a finite-dimensional algebra over a field reaches every right
inverse of its values: if `φ x * y = 1`, then `y` is a value of `φ`. -/
theorem exists_apply_eq_of_apply_mul_eq_one {D C : Type*} [Ring D] [Algebra k D]
    [FiniteDimensional k D] [Ring C] [Algebra k C] (φ : D →ₐ[k] C)
    (hφ : Function.Injective φ) {x : D} {y : C} (h : φ x * y = 1) : ∃ z : D, φ z = y := by
  have hinj : Function.Injective (LinearMap.mulRight k x) := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz => hφ ?_
    rw [LinearMap.mulRight_apply] at hz
    rw [map_zero, ← mul_one (φ z), ← h, ← mul_assoc, ← map_mul, hz, map_zero, zero_mul]
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hinj 1
  rw [LinearMap.mulRight_apply] at hz
  refine ⟨z, ?_⟩
  rw [← mul_one (φ z), ← h, ← mul_assoc, ← map_mul, hz, map_one, one_mul]

/-! ### Contractions of a two-tensor span a finite-dimensional subspace -/

/-- The contractions of the first leg of a two-tensor `Q` against all linear forms span a
finite-dimensional subspace: it lies in the span of the second legs of any expression of `Q`
as a finite sum of pure tensors. -/
theorem finiteDimensional_span_range_lid_rTensor {M : Type*} [AddCommGroup M] [Module k M]
    (Q : M ⊗[k] M) :
    FiniteDimensional k (Submodule.span k
      (Set.range fun φ : Module.Dual k M => TensorProduct.lid k M (φ.rTensor M Q))) := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset Q
  have hle : Submodule.span k
        (Set.range fun φ : Module.Dual k M => TensorProduct.lid k M (φ.rTensor M Q)) ≤
      Submodule.span k (Prod.snd '' (S : Set (M × M))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨φ, rfl⟩
    change TensorProduct.lid k M (φ.rTensor M Q) ∈ _
    rw [hS]
    exact lid_rTensor_mem_span _ S Prod.fst Prod.snd
  have : FiniteDimensional k (Submodule.span k (Prod.snd '' (S : Set (M × M)))) :=
    FiniteDimensional.span_of_finite k (S.finite_toSet.image _)
  exact Submodule.finiteDimensional_of_le hle

/-! ### The coefficients of the dual module are a matrix representation -/

section Coefficients

variable {V : Type*} [AddCommGroup V] [Module k V] {T : A →ₗ[k] A}

/-- For an inverse `T` of the antipode, the coefficient `a ↦ w (T a • v)` of the dual module
takes the value `w v` at the unit. -/
theorem leftDualCoeff_one (hT : ∀ x, T (antipode k x) = x) (ρ : A →ₐ[k] Module.End k V) (v : V)
    (w : Module.Dual k V) : (w ∘ₗ LinearMap.applyₗ v ∘ₗ ρ.toLinearMap ∘ₗ T) 1 = w v := by
  change w (ρ (T 1) v) = w v
  rw [antipodeInv_one hT, map_one]
  rfl

/-- For an inverse `T` of the antipode, the coefficients `a ↦ w (T a • v)` of the dual module
are the entries of a matrix representation: for a basis `b` of `V` with dual basis `bʲ`, the
coefficient of `v` and `w` at `x y` is the sum over `j` of the products of the coefficient of
`v` and `bʲ` at `x` and the coefficient of `bⱼ` and `w` at `y`. -/
theorem leftDualCoeff_mul {ι : Type*} [Fintype ι] (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (ρ : A →ₐ[k] Module.End k V) (b : Module.Basis ι k V)
    (v : V) (w : Module.Dual k V) (x y : A) :
    (w ∘ₗ LinearMap.applyₗ v ∘ₗ ρ.toLinearMap ∘ₗ T) (x * y) =
      ∑ j, (b.coord j ∘ₗ LinearMap.applyₗ v ∘ₗ ρ.toLinearMap ∘ₗ T) x *
        (w ∘ₗ LinearMap.applyₗ (b j) ∘ₗ ρ.toLinearMap ∘ₗ T) y := by
  change w (ρ (T (x * y)) v) = ∑ j, b.coord j (ρ (T x) v) * w (ρ (T y) (b j))
  rw [antipodeInv_mul hT hT', map_mul, Module.End.mul_apply]
  conv_lhs => rw [← b.sum_repr (ρ (T x) v)]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]

/-- Contraction of the first leg of `1 ⊗ 1` against the coefficient `a ↦ w (T a • v)` is the
scalar `w v`. -/
theorem lid_leftDualCoeff_rTensor_one (hT : ∀ x, T (antipode k x) = x)
    (ρ : A →ₐ[k] Module.End k V) (v : V) (w : Module.Dual k V) :
    TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ ρ.toLinearMap ∘ₗ T).rTensor A 1) =
      w v • (1 : A) := by
  rw [Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    leftDualCoeff_one hT]

/-- Contraction of the first leg of a product of two-tensors against the coefficient
`a ↦ w (T a • v)`: for a basis `b` of `V` with dual basis `bʲ`, it is the sum over `j` of the
products of the contraction of the first factor against `a ↦ bʲ (T a • v)` and the contraction
of the second factor against `a ↦ w (T a • bⱼ)`. -/
theorem lid_leftDualCoeff_rTensor_mul {ι : Type*} [Fintype ι] (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (ρ : A →ₐ[k] Module.End k V) (b : Module.Basis ι k V)
    (v : V) (w : Module.Dual k V) (X Y : A ⊗[k] A) :
    TensorProduct.lid k A
        ((w ∘ₗ LinearMap.applyₗ v ∘ₗ ρ.toLinearMap ∘ₗ T).rTensor A (X * Y)) =
      ∑ j, TensorProduct.lid k A
          ((b.coord j ∘ₗ LinearMap.applyₗ v ∘ₗ ρ.toLinearMap ∘ₗ T).rTensor A X) *
        TensorProduct.lid k A
          ((w ∘ₗ LinearMap.applyₗ (b j) ∘ₗ ρ.toLinearMap ∘ₗ T).rTensor A Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul x x' =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul y y' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, leftDualCoeff_mul hT hT' ρ b, Finset.sum_smul,
        smul_mul_smul_comm]
    | add Y Y' h h' => simp only [mul_add, map_add, h, h', Finset.sum_add_distrib]
  | add X X' h h' => simp only [add_mul, map_add, h, h', Finset.sum_add_distrib]

/-- The matrix over `A` of the contractions of the first leg of a two-tensor `X` against the
coefficients `a ↦ bʲ (T a • bᵢ)` of the dual module of `V`, for a basis `b` of `V` with dual
basis `bʲ`. -/
noncomputable def leftDualCoeffMatrix {ι : Type*} (T : A →ₗ[k] A) (ρ : A →ₐ[k] Module.End k V)
    (b : Module.Basis ι k V) (X : A ⊗[k] A) : Matrix ι ι A :=
  Matrix.of fun i j => TensorProduct.lid k A
    ((b.coord j ∘ₗ LinearMap.applyₗ (b i) ∘ₗ ρ.toLinearMap ∘ₗ T).rTensor A X)

/-- The matrix of contractions of a product of two-tensors is the product of the matrices. -/
theorem leftDualCoeffMatrix_mul {ι : Type*} [Fintype ι] (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (ρ : A →ₐ[k] Module.End k V) (b : Module.Basis ι k V)
    (X Y : A ⊗[k] A) :
    leftDualCoeffMatrix T ρ b (X * Y) =
      leftDualCoeffMatrix T ρ b X * leftDualCoeffMatrix T ρ b Y := by
  ext i l
  rw [Matrix.mul_apply]
  exact lid_leftDualCoeff_rTensor_mul hT hT' ρ b (b i) (b.coord l) X Y

/-- The matrix of contractions of `1 ⊗ 1` is the identity matrix. -/
theorem leftDualCoeffMatrix_one {ι : Type*} [DecidableEq ι] (hT : ∀ x, T (antipode k x) = x)
    (ρ : A →ₐ[k] Module.End k V) (b : Module.Basis ι k V) :
    leftDualCoeffMatrix T ρ b 1 = 1 := by
  ext i j
  change TensorProduct.lid k A
    ((b.coord j ∘ₗ LinearMap.applyₗ (b i) ∘ₗ ρ.toLinearMap ∘ₗ T).rTensor A 1) = _
  rw [lid_leftDualCoeff_rTensor_one hT, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Let `U` be a finite-dimensional subalgebra of `A` and `V` a finite-dimensional module. If
`U` contains the contractions of the first leg of a two-tensor `Q` against all the coefficients
`a ↦ w (T a • v)` of the dual module of `V`, then it contains the contractions of the first leg
of every right inverse `Q'` of `Q`: in a basis of `V` the matrix of `Q` has its entries in `U`
and the matrix of `Q'` is a right inverse of it. -/
theorem lid_leftDualCoeff_rTensor_mem_of_mul_eq_one [Module.Finite k V]
    (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)
    (ρ : A →ₐ[k] Module.End k V) (U : Subalgebra k A) [FiniteDimensional k U]
    {Q Q' : A ⊗[k] A} (hQ : Q * Q' = 1)
    (hU : ∀ (v : V) (w : Module.Dual k V), TensorProduct.lid k A
      ((w ∘ₗ LinearMap.applyₗ v ∘ₗ ρ.toLinearMap ∘ₗ T).rTensor A Q) ∈ U)
    (v : V) (w : Module.Dual k V) :
    TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ ρ.toLinearMap ∘ₗ T).rTensor A Q') ∈ U := by
  classical
  let b := Module.finBasis k V
  let L : Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) U :=
    Matrix.of fun i j => ⟨_, hU (b i) (b.coord j)⟩
  have hL : U.val.mapMatrix L * leftDualCoeffMatrix T ρ b Q' = 1 := by
    have h : U.val.mapMatrix L = leftDualCoeffMatrix T ρ b Q := rfl
    rw [h, ← leftDualCoeffMatrix_mul hT hT', hQ, leftDualCoeffMatrix_one hT]
  have hinj : Function.Injective (U.val.mapMatrix (m := Fin (Module.finrank k V))) :=
    Matrix.map_injective Subtype.val_injective
  obtain ⟨Z, hZ⟩ := exists_apply_eq_of_apply_mul_eq_one _ hinj hL
  have hmem : ∀ i j, TensorProduct.lid k A
      ((b.coord j ∘ₗ LinearMap.applyₗ (b i) ∘ₗ ρ.toLinearMap ∘ₗ T).rTensor A Q') ∈ U := by
    intro i j
    have h : leftDualCoeffMatrix T ρ b Q' i j = ((Z i j : U) : A) :=
      (congrFun (congrFun hZ i) j).symm
    change leftDualCoeffMatrix T ρ b Q' i j ∈ U
    rw [h]
    exact (Z i j).2
  have h1 : TensorProduct.lid k A
        ((w ∘ₗ LinearMap.applyₗ v ∘ₗ ρ.toLinearMap ∘ₗ T).rTensor A Q') =
      ∑ i, ∑ j, (w (b j) * b.coord i v) • TensorProduct.lid k A
        ((b.coord j ∘ₗ LinearMap.applyₗ (b i) ∘ₗ ρ.toLinearMap ∘ₗ T).rTensor A Q') := by
    conv_lhs => rw [← one_mul Q', lid_leftDualCoeff_rTensor_mul hT hT' ρ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← mul_one Q', lid_leftDualCoeff_rTensor_mul hT hT' ρ b]
    simp only [lid_leftDualCoeff_rTensor_one hT, Finset.mul_sum, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one, smul_smul]
  rw [h1]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ =>
    Subalgebra.smul_mem _ (hmem i j) _

end Coefficients

/-! ### The braided antipode on the contractions of the monodromy -/

section Monodromy

variable {R : A ⊗[k] A} {T : A →ₗ[k] A}

/-- The product of the monodromy `R₂₁ R` with `R⁻¹ (R₂₁)⁻¹` is `1`, where
`R⁻¹ = (S ⊗ id)(R)`. -/
theorem IsUniversalRMatrix.comm_mul_mul_antipode_rTensor_mul_comm
    (hR : IsUniversalRMatrix k R) :
    TensorProduct.comm k A A R * R *
      ((antipode k).rTensor A R * TensorProduct.comm k A A ((antipode k).rTensor A R)) = 1 := by
  rw [mul_assoc, ← mul_assoc R, hR.mul_antipode_rTensor, one_mul, ← comm_mul,
    hR.mul_antipode_rTensor, comm_one]

/-- A linear map applied to the contraction of the first leg of a two-tensor is the
contraction of the first leg after the map is applied to the second leg. -/
theorem apply_lid_rTensor_eq_lid_rTensor_lTensor (φ : Module.Dual k A) (f : A →ₗ[k] A)
    (X : A ⊗[k] A) :
    f (TensorProduct.lid k A (φ.rTensor A X)) =
      TensorProduct.lid k A (φ.rTensor A (f.lTensor A X)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The braided antipode of a universal R-matrix `R = ∑ R'ᵢ ⊗ R''ᵢ` with Drinfeld element `u`
sends `x` to `u⁻¹ ∑ S(R''ᵢ) S(x) R'ᵢ`, the sum written as the product of the two legs of
`(S ⊗ id)((x ⊗ 1) R₂₁)`. -/
theorem IsUniversalRMatrix.inverse_drinfeldElement_mul_mul'_rTensor_antipode
    (hR : IsUniversalRMatrix k R) (x : A) :
    Ring.inverse (drinfeldElement k R) * LinearMap.mul' k A ((antipode k).rTensor A
      (x ⊗ₜ[k] (1 : A) * TensorProduct.comm k A A R)) = braidedAntipode k R x := by
  have h : ∀ X : A ⊗[k] A, LinearMap.mul' k A ((antipode k).rTensor A
      (x ⊗ₜ[k] (1 : A) * TensorProduct.comm k A A X)) = antipodeSandwich k X (antipode k x) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [antipode_mul_antidistrib]
    | add s t hs ht => simp only [map_add, mul_add, LinearMap.add_apply, hs, ht]
  rw [h, hR.braidedAntipode_apply]

/-- The braided antipode sends the contraction of the first leg of the monodromy `R₂₁ R`
against a linear form to the contraction of the first leg of the inverse `R⁻¹ (R₂₁)⁻¹` of the
monodromy against the same linear form, where `R⁻¹ = (S ⊗ id)(R)`. -/
theorem IsUniversalRMatrix.braidedAntipode_lid_rTensor_comm_mul (hR : IsUniversalRMatrix k R)
    (φ : Module.Dual k A) :
    braidedAntipode k R
        (TensorProduct.lid k A (φ.rTensor A (TensorProduct.comm k A A R * R))) =
      TensorProduct.lid k A (φ.rTensor A ((antipode k).rTensor A R *
        TensorProduct.comm k A A ((antipode k).rTensor A R))) := by
  rw [apply_lid_rTensor_eq_lid_rTensor_lTensor, hR.lTensor_braidedAntipode_comm_mul]

/-- `(ε ⊗ id)(R₂₁ R) = 1` for a universal R-matrix `R`. -/
theorem IsUniversalRMatrix.lid_counit_rTensor_comm_mul (hR : IsUniversalRMatrix k R) :
    TensorProduct.lid k A ((Coalgebra.counit (R := k) (A := A)).rTensor A
      (TensorProduct.comm k A A R * R)) = 1 := by
  have h : ∀ X : A ⊗[k] A, counitLeft k A (TensorProduct.comm k A A X) = counitRight k A X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← counitLeft_apply, map_mul, h, hR.counitRight_eq_one, hR.counitLeft_eq_one, one_mul]

/-- The unit of `A` lies in the span of the elements `l_V⁻(v ⊗ w)`, the contractions of the
first leg of the monodromy `R₂₁ R` against the coefficients `a ↦ w (T a • v)` of the duals of
the finite-dimensional modules `V`: it is the element `l_V⁻(1 ⊗ 1)` of the trivial module
`V = k`. -/
theorem IsUniversalRMatrix.one_mem_span_lid_rTensor_comm_mul (hR : IsUniversalRMatrix k R)
    (hT' : ∀ x, antipode k (T x) = x) :
    (1 : A) ∈ Submodule.span k {a : A | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
      TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
        (TensorProduct.comm k A A R * R)) = a} := by
  have hc : (LinearMap.id : k →ₗ[k] k) ∘ₗ LinearMap.applyₗ (1 : k) ∘ₗ
      (FDRep.trivial k A).ρ.toLinearMap ∘ₗ T = Coalgebra.counit (R := k) (A := A) := by
    ext a
    change Coalgebra.counit (R := k) (T a) * 1 = Coalgebra.counit (R := k) a
    rw [mul_one, counit_antipodeInv hT']
  refine Submodule.subset_span ⟨FDRep.trivial k A, (1 : k), LinearMap.id, ?_⟩
  rw [hc, hR.lid_counit_rTensor_comm_mul]

/-- The span of the elements `l_V⁻(v ⊗ w)` of a Hopf algebra with a universal R-matrix `R`, the
contractions of the first leg of the monodromy `R₂₁ R` against the coefficients
`a ↦ w (T a • v)` of the duals of the finite-dimensional modules `V`, for an inverse `T` of the
antipode, is closed under the braided antipode. -/
theorem IsUniversalRMatrix.braidedAntipode_mem_span_lid_rTensor_comm_mul
    (hR : IsUniversalRMatrix k R) (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) {x : A}
    (hx : x ∈ Submodule.span k {a : A | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
      TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
        (TensorProduct.comm k A A R * R)) = a}) :
    braidedAntipode k R x ∈ Submodule.span k {a : A | ∃ (V : FDRep k A) (v : V.V)
      (w : Module.Dual k V.V), TensorProduct.lid k A
        ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
          (TensorProduct.comm k A A R * R)) = a} := by
  let U : Subalgebra k A := Submodule.toSubalgebra _
    (hR.one_mem_span_lid_rTensor_comm_mul hT')
    fun x y hx hy => mul_mem_span_lid_rTensor_comm_mul hR hT hT' hx hy
  have hU : FiniteDimensional k U := by
    have := finiteDimensional_span_range_lid_rTensor (TensorProduct.comm k A A R * R)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span k (Set.range
      fun φ : Module.Dual k A => TensorProduct.lid k A
        (φ.rTensor A (TensorProduct.comm k A A R * R)))) (Submodule.span_mono ?_)
    rintro _ ⟨V, v, w, rfl⟩
    exact ⟨_, rfl⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨V, v, w, rfl⟩ := hy
    rw [hR.braidedAntipode_lid_rTensor_comm_mul]
    exact lid_leftDualCoeff_rTensor_mem_of_mul_eq_one hT hT' V.ρ U
      hR.comm_mul_mul_antipode_rTensor_mul_comm
      (fun v w => Submodule.subset_span ⟨V, v, w, rfl⟩) v w
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

/-- The span of the elements `l_V⁻(v ⊗ w)` of a Hopf algebra with a universal R-matrix
`R = ∑ R'ᵢ ⊗ R''ᵢ`, as in `Hopf.IsUniversalRMatrix.braidedAntipode_mem_span_lid_rTensor_comm_mul`,
is closed under `x ↦ u⁻¹ ∑ S(R''ᵢ) S(x) R'ᵢ`, where `u` is the Drinfeld element and the sum is
written as the product of the two legs of `(S ⊗ id)((x ⊗ 1) R₂₁)`. -/
theorem IsUniversalRMatrix.inverse_drinfeldElement_mul_mem_span_lid_rTensor_comm_mul
    (hR : IsUniversalRMatrix k R) (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) {x : A}
    (hx : x ∈ Submodule.span k {a : A | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
      TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
        (TensorProduct.comm k A A R * R)) = a}) :
    Ring.inverse (drinfeldElement k R) * LinearMap.mul' k A ((antipode k).rTensor A
      (x ⊗ₜ[k] (1 : A) * TensorProduct.comm k A A R)) ∈
        Submodule.span k {a : A | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
          TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
            (TensorProduct.comm k A A R * R)) = a} := by
  rw [hR.inverse_drinfeldElement_mul_mul'_rTensor_antipode]
  exact hR.braidedAntipode_mem_span_lid_rTensor_comm_mul hT hT' hx

end Monodromy

end Hopf
