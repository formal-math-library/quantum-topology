import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Operators on polynomials coming from linear substitutions

A square matrix `M` over a commutative `k`-algebra `A`, indexed by the variables, gives the
substitution `x j ↦ ∑ i, M i j * x i`; followed by a linear form `f` on `A` applied to the
coefficients it gives an operator on `k[x]`.  Actions of Hopf algebras on symmetric powers and
coefficients of exponentials of derivations are both of this form.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Substitution.subst`: the substitution.
* `GarsideBaxter.FiniteGeneration.Substitution.op`: the operator.

## Main statements

* `op_op`: the composite of two operators.
* `op_map`: change of coefficients.
* `op_comm_algHom`: naturality in the variables.
-/

noncomputable section

open MvPolynomial TensorProduct

namespace GarsideBaxter.FiniteGeneration.Substitution

variable {k : Type*} [CommRing k] {σ τ : Type*}
  {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Apply a linear map to every coefficient. -/
def coeffMap (f : A →ₗ[k] B) : MvPolynomial σ A →ₗ[k] MvPolynomial σ B where
  toFun p := AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f (map_zero f) (AddMonoidAlgebra.coeff p))
  map_add' p q := MvPolynomial.ext _ _ fun d => by
    show f (coeff d (p + q)) = f (coeff d p) + f (coeff d q)
    rw [coeff_add, map_add]
  map_smul' r p := MvPolynomial.ext _ _ fun d => by
    show f (coeff d (r • p)) = r • f (coeff d p)
    rw [coeff_smul, map_smul]

/-- The coefficients after a linear map on the coefficients. -/
@[simp]
theorem coeff_coeffMap (f : A →ₗ[k] B) (d : σ →₀ ℕ) (p : MvPolynomial σ A) :
    coeff d (coeffMap f p) = f (coeff d p) :=
  rfl

/-- A linear map on the coefficients at a monomial. -/
theorem coeffMap_monomial (f : A →ₗ[k] B) (d : σ →₀ ℕ) (a : A) :
    coeffMap f (monomial d a) = monomial d (f a) := by
  classical
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [coeff_coeffMap, coeff_monomial, coeff_monomial, apply_ite f, map_zero]

/-- A factor with scalar coefficients comes out. -/
theorem coeffMap_map_mul (f : A →ₗ[k] k) (P : MvPolynomial σ k) (q : MvPolynomial σ A) :
    coeffMap f (MvPolynomial.map (algebraMap k A) P * q) = P * coeffMap f q := by
  classical
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [coeff_coeffMap, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_coeffMap, ← Algebra.smul_def, map_smul, smul_eq_mul]

variable [Fintype σ]

/-- The substitution `x j ↦ ∑ i, M i j * x i`. -/
def subst (M : Matrix σ σ A) : MvPolynomial σ k →ₐ[k] MvPolynomial σ A :=
  MvPolynomial.aeval fun j => ∑ i, MvPolynomial.C (M i j) * MvPolynomial.X i

/-- The substitution at a variable. -/
theorem subst_X (M : Matrix σ σ A) (j : σ) :
    subst (k := k) M (X j) = ∑ i, MvPolynomial.C (M i j) * X i :=
  aeval_X _ _

/-- The operator of a matrix and a linear form on its coefficients. -/
def op (M : Matrix σ σ A) (f : A →ₗ[k] k) : Module.End k (MvPolynomial σ k) :=
  coeffMap f ∘ₗ (subst M).toLinearMap

/-- The operator of a substitution and a functional. -/
theorem op_apply (M : Matrix σ σ A) (f : A →ₗ[k] k) (p : MvPolynomial σ k) :
    op M f p = coeffMap f (subst M p) :=
  rfl

/-- The operator of a substitution at a variable. -/
theorem op_X (M : Matrix σ σ A) (f : A →ₗ[k] k) (j : σ) :
    op M f (X j) = ∑ i, MvPolynomial.C (f (M i j)) * X i := by
  rw [op_apply, subst_X, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [C_mul_X_eq_monomial, coeffMap_monomial, C_mul_X_eq_monomial]

/-- The operators are additive in the linear form. -/
theorem op_add (M : Matrix σ σ A) (f g : A →ₗ[k] k) : op M (f + g) = op M f + op M g :=
  LinearMap.ext fun p => MvPolynomial.ext _ _ fun d => by simp [op_apply]

/-- The operators are homogeneous in the linear form. -/
theorem op_smul (M : Matrix σ σ A) (r : k) (f : A →ₗ[k] k) : op M (r • f) = r • op M f :=
  LinearMap.ext fun p => MvPolynomial.ext _ _ fun d => by simp [op_apply]

/-- Change of coefficients. -/
theorem op_map (M : Matrix σ σ A) (φ : A →ₐ[k] B) (f : B →ₗ[k] k) :
    op (M.map φ) f = op M (f ∘ₗ φ.toLinearMap) := by
  refine LinearMap.ext fun p => MvPolynomial.ext _ _ fun d => ?_
  have h : subst (k := k) (M.map φ) = (MvPolynomial.mapAlgHom φ).comp (subst M) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp [subst_X, map_sum]
  rw [op_apply, op_apply, h, coeff_coeffMap, coeff_coeffMap]
  show f (coeff d (MvPolynomial.map φ.toRingHom (subst M p))) = _
  rw [coeff_map]
  rfl

/-- The operator of the identity matrix. -/
theorem op_one [DecidableEq σ] : op (1 : Matrix σ σ k) LinearMap.id = 1 := by
  have h : subst (1 : Matrix σ σ k) = AlgHom.id k (MvPolynomial σ k) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp [subst_X, Matrix.one_apply, apply_ite MvPolynomial.C]
  refine LinearMap.ext fun p => MvPolynomial.ext _ _ fun d => ?_
  rw [op_apply, h, coeff_coeffMap]
  rfl

/-- **The composite of two operators.** -/
theorem op_op (M : Matrix σ σ A) (N : Matrix σ σ B) (f : A →ₗ[k] k) (g : B →ₗ[k] k) :
    op M f * op N g =
      op (M.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) *
          N.map (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B))
        (LinearMap.mul' k k ∘ₗ TensorProduct.map f g) := by
  let iL : A →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeLeft
  let iR : B →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeRight
  let Ψ : MvPolynomial σ B →ₐ[k] MvPolynomial σ (A ⊗[k] B) :=
    aevalTower ((IsScalarTower.toAlgHom k (A ⊗[k] B) (MvPolynomial σ (A ⊗[k] B))).comp iR)
      fun i => MvPolynomial.map iL.toRingHom (subst M (X i : MvPolynomial σ k))
  have hΨ : Ψ.comp (subst N) = subst (k := k) (M.map iL * N.map iR) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp only [AlgHom.comp_apply, subst_X, map_sum, map_mul, Ψ, aevalTower_C, aevalTower_X,
      IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq, map_C, map_X, Matrix.mul_apply,
      Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring
  refine LinearMap.ext fun p => ?_
  rw [Module.End.mul_apply, op_apply N, op_apply _ _ p, ← hΨ, AlgHom.comp_apply]
  induction subst (k := k) N p using MvPolynomial.induction_on' with
  | monomial d b =>
    have hext : Ψ.comp (MvPolynomial.mapAlgHom (Algebra.ofId k B)) =
        (MvPolynomial.mapAlgHom iL).comp (subst M) :=
      MvPolynomial.algHom_ext fun j => by simp [Ψ]
    have hmon : Ψ (monomial d b) =
        MvPolynomial.C (iR b) * MvPolynomial.map iL.toRingHom (subst M (monomial d (1 : k))) := by
      have h1 : Ψ (monomial d (1 : B)) =
          MvPolynomial.map iL.toRingHom (subst M (monomial d (1 : k))) := by
        simpa using DFunLike.congr_fun hext (monomial d (1 : k))
      rw [show monomial d b = MvPolynomial.C b * monomial d (1 : B) by
        rw [C_mul_monomial, mul_one], map_mul, h1]
      simp [Ψ, aevalTower_C]
    rw [coeffMap_monomial, hmon]
    refine MvPolynomial.ext _ _ fun e => ?_
    rw [coeff_coeffMap, coeff_C_mul, coeff_map]
    show coeff e (op M f (monomial d (g b))) = _
    rw [show monomial d (g b) = g b • monomial d (1 : k) by
        rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul, coeff_smul, op_apply, coeff_coeffMap]
    simp [iR, iL, Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
  | add q q' hq hq' => simp only [map_add, hq, hq']

/-- An operator passes a factor fixed by the substitution. -/
theorem op_mul_of_fixed (M : Matrix σ σ A) (f : A →ₗ[k] k) {P : MvPolynomial σ k}
    (hP : subst M P = MvPolynomial.map (algebraMap k A) P) (q : MvPolynomial σ k) :
    op M f (P * q) = P * op M f q := by
  rw [op_apply, map_mul, hP, coeffMap_map_mul, op_apply]

/-- For a point derivation `f` at `ε`, where `M` is the identity at `ε`, the operator is a
derivation. -/
theorem op_mul_of_derivation [DecidableEq σ] (M : Matrix σ σ A) (ε : A →ₐ[k] k)
    (hM : M.map ε = 1) (f : A →ₗ[k] k) (hf : ∀ a b, f (a * b) = f a * ε b + ε a * f b)
    (p q : MvPolynomial σ k) : op M f (p * q) = p * op M f q + q * op M f p := by
  classical
  have hid : ∀ r e, ε (coeff e (subst M r)) = coeff e r := fun r e => by
    have h := op_map M ε (LinearMap.id : k →ₗ[k] k)
    rw [hM, op_one] at h
    have h' := (congrArg (coeff e) (LinearMap.congr_fun h r)).symm
    rwa [op_apply, coeff_coeffMap] at h'
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [op_apply, map_mul, coeff_coeffMap, coeff_mul, map_sum, coeff_add, mul_comm q, coeff_mul,
    coeff_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hf, hid, hid]
  simp only [op_apply, coeff_coeffMap]
  ring

variable [Fintype τ]

/-- **Naturality in the variables.** -/
theorem op_comm_algHom (α : MvPolynomial τ k →ₐ[k] MvPolynomial σ k) (M : Matrix σ σ A)
    (N : Matrix τ τ B) (φ : B →ₐ[k] A)
    (h : ∀ j, subst M (α (X j)) =
      ∑ i, MvPolynomial.C (φ (N i j)) * MvPolynomial.map (algebraMap k A) (α (X i)))
    (f : A →ₗ[k] k) (p : MvPolynomial τ k) :
    op M f (α p) = α (op N (f ∘ₗ φ.toLinearMap) p) := by
  let Φ : MvPolynomial τ B →ₐ[k] MvPolynomial σ A :=
    aevalTower ((IsScalarTower.toAlgHom k A (MvPolynomial σ A)).comp φ)
      fun j => MvPolynomial.map (algebraMap k A) (α (X j))
  have hΦ : (subst M).comp α = Φ.comp (subst N) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp [subst_X, h, Φ, map_sum]
  rw [op_apply, show subst M (α p) = Φ (subst N p) from DFunLike.congr_fun hΦ p, op_apply]
  induction subst (k := k) N p using MvPolynomial.induction_on' with
  | monomial d b =>
    have hext : Φ.comp (MvPolynomial.mapAlgHom (Algebra.ofId k B)) =
        (MvPolynomial.mapAlgHom (Algebra.ofId k A)).comp α :=
      MvPolynomial.algHom_ext fun j => by simp [Φ]
    have hmon : Φ (monomial d b) =
        MvPolynomial.C (φ b) * MvPolynomial.map (algebraMap k A) (α (monomial d (1 : k))) := by
      have h1 : Φ (monomial d (1 : B)) =
          MvPolynomial.map (algebraMap k A) (α (monomial d (1 : k))) := by
        simpa [Algebra.ofId_apply] using DFunLike.congr_fun hext (monomial d (1 : k))
      rw [show monomial d b = MvPolynomial.C b * monomial d (1 : B) by
        rw [C_mul_monomial, mul_one], map_mul, h1]
      simp [Φ, aevalTower_C]
    rw [hmon, coeffMap_monomial, mul_comm, coeffMap_map_mul]
    rw [show monomial d ((f ∘ₗ φ.toLinearMap) b) = f (φ b) • monomial d (1 : k) by
      rw [smul_monomial, smul_eq_mul, mul_one]; rfl, map_smul, C_apply, coeffMap_monomial,
      ← C_apply, smul_eq_C_mul, mul_comm]
  | add q q' hq hq' => simp only [map_add, hq, hq']

variable {W : Type*} [AddCommMonoid W]

/-- A graded family that contains the images of the variables contains those of the weighted
homogeneous polynomials. -/
theorem subst_mem_of_graded {w : σ → W} (M : Matrix σ σ A)
    (P : W → Submodule k (MvPolynomial σ A)) (h1 : 1 ∈ P 0)
    (hmul : ∀ {a b x y}, x ∈ P a → y ∈ P b → x * y ∈ P (a + b))
    (hX : ∀ j, subst M (X j : MvPolynomial σ k) ∈ P (w j)) {p : MvPolynomial σ k} {μ : W}
    (hp : IsWeightedHomogeneous w p μ) : subst M p ∈ P μ := by
  classical
  have hpow : ∀ {a x}, x ∈ P a → ∀ n : ℕ, x ^ n ∈ P (n • a) := fun {a x} hx n => by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ, succ_nsmul]; exact hmul ih hx
  have hmon : ∀ d : σ →₀ ℕ, subst M (monomial d (1 : k)) ∈ P (Finsupp.weight w d) := fun d => by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod, map_prod, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.induction_on d.support (by simpa using h1) fun a s ha ih => ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha, map_pow]
    exact hmul (hpow (hX a) _) ih
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [show monomial d (coeff d p) = coeff d p • monomial d (1 : k) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  exact Submodule.smul_mem _ _ (hp (mem_support_iff.1 hd) ▸ hmon d)

/-- A substitution between variables of equal weight keeps weighted homogeneity. -/
theorem isWeightedHomogeneous_op {w : σ → W} (M : Matrix σ σ A)
    (hM : ∀ i j, M i j ≠ 0 → w i = w j) (f : A →ₗ[k] k) {p : MvPolynomial σ k} {μ : W}
    (hp : IsWeightedHomogeneous w p μ) : IsWeightedHomogeneous w (op M f p) μ := by
  intro d hd
  rw [op_apply, coeff_coeffMap] at hd
  have h := subst_mem_of_graded M
    (fun a => (weightedHomogeneousSubmodule A w a).restrictScalars k)
    (isWeightedHomogeneous_one A w)
    (fun hx hy => IsWeightedHomogeneous.mul hx hy) (fun j => by
      rw [subst_X]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hij : M i j = 0
      · rw [hij, map_zero, zero_mul]; exact Submodule.zero_mem _
      · exact hM i j hij ▸ (isWeightedHomogeneous_C w _).mul (isWeightedHomogeneous_X A w i)
          |> fun h => by rwa [zero_add] at h) hp
  exact h fun h0 => hd (by rw [h0, map_zero])

end GarsideBaxter.FiniteGeneration.Substitution
