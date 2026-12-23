/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.OperatorNear
import Canon.Lemmas.KTheory.Banach.ProjectiveQuantization
import Canon.Lemmas.KTheory.Banach.Tensor
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Data.Matrix.Composition

/-!
# Quantisation of equivariant matrices of functions on the projective line

Let a group act on a Banach algebra `R` by `σ` and on the unit sphere of `ℂ²` by rotating the
second coordinate through a character `χ`, and let `ψ` map an algebra `S` with an action
equivariantly to the functions from the sphere to `R` that are invariant under the phases.  A
matrix over `S` fixed through a representation `ρ` quantises to a matrix over `R` fixed through
the tensor product of the weights `χ^k` with `ρ`, and the quantisation is bounded and
asymptotically multiplicative in a norm representation of the matrix algebra.

## Main results

* `KTheory.LineData`: the data.
* `KTheory.quantMatrix`: the quantised matrix, entry by entry.
* `KTheory.isNormRepresentation_blockOperator`: the representation by operators.
* `KTheory.intertwines_quantMatrix`: the quantisation keeps invariance.
* `KTheory.eventually_norm_blockOperator_quantMatrix_mul_sub_le`: asymptotic multiplicativity.
-/

open Filter Matrix Topology
open scoped ComplexConjugate Matrix.Norms.Operator Kronecker

namespace KTheory

/-- The topology of matrices from the norm of the largest row sum; it is by definition the
topology of the entries, and is used as a local instance so that norms of functions with matrices
as values are found. -/
@[instance_reducible]
noncomputable def matrixNormTopology {κ R : Type*} [Fintype κ] [NormedRing R] :
    TopologicalSpace (Matrix κ κ R) :=
  PseudoMetricSpace.toUniformSpace.toTopologicalSpace

attribute [local instance 2000] matrixNormTopology

/-- A matrix algebra over a complete normed algebra is complete. -/
theorem completeSpace_matrix {κ R : Type*} [Fintype κ] [DecidableEq κ] [NormedRing R]
    [CompleteSpace R] : CompleteSpace (Matrix κ κ R) :=
  inferInstanceAs (CompleteSpace (κ → κ → R))

/-- An entry is bounded by the norm of its matrix. -/
theorem norm_matrix_entry_le {κ R : Type*} [Fintype κ] [NormedRing R] (a : Matrix κ κ R)
    (i j : κ) : ‖a i j‖ ≤ ‖a‖ := by
  rw [Matrix.linfty_opNorm_def, ← coe_nnnorm, NNReal.coe_le_coe]
  exact (Finset.single_le_sum (f := fun j => ‖a i j‖₊) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans (Finset.le_sup (f := fun i => ∑ j, ‖a i j‖₊) (Finset.mem_univ i))

/-- The norm of a matrix is at most the sum of the norms of its entries. -/
theorem norm_matrix_le_sum {κ R : Type*} [Fintype κ] [NormedRing R] (a : Matrix κ κ R) :
    ‖a‖ ≤ ∑ i, ∑ j, ‖a i j‖ := by
  rw [Matrix.linfty_opNorm_def,
    show (∑ i, ∑ j, ‖a i j‖) = ((∑ i, ∑ j, ‖a i j‖₊ : NNReal) : ℝ) by push_cast; rfl,
    NNReal.coe_le_coe]
  exact Finset.sup_le fun i _ => Finset.single_le_sum (f := fun i => ∑ j, ‖a i j‖₊)
    (fun _ _ => zero_le) (Finset.mem_univ i)

variable {G : Type*} [Group G] {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  {S : Type*} [Ring S] [Algebra ℂ S] {ι κ : Type*}

/-- An equivariant map `ψ` of `S` to the phase invariant functions on the sphere with values in
`R`, for a character `χ` that rotates the second coordinate. -/
structure LineData (s : G →* (S →ₐ[ℂ] S)) (σ : G →* (R →ₐ[ℂ] R)) (χ : G →* Circle)
    (ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)) : Prop where
  /-- Every element of the group acts continuously on `R`. -/
  continuous_action : ∀ g, Continuous (σ g)
  /-- The functions in the image are invariant under the phases. -/
  phase : ∀ (a : S) (ξ ξ' : Bergman.Sphere) (c : ℂ), ξ'.1 = c • ξ.1 → ψ a ξ' = ψ a ξ
  /-- The map is equivariant. -/
  equivariant : ∀ g a ξ, ψ (s g a) ξ = σ g (ψ a (Bergman.rotate (χ g)⁻¹ ξ))

/-- The representation with the weights `χ^k`, `k ≤ N`. -/
noncomputable def weightRep (χ : G →* Circle) (N : ℕ) :
    G →* Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ where
  toFun g := diagonal fun k : Fin (N + 1) => (χ g : ℂ) ^ (k : ℕ)
  map_one' := by simp
  map_mul' g h := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun k => by simp [mul_pow])

/-- The values of the weight representation. -/
@[simp]
theorem weightRep_apply (χ : G →* Circle) (N : ℕ) (g : G) :
    weightRep χ N g = diagonal fun k : Fin (N + 1) => (χ g : ℂ) ^ (k : ℕ) := rfl

/-- The weight representation of a continuous character is continuous. -/
theorem continuous_weightRep [TopologicalSpace G] {χ : G →* Circle} (hχ : Continuous χ) (N : ℕ) :
    Continuous (weightRep χ N) :=
  Continuous.matrix_diagonal (continuous_pi fun k =>
    (continuous_subtype_val.comp hχ).pow (k : ℕ))

/-- The action of a group element on square matrices through a representation. -/
noncomputable def twistAlgHom [Fintype κ] [DecidableEq κ] (σ : G →* (R →ₐ[ℂ] R))
    (θ : G →* Matrix κ κ ℂ) (g : G) : Matrix κ κ R →ₐ[ℂ] Matrix κ κ R where
  toFun a := (θ g).map (algebraMap ℂ R) * a.map (σ g) * (θ g⁻¹).map (algebraMap ℂ R)
  map_one' := by
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, ← Matrix.map_mul, ← map_mul,
      mul_inv_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _)]
  map_mul' a b := by
    have h : (θ g⁻¹).map (algebraMap ℂ R) * (θ g).map (algebraMap ℂ R) = 1 := by
      rw [← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Matrix.map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((θ g⁻¹).map (algebraMap ℂ R)) ((θ g).map (algebraMap ℂ R)), h,
      Matrix.one_mul]
  map_zero' := by simp [Matrix.map_zero _ (map_zero (σ g))]
  map_add' a b := by rw [Matrix.map_add _ (map_add (σ g)), Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    have h : (algebraMap ℂ (Matrix κ κ R) c).map (σ g) = algebraMap ℂ (Matrix κ κ R) c := by
      ext i j
      simp only [Matrix.algebraMap_matrix_apply, Matrix.map_apply]
      split_ifs <;> simp
    rw [h, ← Algebra.commutes, Matrix.mul_assoc, ← Matrix.map_mul, ← map_mul, mul_inv_cancel,
      map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

/-- A matrix is fixed by the twisted action exactly when it is an intertwiner. -/
theorem twistAlgHom_eq_self_iff [Fintype κ] [DecidableEq κ] {σ : G →* (R →ₐ[ℂ] R)}
    {θ : G →* Matrix κ κ ℂ} {a : Matrix κ κ R} (g : G) :
    twistAlgHom σ θ g a = a ↔
      (θ g).map (algebraMap ℂ R) * a.map (σ g) = a * (θ g).map (algebraMap ℂ R) := by
  have h₁ : (θ g⁻¹).map (algebraMap ℂ R) * (θ g).map (algebraMap ℂ R) = 1 := by
    rw [← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h₂ : (θ g).map (algebraMap ℂ R) * (θ g⁻¹).map (algebraMap ℂ R) = 1 := by
    rw [← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  change _ * _ * _ = a ↔ _
  constructor
  · intro h
    conv_rhs => rw [← h]
    rw [Matrix.mul_assoc _ _ ((θ g).map _), h₁, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_assoc, h₂, Matrix.mul_one]

/-- The twisted action is continuous. -/
theorem continuous_twistAlgHom [Fintype κ] [DecidableEq κ] {σ : G →* (R →ₐ[ℂ] R)} {g : G}
    (hσ : Continuous (σ g)) (θ : G →* Matrix κ κ ℂ) : Continuous (twistAlgHom σ θ g) :=
  ((continuous_const.matrix_mul
    (continuous_matrix fun i j => hσ.comp (continuous_id.matrix_elem i j))).matrix_mul
    continuous_const)

section Operator

variable [CompleteSpace R] [Fintype ι] [DecidableEq ι]

/-- The quantisation of a matrix over `S`, entry by entry. -/
noncomputable def quantMatrix (ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)) (N : ℕ) (e : Matrix ι κ S) :
    Matrix (Fin (N + 1) × ι) (Fin (N + 1) × κ) R :=
  Matrix.of fun p q => Bergman.quantize N (ψ (e p.2 q.2)) p.1 q.1

omit [CompleteSpace R] [Fintype ι] [DecidableEq ι] in
/-- The entries of a quantised matrix. -/
@[simp]
theorem quantMatrix_apply (ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)) (N : ℕ) (e : Matrix ι κ S)
    (p : Fin (N + 1) × ι) (q : Fin (N + 1) × κ) :
    quantMatrix ψ N e p q = Bergman.quantize N (ψ (e p.2 q.2)) p.1 q.1 := rfl

/-- A matrix over `S` as a function on the sphere with matrices as values. -/
noncomputable def matrixFunction (ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)) :
    Matrix ι ι S →ₐ[ℂ] C(Bergman.Sphere, Matrix ι ι R) where
  toFun e := ⟨fun ξ => e.map fun a => ψ a ξ,
    continuous_matrix fun i j => (ψ (e i j)).continuous⟩
  map_one' := by
    refine ContinuousMap.ext fun ξ => Matrix.ext fun i j => ?_
    change ψ ((1 : Matrix ι ι S) i j) ξ = (1 : Matrix ι ι R) i j
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  map_mul' a b := by
    refine ContinuousMap.ext fun ξ => Matrix.ext fun i j => ?_
    change ψ ((a * b) i j) ξ = (a.map (fun x => ψ x ξ) * b.map fun x => ψ x ξ) i j
    simp [Matrix.mul_apply]
  map_zero' := by
    refine ContinuousMap.ext fun ξ => Matrix.ext fun i j => ?_
    change ψ ((0 : Matrix ι ι S) i j) ξ = (0 : R)
    simp
  map_add' a b := by
    refine ContinuousMap.ext fun ξ => Matrix.ext fun i j => ?_
    change ψ ((a + b) i j) ξ = ψ (a i j) ξ + ψ (b i j) ξ
    simp
  commutes' c := by
    refine ContinuousMap.ext fun ξ => Matrix.ext fun i j => ?_
    change ψ (algebraMap ℂ (Matrix ι ι S) c i j) ξ =
      algebraMap ℂ (Matrix ι ι R) c i j
    rcases eq_or_ne i j with rfl | h
    · simp [Matrix.algebraMap_matrix_apply, Algebra.algebraMap_eq_smul_one]
    · simp [Matrix.algebraMap_matrix_apply, h]

omit [CompleteSpace R] in
/-- The values of a matrix of functions. -/
@[simp]
theorem matrixFunction_apply (ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)) (e : Matrix ι ι S)
    (ξ : Bergman.Sphere) (i j : ι) : matrixFunction ψ e ξ i j = ψ (e i j) ξ := rfl

/-- The quantised matrix is the flattened quantisation of the function with matrix values. -/
theorem quantMatrix_eq_comp (ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)) (N : ℕ) (e : Matrix ι ι S) :
    quantMatrix ψ N e =
      Matrix.compAlgEquiv (Fin (N + 1)) ι R ℂ (Bergman.quantize N (matrixFunction ψ e)) := by
  have : CompleteSpace (Matrix ι ι R) := completeSpace_matrix
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [Matrix.compAlgEquiv_apply, Matrix.comp_apply, quantMatrix_apply, Bergman.quantize,
    Matrix.of_apply]
  rw [Bergman.coeff_apply, Bergman.coeff_apply, Matrix.smul_apply]
  congr 1
  refine Eq.trans ?_ (ContinuousLinearMap.integral_comp_comm
    (⟨Matrix.entryLinearMap ℂ R i j, continuous_id.matrix_elem i j⟩ : Matrix ι ι R →L[ℂ] R)
    (Bergman.integrable_integrand N k _))
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun η => ?_)
  change _ = (Bergman.integrand N k (matrixFunction ψ e * Bergman.eval N (Pi.single l 1)) η :
    Matrix ι ι R) i j
  simp [Bergman.integrand, Bergman.eval_apply, Pi.single_apply]

/-- A square matrix over `R` as an operator on functions with matrix values. -/
noncomputable def blockOperator (N : ℕ) :
    Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R →L[ℂ]
      (C(Bergman.Sphere, Matrix ι ι R) →L[ℂ] C(Bergman.Sphere, Matrix ι ι R)) :=
  haveI : CompleteSpace (Matrix ι ι R) := completeSpace_matrix
  ({ toFun := fun b => Bergman.toOperator N b
     map_add' := Bergman.toOperator_add N
     map_smul' := fun c b => ContinuousLinearMap.ext fun s => by
      simp [Bergman.toOperator_apply, Matrix.smul_mulVec] } :
      Matrix (Fin (N + 1)) (Fin (N + 1)) (Matrix ι ι R) →ₗ[ℂ] _).mkContinuous
    (‖(Bergman.eval N : (Fin (N + 1) → Matrix ι ι R) →L[ℂ] C(Bergman.Sphere, Matrix ι ι R))‖ *
      ‖(Bergman.coeff N : C(Bergman.Sphere, Matrix ι ι R) →L[ℂ] _)‖)
    (fun b => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s => ?_
      change ‖Bergman.toOperator N b s‖ ≤ _
      rw [Bergman.toOperator_apply]
      refine (ContinuousLinearMap.le_opNorm
        (Bergman.eval N : (Fin (N + 1) → Matrix ι ι R) →L[ℂ] _) _).trans ?_
      calc _ ≤ ‖(Bergman.eval N : (Fin (N + 1) → Matrix ι ι R) →L[ℂ] _)‖ *
            (‖b‖ * (‖(Bergman.coeff N : C(Bergman.Sphere, Matrix ι ι R) →L[ℂ] _)‖ * ‖s‖)) := by
            gcongr
            exact (Matrix.linfty_opNorm_mulVec b _).trans
              (mul_le_mul_of_nonneg_left ((Bergman.coeff N).le_opNorm s) (norm_nonneg b))
        _ = _ := by ring) |>.comp
    (⟨(Matrix.compAlgEquiv (Fin (N + 1)) ι R ℂ).symm.toLinearMap,
      continuous_matrix fun k l => continuous_matrix fun i j =>
        continuous_id.matrix_elem (k, i) (l, j)⟩ :
      Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R →L[ℂ] _)

omit [CompleteSpace R] in
/-- The operator of a flattened matrix. -/
theorem blockOperator_apply (N : ℕ) (b : Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R) :
    blockOperator N b =
      Bergman.toOperator N ((Matrix.compAlgEquiv (Fin (N + 1)) ι R ℂ).symm b) := rfl

/-- The operators form a norm representation of the matrix algebra. -/
theorem isNormRepresentation_blockOperator (N : ℕ) :
    IsNormRepresentation (M := Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R)
      (T := C(Bergman.Sphere, Matrix ι ι R) →L[ℂ] C(Bergman.Sphere, Matrix ι ι R))
      (blockOperator N) := by
  have : CompleteSpace (Matrix ι ι R) := completeSpace_matrix
  refine ⟨fun a b => ?_,
    ∑ p : Fin (N + 1) × ι, ∑ q : Fin (N + 1) × ι,
      ‖(Bergman.coeff N : C(Bergman.Sphere, Matrix ι ι R) →L[ℂ] _)‖ *
        ‖Bergman.eval N (Pi.single q.1 (1 : Matrix ι ι R))‖, by positivity, fun a => ?_⟩
  · rw [blockOperator_apply, map_mul, Bergman.toOperator_mul]
    rfl
  · refine (norm_matrix_le_sum a).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    exact (norm_matrix_entry_le ((Matrix.compAlgEquiv (Fin (N + 1)) ι R ℂ).symm a p.1 q.1)
      p.2 q.2).trans (Bergman.norm_entry_le N _ p.1 q.1)

/-- The quantisation is bounded. -/
theorem norm_blockOperator_quantMatrix_le (ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)) (M : ℕ)
    (e : Matrix ι ι S) :
    ‖blockOperator (2 * M) (quantMatrix ψ (2 * M) e)‖ ≤ 4 * ‖matrixFunction ψ e‖ := by
  have : CompleteSpace (Matrix ι ι R) := completeSpace_matrix
  rw [blockOperator_apply, quantMatrix_eq_comp, AlgEquiv.symm_apply_apply]
  exact Bergman.norm_toOperator_quantize_le M _

omit [Fintype ι] in
/-- The quantisation of the identity matrix. -/
theorem quantMatrix_one (ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)) (N : ℕ) :
    quantMatrix ψ N (1 : Matrix ι ι S) = 1 := by
  ext ⟨k, i⟩ ⟨l, j⟩
  have h1 : ψ 1 = ContinuousMap.const _ 1 := by rw [map_one]; rfl
  have h0 : ψ 0 = ContinuousMap.const _ 0 := by rw [map_zero]; rfl
  simp only [quantMatrix_apply, Matrix.one_apply]
  rcases eq_or_ne i j with rfl | h
  · rw [if_pos rfl, h1, Bergman.quantize_const]
    simp [Matrix.diagonal_apply]
  · rw [if_neg h, h0, Bergman.quantize_const]
    simp [h]

variable {s : G →* (S →ₐ[ℂ] S)} {σ : G →* (R →ₐ[ℂ] R)} {χ : G →* Circle}
  {ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)} (D : LineData s σ χ ψ)

include D

omit [CompleteSpace R] in
/-- The matrices of functions are invariant under the phases. -/
theorem LineData.phase_matrixFunction (e : Matrix ι ι S) (ξ ξ' : Bergman.Sphere) (c : ℂ)
    (h : ξ'.1 = c • ξ.1) : matrixFunction ψ e ξ' = matrixFunction ψ e ξ := by
  ext i j
  exact D.phase (e i j) ξ ξ' c h

/-- The quantisation is asymptotically multiplicative. -/
theorem eventually_norm_blockOperator_quantMatrix_mul_sub_le (a b : Matrix ι ι S) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ M in atTop, ‖blockOperator (2 * M)
      (quantMatrix ψ (2 * M) a * quantMatrix ψ (2 * M) b - quantMatrix ψ (2 * M) (a * b))‖ ≤ ε := by
  have : CompleteSpace (Matrix ι ι R) := completeSpace_matrix
  filter_upwards [Bergman.eventually_norm_toOperator_quantize_mul_sub_le (matrixFunction ψ a)
    (matrixFunction ψ b) (D.phase_matrixFunction b) hε] with M hM
  rwa [quantMatrix_eq_comp, quantMatrix_eq_comp, quantMatrix_eq_comp, map_sub,
    blockOperator_apply, blockOperator_apply, map_mul, map_mul, AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

/-- The quantisation of an intertwiner is one. -/
theorem intertwines_quantMatrix (N : ℕ) {ρ : G →* Matrix ι ι ℂ} {e : Matrix ι ι S}
    (heq : Intertwines s ρ ρ e) :
    Intertwines σ (tensorRep (weightRep χ N) ρ) (tensorRep (weightRep χ N) ρ)
      (quantMatrix ψ N e) := fun g => by
  have : CompleteSpace (Matrix ι ι R) := completeSpace_matrix
  set C := Matrix.compAlgEquiv (Fin (N + 1)) ι R ℂ
  set z : Circle := χ g
  set F := matrixFunction ψ e
  have hF : (⟨fun ξ => twistAlgHom σ ρ g (F ξ),
      (continuous_twistAlgHom (D.continuous_action g) ρ).comp F.continuous⟩ :
      C(Bergman.Sphere, Matrix ι ι R)) = F.comp (Bergman.rotate z) := by
    refine ContinuousMap.ext fun ξ => ?_
    have hrot : Bergman.rotate z⁻¹ (Bergman.rotate z ξ) = ξ := by
      refine Subtype.ext (funext fun i => ?_)
      fin_cases i <;> simp [Bergman.rotate]
    have h : (ρ g).map (algebraMap ℂ R) * (F ξ).map (σ g) =
        F (Bergman.rotate z ξ) * (ρ g).map (algebraMap ℂ R) := by
      have h1 := congrArg (fun M : Matrix ι ι S => M.map fun a => ψ a (Bergman.rotate z ξ))
        (heq g)
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, AlgHom.commutes,
        ContinuousMap.sum_apply, ContinuousMap.mul_apply, D.equivariant,
        show χ g = z from rfl, hrot] at h2
      simpa [Matrix.mul_apply, F, Algebra.algebraMap_eq_smul_one] using h2
    change _ * _ * _ = F (Bergman.rotate z ξ)
    rw [h, Matrix.mul_assoc, ← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  have hQ : ∀ k l, (ρ g).map (algebraMap ℂ R) * (Bergman.quantize N F k l).map (σ g) =
      ((z : ℂ) ^ (l : ℕ) * conj (z : ℂ) ^ (k : ℕ)) •
        (Bergman.quantize N F k l * (ρ g).map (algebraMap ℂ R)) := fun k l => by
    have h1 := congrFun (congrFun (Bergman.map_quantize (twistAlgHom σ ρ g)
      (continuous_twistAlgHom (D.continuous_action g) ρ) N F) k) l
    rw [hF, Bergman.quantize_rotate, Matrix.map_apply] at h1
    rw [← smul_mul_assoc, ← h1]
    change _ = (ρ g).map (algebraMap ℂ R) * (Bergman.quantize N F k l).map (σ g) *
      (ρ g⁻¹).map (algebraMap ℂ R) * (ρ g).map (algebraMap ℂ R)
    rw [Matrix.mul_assoc _ _ ((ρ g).map _), ← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  set P := (ρ g).map (algebraMap ℂ R)
  have hrep : (tensorRep (weightRep χ N) ρ g).map (algebraMap ℂ R) =
      C (Matrix.diagonal fun k => ((z : ℂ) ^ (k : ℕ)) • P) := by
    ext ⟨k, i⟩ ⟨l, j⟩
    rcases eq_or_ne k l with rfl | h
    · simp [C, P, z, Algebra.algebraMap_eq_smul_one, smul_smul]
    · simp [C, P, z, h]
  have hmap : (quantMatrix ψ N e).map (σ g) =
      C ((Bergman.quantize N F).map fun b => b.map (σ g)) := by
    rw [quantMatrix_eq_comp]
    ext ⟨k, i⟩ ⟨l, j⟩
    simp [C, F]
  rw [hrep, hmap, quantMatrix_eq_comp, ← map_mul, ← map_mul]
  refine congrArg C (Matrix.ext fun k l => ?_)
  have hz : (z : ℂ) * conj (z : ℂ) = 1 := by
    rw [Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow]
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, smul_mul_assoc, hQ, smul_smul,
    mul_smul_comm]
  congr 1
  rw [mul_comm ((z : ℂ) ^ (l : ℕ)), ← mul_assoc, ← mul_pow, hz, one_pow, one_mul]

end Operator

end KTheory
