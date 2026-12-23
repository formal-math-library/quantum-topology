/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Tensor
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.Quantisation

/-!
# The quantisation of invariant matrices by coherent states

A compact group `K` that acts on a Banach algebra `R` acts on the square matrices over `R` through
a matrix representation.  The quantisation of a matrix by coherent states, flattened, is a matrix
over `R` that intertwines the tensor product of the representations, whatever the matrix is.

## Main results

* `KTheory.twistAction`: the action on the matrices.
* `KTheory.CoherentStates.quantMatrix`: the flattened quantisation of a matrix.
* `KTheory.CoherentStates.intertwines_quantMatrix`: it is an intertwiner.
* `KTheory.CoherentStates.isNormRepresentation_blockOperator`: the matrices as operators.
-/

open Filter Matrix MeasureTheory Topology
open scoped Matrix.Norms.Operator Kronecker

namespace KTheory

section Action

variable {K : Type*} [Group K] {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The action on the square matrices through a representation. -/
noncomputable def twistAction (σ : K →* (R →ₐ[ℂ] R)) (ρ : K →* Matrix ι ι ℂ) :
    K →* (Matrix ι ι R →ₐ[ℂ] Matrix ι ι R) where
  toFun := twistAlgHom σ ρ
  map_one' := AlgHom.ext fun m => (twistAlgHom_eq_self_iff 1).2 (by ext i j; simp)
  map_mul' g h := AlgHom.ext fun m => by
    change (ρ (g * h)).map (algebraMap ℂ R) * m.map (σ (g * h)) * (ρ (g * h)⁻¹).map (algebraMap ℂ R)
      = (ρ g).map (algebraMap ℂ R) * ((ρ h).map (algebraMap ℂ R) * m.map (σ h) *
        (ρ h⁻¹).map (algebraMap ℂ R)).map (σ g) * (ρ g⁻¹).map (algebraMap ℂ R)
    have hs : ∀ A : Matrix ι ι ℂ, (A.map (algebraMap ℂ R)).map (σ g) = A.map (algebraMap ℂ R) :=
      fun A => by ext i j; simp
    have hm : m.map (σ (g * h)) = (m.map (σ h)).map (σ g) := by
      ext i j
      simp [map_mul σ]
    rw [hm, _root_.mul_inv_rev, map_mul, map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, hs, hs]
    simp only [Matrix.mul_assoc]

/-- The values of the action on the matrices. -/
theorem twistAction_apply (σ : K →* (R →ₐ[ℂ] R)) (ρ : K →* Matrix ι ι ℂ) (g : K)
    (m : Matrix ι ι R) : twistAction σ ρ g m =
      (ρ g).map (algebraMap ℂ R) * m.map (σ g) * (ρ g⁻¹).map (algebraMap ℂ R) := rfl

attribute [local instance 2000] matrixNormTopology in
/-- The action on the matrices is continuous. -/
theorem continuous_twistAction [TopologicalSpace K] [IsTopologicalGroup K] {σ : K →* (R →ₐ[ℂ] R)}
    (hσ : Continuous fun q : K × R => σ q.1 q.2) {ρ : K →* Matrix ι ι ℂ} (hρ : Continuous ρ) :
    Continuous fun q : K × Matrix ι ι R => twistAction σ ρ q.1 q.2 := by
  have h : ∀ {f : K × Matrix ι ι R → K}, Continuous f →
      Continuous fun q => (ρ (f q)).map (algebraMap ℂ R) := fun hf =>
    continuous_matrix fun i j =>
      (continuous_algebraMap ℂ R).comp ((hρ.comp hf).matrix_elem i j)
  exact ((h continuous_fst).matrix_mul (continuous_matrix fun i j =>
    hσ.comp (continuous_fst.prodMk (continuous_snd.matrix_elem i j)))).matrix_mul
      (h continuous_fst.inv)

/-- The entries of the transforms of a matrix are continuous functions on the group. -/
theorem continuous_twistAction_entry [TopologicalSpace K] [IsTopologicalGroup K]
    {σ : K →* (R →ₐ[ℂ] R)} (hσ : Continuous fun q : K × R => σ q.1 q.2) {ρ : K →* Matrix ι ι ℂ}
    (hρ : Continuous ρ) (m : Matrix ι ι R) (i j : ι) :
    Continuous fun g => twistAction σ ρ g m i j := by
  have h : ∀ {f : K → K}, Continuous f → Continuous fun g => (ρ (f g)).map (algebraMap ℂ R) :=
    fun hf => continuous_matrix fun i j =>
      (continuous_algebraMap ℂ R).comp ((hρ.comp hf).matrix_elem i j)
  have h' : Continuous fun g => m.map (σ g) :=
    continuous_matrix fun i j => hσ.comp (continuous_id.prodMk continuous_const)
  exact (((h continuous_id).matrix_mul h').matrix_mul (h continuous_inv)).matrix_elem i j

end Action

namespace CoherentStates

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (S : CoherentStates K) (N : ℕ)
  {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {σ : K →* (R →ₐ[ℂ] R)}
  (hσ : Continuous fun q : K × R => σ q.1 q.2) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : K →* Matrix ι ι ℂ} (hρ : Continuous ρ)

/-- The quantisation of a matrix, flattened. -/
noncomputable def quantMatrix (e : Matrix ι ι R) :
    Matrix (Fin (S.dim N) × ι) (Fin (S.dim N) × ι) R :=
  Matrix.compAlgEquiv (Fin (S.dim N)) ι R ℂ (S.quantize N (continuous_twistAction hσ hρ) e)

/-- The quantisation of a matrix is the flattened matrix of its orbit. -/
theorem quantMatrix_eq (e : Matrix ι ι R) : S.quantMatrix N hσ hρ e =
    Matrix.compAlgEquiv (Fin (S.dim N)) ι R ℂ
      (S.quantize N (continuous_twistAction hσ hρ) e) := rfl

variable [CompleteSpace R]

/-- The entries of the quantisation of a matrix. -/
theorem quantMatrix_apply (e : Matrix ι ι R) (p q : Fin (S.dim N) × ι) :
    S.quantMatrix N hσ hρ e p q = ∫ g, ((S.dualFrame N).vec p.1 g * (S.dualFrame N).form q.1 g) •
      twistAction σ ρ g e p.2 q.2 ∂compactHaar K := by
  have : CompleteSpace (Matrix ι ι R) := completeSpace_matrix
  refine (ContinuousLinearMap.integral_comp_comm
    (⟨Matrix.entryLinearMap ℂ R p.2 q.2, continuous_id.matrix_elem p.2 q.2⟩ : Matrix ι ι R →L[ℂ] R)
    ((S.dualFrame N).integrable_entry (orbit (continuous_twistAction hσ hρ) e) p.1 q.1)).symm.trans
    (integral_congr_ae (.of_forall fun g => rfl))

/-- The quantisation of a matrix is an intertwiner. -/
theorem intertwines_quantMatrix (e : Matrix ι ι R) :
    Intertwines σ (tensorRep (S.rep N) ρ) (tensorRep (S.rep N) ρ) (S.quantMatrix N hσ hρ e) :=
    fun g => by
  have : CompleteSpace (Matrix ι ι R) := completeSpace_matrix
  set C := Matrix.compAlgEquiv (Fin (S.dim N)) ι R ℂ
  set Q := S.quantize N (continuous_twistAction hσ hρ) e
  set P := (ρ g).map (algebraMap ℂ R)
  set P' := (ρ g⁻¹).map (algebraMap ℂ R)
  have hPP : P' * P = 1 := by
    rw [← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h₁ := (twistAlgHom_eq_self_iff g).1
    (S.twistAlgHom_quantize N (continuous_twistAction hσ hρ) g e)
  have h₂ : Q.map (twistAction σ ρ g) = (Matrix.diagonal fun _ => P) *
      (Q.map fun b => b.map (σ g)) * Matrix.diagonal fun _ => P' := by
    ext k l : 2
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  have h₃ : (S.rep N g).map (algebraMap ℂ (Matrix ι ι R)) * (Matrix.diagonal fun _ => P) *
      (Q.map fun b => b.map (σ g)) =
        Q * ((S.rep N g).map (algebraMap ℂ (Matrix ι ι R)) * Matrix.diagonal fun _ => P) := by
    rw [← Matrix.mul_assoc, ← h₁, h₂]
    simp only [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, hPP]
    simp
  have h₄ : C ((S.rep N g).map (algebraMap ℂ (Matrix ι ι R)) * Matrix.diagonal fun _ => P) =
      (tensorRep (S.rep N) ρ g).map (algebraMap ℂ R) := by
    ext ⟨k, i⟩ ⟨l, j⟩
    simp [C, P, Algebra.algebraMap_eq_smul_one, smul_smul]
  have h₅ : C (Q.map fun b => b.map (σ g)) = (S.quantMatrix N hσ hρ e).map (σ g) := rfl
  rw [← h₄, ← h₅, ← map_mul, h₃, map_mul]
  rfl

attribute [local instance 2000] matrixNormTopology in
omit [CompleteSpace R] in
variable (R ι) in
/-- A matrix as an operator on functions with matrices as values. -/
noncomputable def blockOperator : Matrix (Fin (S.dim N) × ι) (Fin (S.dim N) × ι) R →L[ℂ]
    (C(K, Matrix ι ι R) →L[ℂ] C(K, Matrix ι ι R)) :=
  (S.dualFrame N).operator.comp
    (⟨(Matrix.compAlgEquiv (Fin (S.dim N)) ι R ℂ).symm.toLinearMap,
      continuous_matrix fun k l => continuous_matrix fun i j =>
        continuous_id.matrix_elem (k, i) (l, j)⟩ :
      Matrix (Fin (S.dim N) × ι) (Fin (S.dim N) × ι) R →L[ℂ] _)

attribute [local instance 2000] matrixNormTopology in
omit [CompleteSpace R] in
/-- The operator of a flattened matrix. -/
theorem blockOperator_apply (b : Matrix (Fin (S.dim N) × ι) (Fin (S.dim N) × ι) R) :
    S.blockOperator N R ι b =
      (S.dualFrame N).operator ((Matrix.compAlgEquiv (Fin (S.dim N)) ι R ℂ).symm b) := rfl

attribute [local instance 2000] matrixNormTopology in
/-- The operators form a norm representation of the matrix algebra. -/
theorem isNormRepresentation_blockOperator :
    IsNormRepresentation (M := Matrix (Fin (S.dim N) × ι) (Fin (S.dim N) × ι) R)
      (T := C(K, Matrix ι ι R) →L[ℂ] C(K, Matrix ι ι R)) (S.blockOperator N R ι) := by
  have : CompleteSpace (Matrix ι ι R) := completeSpace_matrix
  obtain ⟨C, hC0, hC⟩ :=
    ((S.dualFrame N).isNormRepresentation_operator (R := Matrix ι ι R)).exists_bound
  refine ⟨fun a b => ?_, Fintype.card (Fin (S.dim N) × ι) * (Fintype.card (Fin (S.dim N) × ι) * C),
    by positivity, fun a => ?_⟩
  · rw [blockOperator_apply, map_mul]
    exact (S.dualFrame N).isNormRepresentation_operator.map_mul _ _
  · refine (norm_matrix_le_sum a).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
      Finset.sum_le_card_nsmul _ _ (C * ‖S.blockOperator N R ι a‖) fun q _ => ?_).trans_eq ?_)
    · exact ((norm_matrix_entry_le
        ((Matrix.compAlgEquiv (Fin (S.dim N)) ι R ℂ).symm a p.1 q.1) p.2 q.2).trans
        (norm_matrix_entry_le _ p.1 q.1)).trans (hC _)
    · simp [Finset.card_univ, mul_assoc]

/-- The quantisations of a matrix are bounded. -/
theorem norm_blockOperator_quantMatrix_le (e : Matrix ι ι R) :
    ‖S.blockOperator N R ι (S.quantMatrix N hσ hρ e)‖ ≤
      S.growth ^ 2 * ‖orbit (continuous_twistAction hσ hρ) e‖ := by
  have : CompleteSpace (Matrix ι ι R) := completeSpace_matrix
  rw [blockOperator_apply, quantMatrix_eq, AlgEquiv.symm_apply_apply]
  exact S.norm_operator_quantize_le N (continuous_twistAction hσ hρ) e

/-- The quantisations of matrices are asymptotically multiplicative when the second matrix is
invariant. -/
theorem eventually_norm_blockOperator_quantMatrix_mul_sub_le (e : Matrix ι ι R)
    {f : Matrix ι ι R} (hf : ∀ t, ‖S.overlap t‖ = 1 → twistAction σ ρ t f = f) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ‖S.blockOperator N R ι (S.quantMatrix N hσ hρ e * S.quantMatrix N hσ hρ f -
      S.quantMatrix N hσ hρ (e * f))‖ ≤ ε := by
  have : CompleteSpace (Matrix ι ι R) := completeSpace_matrix
  filter_upwards [S.eventually_norm_operator_quantize_mul_sub_le (continuous_twistAction hσ hρ) e hf
    hε] with N hN
  rwa [blockOperator_apply, quantMatrix_eq, quantMatrix_eq, quantMatrix_eq, ← map_mul, ← map_sub,
    AlgEquiv.symm_apply_apply]

end CoherentStates

end KTheory
