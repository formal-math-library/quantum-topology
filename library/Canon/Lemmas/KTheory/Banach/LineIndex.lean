/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.DifferenceBlock
import Canon.Lemmas.KTheory.Banach.LineQuantization
import Mathlib.Order.Filter.Germ.Basic

/-!
# The index of an equivariant idempotent on the projective line

The idempotent near the quantisation in degree `2 M` of an idempotent matrix of functions on the
projective line has a class in the equivariant `K_0` of the values.  For large `M` equivalent
idempotents give one class and sums give sums, so this is a homomorphism from the equivariant
`K_0` to the germs at infinity of sequences in the equivariant `K_0` of the values.

## Main results

* `KTheory.quantizedClass`: the class in one degree.
* `KTheory.eventually_quantizedClass_congr`: its invariance under equivalence in large degree.
* `KTheory.lineIndex`: the index homomorphism.
-/

open Filter Matrix Topology
open scoped Matrix.Norms.Operator

namespace KTheory

variable {G : Type*} [Group G] {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
  {S : Type*} [Ring S] [Algebra ℂ S] {ι κ : Type*}

section Algebra

omit [CompleteSpace R]

/-- The image of an almost idempotent element under a continuous algebra map is almost
idempotent. -/
theorem IsAlmostIdempotent.map {R' : Type*} [NormedRing R'] [NormedAlgebra ℂ R'] {q : R}
    (h : IsAlmostIdempotent q) (f : R →ₐ[ℂ] R') (hf : Continuous f) :
    IsAlmostIdempotent (f q) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (h.mul_left ‖(⟨f.toLinearMap, hf⟩ : R →L[ℂ] R')‖)
  rw [← map_mul, ← map_sub, ← map_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.le_opNorm (⟨f.toLinearMap, hf⟩ : R →L[ℂ] R') _) (by positivity)

/-- Pairs of matrices as block diagonal matrices on a renamed index type. -/
def blockDiagonalHom {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (a : γ ≃ α ⊕ β) :
    Matrix α α R × Matrix β β R →ₐ[ℂ] Matrix γ γ R where
  toFun p := (fromBlocks p.1 0 0 p.2).submatrix a a
  map_one' := by simp
  map_mul' p q := by rw [Prod.fst_mul, Prod.snd_mul, submatrix_mul_equiv, fromBlocks_multiply]; simp
  map_zero' := by simp
  map_add' p q := by
    ext i j
    rcases h : a i with x | x <;> rcases h' : a j with y | y <;> simp [h, h']
  commutes' c := by
    ext i j
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one,
      Prod.snd_one, submatrix_apply, Matrix.smul_apply]
    rcases h : a i with x | x <;> rcases h' : a j with y | y <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply] <;>
      simp [← a.apply_eq_iff_eq (x := i), h, h']

/-- The block diagonal map is continuous. -/
theorem continuous_blockDiagonalHom {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] (a : γ ≃ α ⊕ β) :
    Continuous (blockDiagonalHom (R := R) a) :=
  ((continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd
    ).matrix_submatrix a a)

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The quantisation of a block diagonal matrix. -/
theorem quantMatrix_fromBlocks (ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)) (N : ℕ) [CompleteSpace R]
    (a : Matrix ι ι S) (d : Matrix κ κ S) :
    quantMatrix ψ N (fromBlocks a 0 0 d) =
      (fromBlocks (quantMatrix ψ N a) 0 0 (quantMatrix ψ N d)).submatrix
        (Equiv.prodSumDistrib (Fin (N + 1)) ι κ) (Equiv.prodSumDistrib (Fin (N + 1)) ι κ) := by
  ext ⟨k, i | i⟩ ⟨l, j | j⟩ <;> simp [Bergman.quantize]

omit [Fintype ι] [DecidableEq ι] in
/-- The quantisation of zero. -/
theorem quantMatrix_zero (ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)) (N : ℕ) [CompleteSpace R] :
    quantMatrix ψ N (0 : Matrix ι ι S) = 0 := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp [Bergman.quantize]

end Algebra

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : G →* (S →ₐ[ℂ] S)} {σ : G →* (R →ₐ[ℂ] R)} {χ : G →* Circle}
  {ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)} (D : LineData s σ χ ψ)

include D

/-- The idempotent near a quantised intertwiner is an intertwiner. -/
theorem intertwines_spectralIdempotent_quantMatrix (N : ℕ) {ρ : G →* Matrix ι ι ℂ}
    {e : Matrix ι ι S} (heq : Intertwines s ρ ρ e)
    (h : IsAlmostIdempotent (quantMatrix ψ N e)) :
    Intertwines σ (tensorRep (weightRep χ N) ρ) (tensorRep (weightRep χ N) ρ)
      (spectralIdempotent (quantMatrix ψ N e)) := fun g => by
  have : CompleteSpace (Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R) := completeSpace_matrix
  exact (twistAlgHom_eq_self_iff g).1 (map_spectralIdempotent_eq_self h _
    (continuous_twistAlgHom (D.continuous_action g) _)
    ((twistAlgHom_eq_self_iff g).2 (intertwines_quantMatrix D N heq g)))

variable [TopologicalSpace G]

open scoped Classical in
/-- The class of the idempotent near the quantisation in degree `N`, and zero where the
quantisation is not almost idempotent. -/
noncomputable def quantizedClass (hχ : Continuous χ) (N : ℕ) {ρ : G →* Matrix ι ι ℂ}
    (hρ : Continuous ρ) {e : Matrix ι ι S} (heq : Intertwines s ρ ρ e) : equivariantK0 σ :=
  if h : IsAlmostIdempotent (quantMatrix ψ N e) then
    haveI : CompleteSpace (Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R) := completeSpace_matrix
    idemClass σ (tensorRep (weightRep χ N) ρ)
      (continuous_tensorRep (continuous_weightRep hχ N) hρ)
      (spectralIdempotent (quantMatrix ψ N e)) h.isIdempotentElem
      (intertwines_spectralIdempotent_quantMatrix D N heq h)
  else 0

attribute [local instance 2000] matrixNormTopology in
omit [TopologicalSpace G] in
/-- In large degree the quantisation of an idempotent is almost idempotent. -/
theorem eventually_isAlmostIdempotent {e : Matrix ι ι S} (he : IsIdempotentElem e) :
    ∀ᶠ M in atTop, IsAlmostIdempotent (quantMatrix ψ (2 * M) e) := by
  filter_upwards [eventually_norm_blockOperator_quantMatrix_mul_sub_le D e e
    (ε := 1 / 8) (by norm_num)] with M hM
  rw [he.eq] at hM
  exact (isNormRepresentation_blockOperator (ι := ι) (R := R) (2 * M)).isAlmostIdempotent
    (by linarith)

attribute [local instance 2000] matrixNormTopology in
omit [TopologicalSpace G] in
/-- In large degree elements that are inverse to each other between two idempotents give
inverse elements between the idempotents near the quantisations. -/
theorem eventually_exists_equivalence {e f u v : Matrix ι ι S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hvu : v * u = e) (huv : u * v = f) :
    ∀ᶠ M in atTop, IsAlmostIdempotent (quantMatrix ψ (2 * M) e) ∧
      IsAlmostIdempotent (quantMatrix ψ (2 * M) f) ∧
      ∃ u' v' : Matrix (Fin (2 * M + 1) × ι) (Fin (2 * M + 1) × ι) R,
        v' * u' = spectralIdempotent (quantMatrix ψ (2 * M) e) ∧
        u' * v' = spectralIdempotent (quantMatrix ψ (2 * M) f) ∧
        ∀ τ : Matrix (Fin (2 * M + 1) × ι) (Fin (2 * M + 1) × ι) R →ₐ[ℂ]
            Matrix (Fin (2 * M + 1) × ι) (Fin (2 * M + 1) × ι) R, Continuous τ →
          τ (quantMatrix ψ (2 * M) e) = quantMatrix ψ (2 * M) e →
          τ (quantMatrix ψ (2 * M) f) = quantMatrix ψ (2 * M) f →
          τ (quantMatrix ψ (2 * M) u) = quantMatrix ψ (2 * M) u →
          τ (quantMatrix ψ (2 * M) v) = quantMatrix ψ (2 * M) v →
          τ u' = u' ∧ τ v' = v' := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 4 * ‖matrixFunction ψ e‖ + 4 * ‖matrixFunction ψ f‖ +
    4 * ‖matrixFunction ψ u‖ + 4 * ‖matrixFunction ψ v‖ +
      4 * ‖matrixFunction ψ (1 : Matrix ι ι S)‖ + 1 := ⟨_, rfl⟩
  have n₁ := norm_nonneg (matrixFunction ψ e)
  have n₂ := norm_nonneg (matrixFunction ψ f)
  have n₃ := norm_nonneg (matrixFunction ψ u)
  have n₄ := norm_nonneg (matrixFunction ψ v)
  have n₅ := norm_nonneg (matrixFunction ψ (1 : Matrix ι ι S))
  have hB : 1 ≤ B := by linarith
  have hB15 : 0 < B ^ 15 := pow_pos (by linarith) 15
  have hε : (0 : ℝ) < 1 / (40000000 * B ^ 15) := one_div_pos.2 (by linarith)
  filter_upwards [eventually_norm_blockOperator_quantMatrix_mul_sub_le D e e hε,
    eventually_norm_blockOperator_quantMatrix_mul_sub_le D f f hε,
    eventually_norm_blockOperator_quantMatrix_mul_sub_le D v u hε,
    eventually_norm_blockOperator_quantMatrix_mul_sub_le D u v hε]
    with M hMe hMf hMvu hMuv
  rw [he.eq] at hMe
  rw [hf.eq] at hMf
  rw [hvu] at hMvu
  rw [huv] at hMuv
  have : CompleteSpace (Matrix (Fin (2 * M + 1) × ι) (Fin (2 * M + 1) × ι) R) :=
    completeSpace_matrix
  have hbd := fun x : Matrix ι ι S => norm_blockOperator_quantMatrix_le ψ M x
  have hb1 := hbd 1
  rw [quantMatrix_one] at hb1
  exact
    (isNormRepresentation_blockOperator (ι := ι) (R := R) (2 * M)).exists_equivalence_spectral
      hB (hb1.trans (by linarith)) ((hbd e).trans (by linarith)) ((hbd f).trans (by linarith))
      ((hbd u).trans (by linarith)) ((hbd v).trans (by linarith)) hMe hMf hMvu hMuv
      (by rw [mul_one_div, div_lt_one (by linarith)]; linarith)

/-- In large degree idempotents with mutually inverse intertwiners of one representation give
one class. -/
theorem eventually_quantizedClass_congr_square (hχ : Continuous χ) {ρ : G →* Matrix ι ι ℂ}
    (hρ : Continuous ρ) {e f u v : Matrix ι ι S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (heq : Intertwines s ρ ρ e) (hfq : Intertwines s ρ ρ f)
    (hu : Intertwines s ρ ρ u) (hv : Intertwines s ρ ρ v) (hvu : v * u = e) (huv : u * v = f) :
    ∀ᶠ M in atTop,
      quantizedClass D hχ (2 * M) hρ heq = quantizedClass D hχ (2 * M) hρ hfq := by
  filter_upwards [eventually_exists_equivalence D he hf hvu huv]
    with M ⟨hqe, hqf, u', v', h1, h2, hfix⟩
  have hfix' := fun g => hfix (twistAlgHom σ (tensorRep (weightRep χ (2 * M)) ρ) g)
    (continuous_twistAlgHom (D.continuous_action g) _)
    ((twistAlgHom_eq_self_iff g).2 (intertwines_quantMatrix D _ heq g))
    ((twistAlgHom_eq_self_iff g).2 (intertwines_quantMatrix D _ hfq g))
    ((twistAlgHom_eq_self_iff g).2 (intertwines_quantMatrix D _ hu g))
    ((twistAlgHom_eq_self_iff g).2 (intertwines_quantMatrix D _ hv g))
  rw [quantizedClass, quantizedClass, dif_pos hqe, dif_pos hqf]
  exact idemClass_congr _ _ _ _ _ _ ⟨u', v', h1, h2,
    fun g => (twistAlgHom_eq_self_iff g).1 (hfix' g).1,
    fun g => (twistAlgHom_eq_self_iff g).1 (hfix' g).2⟩

/-- The class of a block diagonal idempotent is the sum, in large degree. -/
theorem eventually_quantizedClass_fromBlocks (hχ : Continuous χ) {ρ : G →* Matrix ι ι ℂ}
    (hρ : Continuous ρ) {π : G →* Matrix κ κ ℂ} (hπ : Continuous π) {e : Matrix ι ι S}
    {d : Matrix κ κ S} (he : IsIdempotentElem e) (hd : IsIdempotentElem d)
    (heq : Intertwines s ρ ρ e) (hdq : Intertwines s π π d) :
    ∀ᶠ M in atTop,
      quantizedClass D hχ (2 * M) (continuous_blockRep hρ hπ)
          (heq.fromBlocks intertwines_zero intertwines_zero hdq) =
        quantizedClass D hχ (2 * M) hρ heq + quantizedClass D hχ (2 * M) hπ hdq := by
  filter_upwards [eventually_isAlmostIdempotent D he, eventually_isAlmostIdempotent D hd]
    with M hqe hqd
  set N := 2 * M
  have c₁ : CompleteSpace (Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R) := completeSpace_matrix
  have c₂ : CompleteSpace (Matrix (Fin (N + 1) × κ) (Fin (N + 1) × κ) R) := completeSpace_matrix
  set a := Equiv.prodSumDistrib (Fin (N + 1)) ι κ
  have hpair := hqe.prod hqd
  have hsp : spectralIdempotent (quantMatrix ψ N e, quantMatrix ψ N d) =
      (spectralIdempotent (quantMatrix ψ N e), spectralIdempotent (quantMatrix ψ N d)) :=
    Prod.ext (map_spectralIdempotent hpair (AlgHom.fst ℂ _ _) continuous_fst)
      (map_spectralIdempotent hpair (AlgHom.snd ℂ _ _) continuous_snd)
  have hq : quantMatrix ψ N (fromBlocks e 0 0 d) =
      blockDiagonalHom a (quantMatrix ψ N e, quantMatrix ψ N d) := quantMatrix_fromBlocks ψ N e d
  have hqb : IsAlmostIdempotent (quantMatrix ψ N (fromBlocks e 0 0 d)) := by
    rw [hq]
    exact hpair.map _ (continuous_blockDiagonalHom a)
  unfold quantizedClass
  rw [dif_pos hqe, dif_pos hqd, dif_pos hqb]
  have hsp' : spectralIdempotent (quantMatrix ψ N (fromBlocks e 0 0 d)) =
      (fromBlocks (spectralIdempotent (quantMatrix ψ N e)) 0 0
        (spectralIdempotent (quantMatrix ψ N d))).submatrix a a := by
    rw [hq, ← map_spectralIdempotent hpair _ (continuous_blockDiagonalHom a), hsp]
    rfl
  rw [← idemClass_fromBlocks _ _ hqe.isIdempotentElem hqd.isIdempotentElem
    (intertwines_spectralIdempotent_quantMatrix D N heq hqe)
    (intertwines_spectralIdempotent_quantMatrix D N hdq hqd)]
  refine (idemClass_congr _ _ _ _ _ _ ?_).symm
  have hrep : ∀ g, tensorRep (weightRep χ N) (blockRep ρ π) g =
      (blockRep (tensorRep (weightRep χ N) ρ) (tensorRep (weightRep χ N) π) g).submatrix a a := by
    intro g
    ext ⟨k, i | i⟩ ⟨l, j | j⟩ <;> simp [a]
  rw [hsp', funext hrep]
  exact idemEquiv_submatrix a
    (isIdempotentElem_fromBlocks hqe.isIdempotentElem hqd.isIdempotentElem)
    ((intertwines_spectralIdempotent_quantMatrix D N heq hqe).fromBlocks intertwines_zero
      intertwines_zero (intertwines_spectralIdempotent_quantMatrix D N hdq hqd))

/-- The zero idempotent has class zero in every degree. -/
theorem quantizedClass_zero (hχ : Continuous χ) (N : ℕ) {ρ : G →* Matrix ι ι ℂ}
    (hρ : Continuous ρ) :
    quantizedClass D hχ N hρ (e := 0) intertwines_zero = 0 := by
  have : CompleteSpace (Matrix (Fin (N + 1) × ι) (Fin (N + 1) × ι) R) := completeSpace_matrix
  have hq : IsIdempotentElem (quantMatrix ψ N (0 : Matrix ι ι S)) := by
    rw [quantMatrix_zero]; exact IsIdempotentElem.zero
  rw [quantizedClass, dif_pos (IsAlmostIdempotent.of_isIdempotentElem hq)]
  refine (idemClass_of_eq _ _ IsIdempotentElem.zero _ intertwines_zero ?_).trans
    (idemClass_zero _)
  rw [spectralIdempotent_of_isIdempotentElem hq, quantMatrix_zero]

/-- In large degree equivalent idempotents have one class. -/
theorem eventually_quantizedClass_congr (hχ : Continuous χ) {ρ : G →* Matrix ι ι ℂ}
    (hρ : Continuous ρ) {π : G →* Matrix κ κ ℂ} (hπ : Continuous π) {e : Matrix ι ι S}
    {d : Matrix κ κ S} (he : IsIdempotentElem e) (hd : IsIdempotentElem d)
    (heq : Intertwines s ρ ρ e) (hdq : Intertwines s π π d) (h : IdemEquiv s ρ e π d) :
    ∀ᶠ M in atTop,
      quantizedClass D hχ (2 * M) hρ heq = quantizedClass D hχ (2 * M) hπ hdq := by
  obtain ⟨u, v, hvu, huv, hu, hv⟩ := h
  have h0 : IsIdempotentElem (0 : Matrix ι ι S) := IsIdempotentElem.zero
  have h0' : IsIdempotentElem (0 : Matrix κ κ S) := IsIdempotentElem.zero
  filter_upwards [eventually_quantizedClass_congr_square D hχ (continuous_blockRep hρ hπ)
      (u := fromBlocks 0 0 u 0) (v := fromBlocks 0 v 0 0)
      (isIdempotentElem_fromBlocks he h0') (isIdempotentElem_fromBlocks h0 hd)
      (heq.fromBlocks intertwines_zero intertwines_zero intertwines_zero)
      (intertwines_zero.fromBlocks intertwines_zero intertwines_zero hdq)
      (intertwines_zero.fromBlocks intertwines_zero hu intertwines_zero)
      (intertwines_zero.fromBlocks hv intertwines_zero intertwines_zero)
      (by simp [fromBlocks_multiply, hvu]) (by simp [fromBlocks_multiply, huv]),
    eventually_quantizedClass_fromBlocks D hχ hρ hπ he h0' heq intertwines_zero,
    eventually_quantizedClass_fromBlocks D hχ hρ hπ h0 hd intertwines_zero hdq]
    with M h1 h2 h3
  rw [h1, quantizedClass_zero D hχ _ hπ, add_zero] at h2
  rw [h3, quantizedClass_zero D hχ _ hρ, zero_add] at h2
  exact h2.symm

/-- **The index on the projective line**: the homomorphism to the germs of the classes of the
quantisations in even degrees. -/
noncomputable def lineIndex (hχ : Continuous χ) :
    equivariantK0 s →+ Filter.Germ (atTop : Filter ℕ) (equivariantK0 σ) :=
  equivariantK0.lift
    (fun P => ((fun M => quantizedClass D hχ (2 * M) P.continuous_rep P.equivariant :
      ℕ → equivariantK0 σ) : Filter.Germ atTop (equivariantK0 σ)))
    (fun P Q h => Filter.Germ.coe_eq.2 (eventually_quantizedClass_congr D hχ _ _
      P.isIdempotentElem Q.isIdempotentElem _ _ h))
    (fun P Q => by
      rw [← Filter.Germ.coe_add]
      refine Filter.Germ.coe_eq.2 ?_
      filter_upwards [eventually_quantizedClass_congr D hχ (P.sum Q).continuous_rep
          (continuous_blockRep P.continuous_rep Q.continuous_rep) (P.sum Q).isIdempotentElem
          (isIdempotentElem_fromBlocks P.isIdempotentElem Q.isIdempotentElem)
          (P.sum Q).equivariant
          (Intertwines.fromBlocks P.equivariant intertwines_zero intertwines_zero Q.equivariant)
          (idemEquiv_sum_blocks P Q),
        eventually_quantizedClass_fromBlocks D hχ P.continuous_rep Q.continuous_rep
          P.isIdempotentElem Q.isIdempotentElem P.equivariant Q.equivariant] with M h1 h2
      exact h1.trans h2)

/-- The index of the class of an idempotent matrix on a finite index type. -/
theorem lineIndex_idemClass (hχ : Continuous χ) {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ)
    {e : Matrix ι ι S} (he : IsIdempotentElem e) (heq : Intertwines s ρ ρ e) :
    lineIndex D hχ (idemClass s ρ hρ e he heq) =
      ((fun M => quantizedClass D hχ (2 * M) hρ heq : ℕ → equivariantK0 σ) :
        Filter.Germ atTop (equivariantK0 σ)) := by
  unfold lineIndex idemClass
  rw [equivariantK0.lift_of]
  exact Filter.Germ.coe_eq.2 (eventually_quantizedClass_congr D hχ _ hρ
    (numbered s ρ hρ e he heq).isIdempotentElem he _ heq (idemEquiv_numbered s hρ he heq).symm)

end KTheory
