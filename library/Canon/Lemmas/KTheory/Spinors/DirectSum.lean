/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SymbolTransfer
import Canon.Lemmas.KTheory.CompactThom.SumSymbol
import Canon.Lemmas.KTheory.Spinors.ThomSymbol

/-!
# Spinors of a direct sum

The graded tensor product of spinors of two representations is a module of spinors of their
direct sum.

## Main results

* `KTheory.SpinorModule.prod`: the spinors of a direct sum.
* `KTheory.SpinorModule.symbolClass_prod`: the class of their symbol.
-/

noncomputable section

open Filter Matrix Topology
open scoped Kronecker OnePoint

namespace KTheory

open CompactOperatorBundle

/-- The matrix of a bijection is unitary. -/
theorem conjTranspose_mul_one_submatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (a : n ≃ m) :
    ((1 : Matrix m m ℂ).submatrix id a)ᴴ * (1 : Matrix m m ℂ).submatrix id a = 1 ∧
      (1 : Matrix m m ℂ).submatrix id a * ((1 : Matrix m m ℂ).submatrix id a)ᴴ = 1 := by
  rw [conjTranspose_submatrix, conjTranspose_one]
  exact ⟨(submatrix_mul_equiv _ _ _ (Equiv.refl _) _).trans (by simp),
    (submatrix_mul_equiv _ _ _ a _).trans (by simp)⟩

section reindex

variable {G X ι κ ι' κ' : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] {ρ : G →* Matrix ι ι ℂ}
  {π : G →* Matrix κ κ ℂ} {ρ' : G →* Matrix ι' ι' ℂ} {π' : G →* Matrix κ' κ' ℂ}
  {c : X → Matrix κ ι ℂ} {c' : X → Matrix κ' ι' ℂ} {q : X → ℝ}

/-- Other numberings of the bases do not change the class of a symbol. -/
theorem IsProperSymbol.symbolClass_reindex (hc : IsProperSymbol ρ π c q)
    (hc' : IsProperSymbol ρ' π' c' q) (e : ι' ≃ ι) (f : κ' ≃ κ)
    (hρe : ∀ g, (ρ g).submatrix e e = ρ' g) (hπf : ∀ g, (π g).submatrix f f = π' g)
    (hcc : ∀ x, (c x).submatrix f e = c' x) (hρ : Continuous ρ) (hπ : Continuous π)
    (hρ' : Continuous ρ') (hπ' : Continuous π') :
    hc'.symbolClass hρ' hπ' = hc.symbolClass hρ hπ := by
  refine hc.symbolClass_conj hc' ((1 : Matrix ι ι ℂ).submatrix id e)
    ((1 : Matrix κ κ ℂ).submatrix id f) (conjTranspose_mul_one_submatrix e).1
    (conjTranspose_mul_one_submatrix e).2 (conjTranspose_mul_one_submatrix f).1
    (conjTranspose_mul_one_submatrix f).2 (fun g => ?_) (fun g => ?_) (fun x => ?_) hρ hπ hρ' hπ'
  · rw [← hρe]
    refine Eq.trans ?_ (submatrix_mul_equiv (1 : Matrix ι ι ℂ) (ρ g) id e e).symm
    rw [Matrix.one_mul]
    exact (submatrix_mul_equiv (ρ g) (1 : Matrix ι ι ℂ) id (Equiv.refl _) e).trans (by simp)
  · rw [← hπf]
    refine Eq.trans ?_ (submatrix_mul_equiv (1 : Matrix κ κ ℂ) (π g) id f f).symm
    rw [Matrix.one_mul]
    exact (submatrix_mul_equiv (π g) (1 : Matrix κ κ ℂ) id (Equiv.refl _) f).trans (by simp)
  · rw [← hcc]
    refine Eq.trans ?_ (submatrix_mul_equiv (1 : Matrix κ κ ℂ) (c x) id f e).symm
    rw [Matrix.one_mul]
    exact (submatrix_mul_equiv (c x) (1 : Matrix ι ι ℂ) id (Equiv.refl _) e).trans (by simp)

end reindex

namespace SpinorModule

variable {G V W : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [MulAction G W] {q : V → ℝ} {r : W → ℝ} (S : SpinorModule G V q) (T : SpinorModule G W r)

/-- The numbering of pairs of spinors. -/
def pairIndex (m n : ℕ) : Fin (2 ^ m) × Fin (2 ^ n) ≃ Fin (2 ^ (m + n)) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 m n).symm)

/-- The grading operator: one on the even spinors and minus one on the odd ones. -/
def gradingMatrix : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ :=
  diagonal fun i => if S.even i then 1 else -1

/-- The grading operator is an involution. -/
theorem gradingMatrix_mul_self : S.gradingMatrix * S.gradingMatrix = 1 := by
  rw [gradingMatrix, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  split <;> simp

/-- The grading operator is self-adjoint. -/
theorem conjTranspose_gradingMatrix : S.gradingMatrixᴴ = S.gradingMatrix := by
  rw [gradingMatrix, diagonal_conjTranspose]
  congr 1
  funext i
  rw [Pi.star_apply]
  split <;> simp

/-- The grading operator anticommutes with Clifford multiplication. -/
theorem gradingMatrix_clifford (v : V) :
    S.gradingMatrix * S.clifford v = -(S.clifford v * S.gradingMatrix) := by
  ext i j
  rw [gradingMatrix, diagonal_mul, Matrix.neg_apply, mul_diagonal]
  by_cases h : S.even i = S.even j
  · simp [S.clifford_odd v i j h]
  · cases hi : S.even i <;> cases hj : S.even j <;> simp_all

/-- The grading operator is equivariant. -/
theorem rep_gradingMatrix (g : G) :
    S.rep g * S.gradingMatrix = S.gradingMatrix * S.rep g := by
  ext i j
  rw [gradingMatrix, diagonal_mul, mul_diagonal]
  by_cases h : S.even i = S.even j
  · rw [h, mul_comm]
  · simp [S.rep_even g i j h]

/-- Clifford multiplication of a direct sum on pairs of spinors. -/
def sumClifford (v : V × W) :
    Matrix (Fin (2 ^ S.m) × Fin (2 ^ T.m)) (Fin (2 ^ S.m) × Fin (2 ^ T.m)) ℂ :=
  S.clifford v.1 ⊗ₖ 1 + S.gradingMatrix ⊗ₖ T.clifford v.2

/-- The square of Clifford multiplication of a direct sum is the sum of the forms. -/
theorem sumClifford_mul_self (v : V × W) :
    S.sumClifford T v * S.sumClifford T v = ((q v.1 + r v.2 : ℝ) : ℂ) • 1 := by
  simp only [sumClifford, add_mul, mul_add, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    S.clifford_mul_self, T.clifford_mul_self, S.gradingMatrix_mul_self, S.gradingMatrix_clifford]
  rw [← neg_one_smul ℂ (S.clifford v.1 * S.gradingMatrix), smul_kronecker, smul_kronecker,
    kronecker_smul, one_kronecker_one]
  push_cast
  module

/-- The **spinors of a direct sum**: the graded tensor product of the spinors of the summands. -/
def prod : SpinorModule G (V × W) fun v => q v.1 + r v.2 where
  m := S.m + T.m
  finiteDimensional := by
    have := S.finiteDimensional
    have := T.finiteDimensional
    infer_instance
  finrank_eq := by
    have := S.finiteDimensional
    have := T.finiteDimensional
    rw [Module.finrank_prod, S.finrank_eq, T.finrank_eq, mul_add]
  rep := ((reindexAlgEquiv ℂ ℂ (pairIndex S.m T.m) : _ →* _)).comp (tensorRep S.rep T.rep)
  continuous_rep :=
    (continuous_tensorRep S.continuous_rep T.continuous_rep).matrix_submatrix _ _
  rep_mem_unitary g := by
    have h₁ := mem_unitaryGroup_iff.1 (S.rep_mem_unitary g)
    have h₂ := mem_unitaryGroup_iff.1 (T.rep_mem_unitary g)
    refine mem_unitaryGroup_iff.2 ?_
    change (S.rep g ⊗ₖ T.rep g).submatrix _ _ * ((S.rep g ⊗ₖ T.rep g).submatrix _ _)ᴴ = 1
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul,
      ← star_eq_conjTranspose, ← star_eq_conjTranspose, h₁, h₂, one_kronecker_one,
      submatrix_one_equiv]
  even i := S.even ((pairIndex S.m T.m).symm i).1 == T.even ((pairIndex S.m T.m).symm i).2
  rep_even g i j h := by
    change S.rep g _ _ * T.rep g _ _ = 0
    by_cases h₁ : S.even ((pairIndex S.m T.m).symm i).1 = S.even ((pairIndex S.m T.m).symm j).1
    · rw [T.rep_even g _ _ fun h₂ => h (by rw [h₁, h₂]), mul_zero]
    · rw [S.rep_even g _ _ h₁, zero_mul]
  clifford :=
    { toFun v := (S.sumClifford T v).submatrix (pairIndex S.m T.m).symm (pairIndex S.m T.m).symm
      map_add' v w := congrArg (fun M => submatrix M _ _)
        (show S.sumClifford T (v + w) = S.sumClifford T v + S.sumClifford T w by
          simp only [sumClifford, Prod.fst_add, Prod.snd_add, map_add, add_kronecker, kronecker_add]
          abel)
      map_smul' c v := congrArg (fun M => submatrix M _ _)
        (show S.sumClifford T (c • v) = c • S.sumClifford T v by
          simp only [sumClifford, Prod.smul_fst, Prod.smul_snd, map_smul, smul_kronecker,
            kronecker_smul, smul_add]) }
  continuous_clifford := by
    have h₁ := S.continuous_clifford.comp (continuous_fst (Y := W))
    have h₂ := T.continuous_clifford.comp (continuous_snd (X := V))
    exact continuous_matrix fun i j => ((h₁.matrix_elem _ _).mul continuous_const).add
      (continuous_const.mul (h₂.matrix_elem _ _))
  clifford_odd v i j h := by
    set a := (pairIndex S.m T.m).symm i
    set b := (pairIndex S.m T.m).symm j
    change (S.even a.1 == T.even a.2) = (S.even b.1 == T.even b.2) at h
    change S.clifford v.1 a.1 b.1 * (1 : Matrix _ _ ℂ) a.2 b.2 +
      S.gradingMatrix a.1 b.1 * T.clifford v.2 a.2 b.2 = 0
    have h₁ : S.clifford v.1 a.1 b.1 * (1 : Matrix _ _ ℂ) a.2 b.2 = 0 := by
      by_cases hab : a.2 = b.2
      · have key : ∀ {a b c : Bool}, (a == c) = (b == c) → a = b := by decide
        rw [S.clifford_odd _ _ _ (key (hab ▸ h)), zero_mul]
      · rw [one_apply_ne hab, mul_zero]
    have h₂ : S.gradingMatrix a.1 b.1 * T.clifford v.2 a.2 b.2 = 0 := by
      by_cases hab : a.1 = b.1
      · have key : ∀ {a b c : Bool}, (a == b) = (a == c) → b = c := by decide
        rw [T.clifford_odd _ _ _ (key (hab ▸ h)), mul_zero]
      · rw [gradingMatrix, diagonal_apply_ne _ hab, zero_mul]
    rw [h₁, h₂, add_zero]
  clifford_conjTranspose v := by
    change ((S.sumClifford T v).submatrix _ _)ᴴ = _
    rw [conjTranspose_submatrix, sumClifford, conjTranspose_add, conjTranspose_kronecker,
      conjTranspose_kronecker, conjTranspose_one, S.clifford_conjTranspose,
      T.clifford_conjTranspose, S.conjTranspose_gradingMatrix]
    rfl
  clifford_mul_self v := by
    change (S.sumClifford T v).submatrix _ _ * (S.sumClifford T v).submatrix _ _ = _
    rw [submatrix_mul_equiv, sumClifford_mul_self, submatrix_smul, Pi.smul_apply, Pi.smul_apply,
      submatrix_one_equiv]
  rep_clifford g v := by
    change (S.rep g ⊗ₖ T.rep g).submatrix _ _ * (S.sumClifford T v).submatrix _ _ =
      (S.sumClifford T (g • v)).submatrix _ _ * (S.rep g ⊗ₖ T.rep g).submatrix _ _
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
    congr 1
    simp only [sumClifford, mul_add, add_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      S.rep_clifford, T.rep_clifford, S.rep_gradingMatrix, Prod.smul_fst, Prod.smul_snd]
  continuous_form :=
    (S.continuous_form.comp continuous_fst).add (T.continuous_form.comp continuous_snd)
  tendsto_form := by
    rw [← Filter.coprod_cocompact, Filter.coprod, tendsto_sup]
    exact ⟨tendsto_atTop_mono (fun v => le_add_of_nonneg_right (T.form_nonneg v.2))
        (S.tendsto_form.comp tendsto_comap),
      tendsto_atTop_mono (fun v => le_add_of_nonneg_left (S.form_nonneg v.1))
        (T.tendsto_form.comp tendsto_comap)⟩
  form_pos v hv := by
    by_cases h : v.1 = 0
    · exact add_pos_of_nonneg_of_pos (S.form_nonneg _) (T.form_pos _ fun h' => hv (Prod.ext h h'))
    · exact add_pos_of_pos_of_nonneg (S.form_pos _ h) (T.form_nonneg _)

/-- A pair of spinors is even if both have the same parity. -/
theorem prod_even (a : Fin (2 ^ S.m) × Fin (2 ^ T.m)) :
    (S.prod T).even (pairIndex S.m T.m a) = (S.even a.1 == T.even a.2) := by
  change (S.even ((pairIndex S.m T.m).symm _).1 == T.even ((pairIndex S.m T.m).symm _).2) = _
  rw [Equiv.symm_apply_apply]

/-- The even spinors of a direct sum are pairs of even spinors and pairs of odd ones. -/
def evenPairs : (S.EvenIndex × T.EvenIndex) ⊕ (S.OddIndex × T.OddIndex) ≃ (S.prod T).EvenIndex :=
  Equiv.ofBijective (Sum.elim
    (fun a => ⟨pairIndex S.m T.m (a.1.1, a.2.1), by rw [prod_even, a.1.2, a.2.2, beq_self_eq_true]⟩)
    (fun a => ⟨pairIndex S.m T.m (a.1.1, a.2.1), by
      rw [prod_even, Bool.eq_false_of_not_eq_true a.1.2, Bool.eq_false_of_not_eq_true a.2.2,
        beq_self_eq_true]⟩)) <| by
    constructor
    · rintro (a | a) (b | b) h
      all_goals
        have h' := (pairIndex S.m T.m).injective (congrArg Subtype.val h)
        have h₁ := congrArg Prod.fst h'
        have h₂ := congrArg Prod.snd h'
      · exact congrArg _ (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))
      · exact absurd ((congrArg S.even h₁).symm.trans a.1.2) b.1.2
      · exact absurd ((congrArg S.even h₁).trans b.1.2) a.1.2
      · exact congrArg _ (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))
    · rintro ⟨i, hi⟩
      obtain ⟨a, rfl⟩ := (pairIndex S.m T.m).surjective i
      have hi' := eq_of_beq ((S.prod_even T a).symm.trans hi)
      by_cases h : S.even a.1 = true
      · exact ⟨.inl (⟨_, h⟩, ⟨_, hi'.symm.trans h⟩), rfl⟩
      · exact ⟨.inr (⟨_, h⟩, ⟨_, fun h' => h (hi'.trans h')⟩), rfl⟩

/-- The odd spinors of a direct sum are pairs of an odd and an even spinor in either order. -/
def oddPairs : (S.OddIndex × T.EvenIndex) ⊕ (S.EvenIndex × T.OddIndex) ≃ (S.prod T).OddIndex :=
  Equiv.ofBijective (Sum.elim
    (fun a => ⟨pairIndex S.m T.m (a.1.1, a.2.1), by
      rw [prod_even, Bool.eq_false_of_not_eq_true a.1.2, a.2.2]
      decide⟩)
    (fun a => ⟨pairIndex S.m T.m (a.1.1, a.2.1), by
      rw [prod_even, a.1.2, Bool.eq_false_of_not_eq_true a.2.2]
      decide⟩)) <| by
    constructor
    · rintro (a | a) (b | b) h
      all_goals
        have h' := (pairIndex S.m T.m).injective (congrArg Subtype.val h)
        have h₁ := congrArg Prod.fst h'
        have h₂ := congrArg Prod.snd h'
      · exact congrArg _ (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))
      · exact absurd ((congrArg S.even h₁).trans b.1.2) a.1.2
      · exact absurd ((congrArg S.even h₁).symm.trans a.1.2) b.1.2
      · exact congrArg _ (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))
    · rintro ⟨i, hi⟩
      obtain ⟨a, rfl⟩ := (pairIndex S.m T.m).surjective i
      have hi' : S.even a.1 ≠ T.even a.2 := fun h => hi ((S.prod_even T a).trans (beq_iff_eq.2 h))
      by_cases h : S.even a.1 = true
      · exact ⟨.inr (⟨_, h⟩, ⟨_, fun h' => hi' (h.trans h'.symm)⟩), rfl⟩
      · exact ⟨.inl (⟨_, h⟩, ⟨_, Bool.eq_true_of_not_eq_false fun h' =>
          hi' ((Bool.eq_false_of_not_eq_true h).trans h'.symm)⟩), rfl⟩

/-- The representation on pairs of spinors. -/
theorem prod_rep_apply (g : G) (a b : Fin (2 ^ S.m) × Fin (2 ^ T.m)) :
    (S.prod T).rep g (pairIndex S.m T.m a) (pairIndex S.m T.m b) =
      S.rep g a.1 b.1 * T.rep g a.2 b.2 := by
  change (S.rep g ⊗ₖ T.rep g) ((pairIndex S.m T.m).symm _) ((pairIndex S.m T.m).symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- Clifford multiplication on pairs of spinors. -/
theorem prod_clifford_apply (v : V × W) (a b : Fin (2 ^ S.m) × Fin (2 ^ T.m)) :
    (S.prod T).clifford v (pairIndex S.m T.m a) (pairIndex S.m T.m b) =
      S.clifford v.1 a.1 b.1 * (1 : Matrix _ _ ℂ) a.2 b.2 +
        S.gradingMatrix a.1 b.1 * T.clifford v.2 a.2 b.2 := by
  change S.sumClifford T v ((pairIndex S.m T.m).symm _) ((pairIndex S.m T.m).symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

variable [T2Space V] [T2Space W]

/-- The class of the symbol of the spinors of a direct sum is that of the sum of the symbols. -/
theorem symbolClass_prod [ContinuousConstSMul G V] [ContinuousConstSMul G W] :
    (S.prod T).isProperSymbol.symbolClass (S.prod T).continuous_evenRep
        (S.prod T).continuous_oddRep =
      (S.isProperSymbol.sum T.isProperSymbol).symbolClass
        (continuous_blockRep (continuous_tensorRep S.continuous_evenRep T.continuous_evenRep)
          (continuous_tensorRep S.continuous_oddRep T.continuous_oddRep))
        (continuous_blockRep (continuous_tensorRep S.continuous_oddRep T.continuous_evenRep)
          (continuous_tensorRep S.continuous_evenRep T.continuous_oddRep)) := by
  refine ((S.prod T).isProperSymbol.symbolClass_reindex _ (S.evenPairs T) (S.oddPairs T)
    (fun g => ?_) (fun g => ?_) (fun v => ?_) _ _ _ _).symm
  · ext (a | a) (b | b)
    · exact S.prod_rep_apply T g _ _
    · exact (S.prod_rep_apply T g _ _).trans (by
        rw [S.rep_even g _ _ fun h => b.1.2 (h.symm.trans a.1.2), zero_mul]; rfl)
    · exact (S.prod_rep_apply T g _ _).trans (by
        rw [S.rep_even g _ _ fun h => a.1.2 (h.trans b.1.2), zero_mul]; rfl)
    · exact S.prod_rep_apply T g _ _
  · ext (a | a) (b | b)
    · exact S.prod_rep_apply T g _ _
    · exact (S.prod_rep_apply T g _ _).trans (by
        rw [S.rep_even g _ _ fun h => a.1.2 (h.trans b.1.2), zero_mul]; rfl)
    · exact (S.prod_rep_apply T g _ _).trans (by
        rw [S.rep_even g _ _ fun h => b.1.2 (h.symm.trans a.1.2), zero_mul]; rfl)
    · exact S.prod_rep_apply T g _ _
  · ext (a | a) (b | b)
    all_goals refine (S.prod_clifford_apply T v _ _).trans ?_
    · change S.clifford v.1 a.1.1 b.1.1 * (1 : Matrix _ _ ℂ) a.2.1 b.2.1 +
        S.gradingMatrix a.1.1 b.1.1 * T.clifford v.2 a.2.1 b.2.1 =
        S.clifford v.1 a.1.1 b.1.1 * (1 : Matrix _ _ ℂ) a.2 b.2
      rw [T.clifford_odd _ _ _ (a.2.2.trans b.2.2.symm), mul_zero, add_zero]
      simp [Matrix.one_apply, Subtype.ext_iff]
    · have hc : star (T.clifford v.2 b.2.1 a.2.1) = T.clifford v.2 a.2.1 b.2.1 :=
        congrFun (congrFun (T.clifford_conjTranspose v.2) a.2.1) b.2.1
      change S.clifford v.1 a.1.1 b.1.1 * (1 : Matrix _ _ ℂ) a.2.1 b.2.1 +
        S.gradingMatrix a.1.1 b.1.1 * T.clifford v.2 a.2.1 b.2.1 =
        -((1 : Matrix S.OddIndex S.OddIndex ℂ) a.1 b.1 * star (T.clifford v.2 b.2.1 a.2.1))
      rw [S.clifford_odd _ _ _ ((Bool.eq_false_of_not_eq_true a.1.2).trans
        (Bool.eq_false_of_not_eq_true b.1.2).symm), zero_mul, zero_add, hc]
      by_cases h : a.1 = b.1
      · simp [gradingMatrix, Matrix.one_apply, h, b.1.2]
      · simp [gradingMatrix, h, Subtype.ext_iff.not.1 h]
    · change S.clifford v.1 a.1.1 b.1.1 * (1 : Matrix _ _ ℂ) a.2.1 b.2.1 +
        S.gradingMatrix a.1.1 b.1.1 * T.clifford v.2 a.2.1 b.2.1 =
        (1 : Matrix S.EvenIndex S.EvenIndex ℂ) a.1 b.1 * T.clifford v.2 a.2.1 b.2.1
      rw [S.clifford_odd _ _ _ (a.1.2.trans b.1.2.symm), zero_mul, zero_add]
      by_cases h : a.1 = b.1
      · simp [gradingMatrix, Matrix.one_apply, h, b.1.2]
      · simp [gradingMatrix, h, Subtype.ext_iff.not.1 h]
    · have hc : star (S.clifford v.1 b.1.1 a.1.1) = S.clifford v.1 a.1.1 b.1.1 :=
        congrFun (congrFun (S.clifford_conjTranspose v.1) a.1.1) b.1.1
      have h : a.1.1 ≠ b.1.1 := fun h => b.1.2 ((congrArg S.even h).symm.trans a.1.2)
      change S.clifford v.1 a.1.1 b.1.1 * (1 : Matrix _ _ ℂ) a.2.1 b.2.1 +
        S.gradingMatrix a.1.1 b.1.1 * T.clifford v.2 a.2.1 b.2.1 =
        star (S.clifford v.1 b.1.1 a.1.1) * (1 : Matrix T.OddIndex T.OddIndex ℂ) a.2 b.2
      rw [hc, gradingMatrix, diagonal_apply_ne _ h, zero_mul, add_zero]
      simp [Matrix.one_apply, Subtype.ext_iff]

end SpinorModule

end KTheory
