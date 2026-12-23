/-
Invariance of the torsion of a complex of four terms.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.FourTerm

/-!
# Expansions and changes of bases of a complex of four terms

The torsion of a complex of four terms does not change under changes of the bases with
determinants of square `1`, nor when a square block with such a determinant is cancelled.

* `Gauge.SplittingTorsion.fourTermTorsion_eq_of_expansion`: the general lemma.
* `Gauge.SplittingTorsion.fourTermTorsion_mul`, `Gauge.SplittingTorsion.fourTermTorsion_submatrix`:
  changes of the bases.
* `Gauge.SplittingTorsion.fourTermTorsion_cancel_one`: cancellation in the degrees one and two.
-/

open Matrix

noncomputable section

namespace Gauge.SplittingTorsion

instance {β γ δ : Type} : IsEmpty (FourTerm Empty β γ δ 0) := inferInstanceAs (IsEmpty Empty)

variable {α β γ δ α' β' γ' δ' : Type}
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype δ] [DecidableEq δ] [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
  [Fintype γ'] [DecidableEq γ'] [Fintype δ'] [DecidableEq δ']
  {d₀ : Matrix β α ℝ} {d₁ : Matrix γ β ℝ} {d₂ : Matrix δ γ ℝ}
  {d₀' : Matrix β' α' ℝ} {d₁' : Matrix γ' β' ℝ} {d₂' : Matrix δ' γ' ℝ}

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype δ] [DecidableEq δ] in
/-- The index sets above degree three are empty. -/
theorem isEmpty_fourTerm (n : ℕ) : IsEmpty (FourTerm α β γ δ (n + 4)) :=
  inferInstanceAs (IsEmpty Empty)

/-- **Expansions.**  Maps of cochains to the complex with primes and rows `Tᵢ` such that the
matrices of the rows of `Q`, of `T d` and of `T` have determinants of square `1`. -/
theorem fourTermTorsion_eq_of_expansion {σ₁ σ₂ σ₃ : Type} [Fintype σ₁] [Fintype σ₂] [Fintype σ₃]
    (h₁ : d₁ * d₀ = 0) (h₂ : d₂ * d₁ = 0) (h₁' : d₁' * d₀' = 0) (h₂' : d₂' * d₁' = 0)
    {Qα : Matrix α' α ℝ} {Qβ : Matrix β' β ℝ} {Qγ : Matrix γ' γ ℝ} {Qδ : Matrix δ' δ ℝ}
    (hQ₀ : d₀' * Qα = Qβ * d₀) (hQ₁ : d₁' * Qβ = Qγ * d₁) (hQ₂ : d₂' * Qγ = Qδ * d₂)
    (T₁ : Matrix σ₁ β ℝ) (T₂ : Matrix σ₂ γ ℝ) (T₃ : Matrix σ₃ δ ℝ)
    (E₀ : α' ⊕ σ₁ ≃ α) (E₁ : β' ⊕ (σ₂ ⊕ σ₁) ≃ β) (E₂ : γ' ⊕ (σ₃ ⊕ σ₂) ≃ γ) (E₃ : δ' ⊕ σ₃ ≃ δ)
    (hE₀ : ((fromRows Qα (T₁ * d₀)).submatrix E₀.symm id).det ^ 2 = 1)
    (hE₁ : ((fromRows Qβ (fromRows (T₂ * d₁) T₁)).submatrix E₁.symm id).det ^ 2 = 1)
    (hE₂ : ((fromRows Qγ (fromRows (T₃ * d₂) T₂)).submatrix E₂.symm id).det ^ 2 = 1)
    (hE₃ : ((fromRows Qδ T₃).submatrix E₃.symm id).det ^ 2 = 1) :
    fourTermTorsion d₀' d₁' d₂' = fourTermTorsion d₀ d₁ d₂ := by
  classical
  let P : ∀ n, Matrix (FourTerm α β γ δ n) (FourTerm α' β' γ' δ' n) ℝ := fun n => match n with
    | 0 => Qαᵀ
    | 1 => Qβᵀ
    | 2 => Qγᵀ
    | 3 => Qδᵀ
    | _ + 4 => 0
  let S : ∀ n, Matrix (FourTerm α β γ δ n) (FourTerm Empty σ₁ σ₂ σ₃ n) ℝ := fun n => match n with
    | 0 => 0
    | 1 => T₁ᵀ
    | 2 => T₂ᵀ
    | 3 => T₃ᵀ
    | _ + 4 => 0
  let E : ∀ n, FourTerm α' β' γ' δ' n ⊕
      (FourTerm Empty σ₁ σ₂ σ₃ (n + 1) ⊕ FourTerm Empty σ₁ σ₂ σ₃ n) ≃ FourTerm α β γ δ n :=
    fun n => match n with
    | 0 => ((Equiv.refl α').sumCongr (Equiv.sumEmpty σ₁ Empty)).trans E₀
    | 1 => E₁
    | 2 => E₂
    | 3 => ((Equiv.refl δ').sumCongr (Equiv.emptySum Empty σ₃)).trans E₃
    | _ + 4 => Equiv.equivOfIsEmpty (Empty ⊕ (Empty ⊕ Empty)) Empty
  have hP : ∀ n, fourTermDifferential d₀ d₁ d₂ n * P (n + 1) =
      P n * fourTermDifferential d₀' d₁' d₂' n := by
    intro n
    match n with
    | 0 =>
      change d₀ᵀ * Qβᵀ = Qαᵀ * d₀'ᵀ
      rw [← transpose_mul, ← transpose_mul, hQ₀]
    | 1 =>
      change d₁ᵀ * Qγᵀ = Qβᵀ * d₁'ᵀ
      rw [← transpose_mul, ← transpose_mul, hQ₁]
    | 2 =>
      change d₂ᵀ * Qδᵀ = Qγᵀ * d₂'ᵀ
      rw [← transpose_mul, ← transpose_mul, hQ₂]
    | _ + 3 =>
      change 0 * _ = _ * 0
      rw [Matrix.zero_mul, Matrix.mul_zero]
  have hdet : ∀ n, ((fromCols (P n)
      (fromCols (fourTermDifferential d₀ d₁ d₂ n * S (n + 1)) (S n))).submatrix id (E n).symm).det *
      ((fromCols (P n) (fromCols (fourTermDifferential d₀ d₁ d₂ n * S (n + 1)) (S n))).submatrix
        id (E n).symm).det = 1 := by
    intro n
    rw [← sq, ← det_transpose, transpose_submatrix]
    match n with
    | 0 =>
      rw [← hE₀]
      refine congrArg (fun A : Matrix α α ℝ => A.det ^ 2) ?_
      ext x y
      simp only [submatrix_apply, id_eq, transpose_apply, E, Equiv.symm_trans_apply]
      rcases E₀.symm x with i | i
      · rfl
      · exact congrFun₂ (transpose_mul T₁ d₀).symm y i
    | 1 =>
      rw [← hE₁]
      refine congrArg (fun A : Matrix β β ℝ => A.det ^ 2) ?_
      ext x y
      simp only [submatrix_apply, id_eq, transpose_apply, E]
      rcases E₁.symm x with i | i | i
      · rfl
      · exact congrFun₂ (transpose_mul T₂ d₁).symm y i
      · rfl
    | 2 =>
      rw [← hE₂]
      refine congrArg (fun A : Matrix γ γ ℝ => A.det ^ 2) ?_
      ext x y
      simp only [submatrix_apply, id_eq, transpose_apply, E]
      rcases E₂.symm x with i | i | i
      · rfl
      · exact congrFun₂ (transpose_mul T₃ d₂).symm y i
      · rfl
    | 3 =>
      rw [← hE₃]
      refine congrArg (fun A : Matrix δ δ ℝ => A.det ^ 2) ?_
      ext x y
      simp only [submatrix_apply, id_eq, transpose_apply, E, Equiv.symm_trans_apply]
      rcases E₃.symm x with i | i <;> rfl
    | m + 4 =>
      have := isEmpty_fourTerm (α := α) (β := β) (γ := γ) (δ := δ) m
      rw [det_isEmpty, one_pow]
  obtain ⟨hiff, habs⟩ := Torsion.abs_acyclicTorsion_eq_of_expansion_matrix
    (τ := FourTerm Empty σ₁ σ₂ σ₃)
    (fourTermDifferential d₀' d₁' d₂') (fourTermDifferential_mul h₁' h₂')
    (fourTermDifferential d₀ d₁ d₂) (fourTermDifferential_mul h₁ h₂) P hP S E hdet
    (fun n => Fintype.equivFin (FourTerm α' β' γ' δ' n))
    (fun n => Fintype.equivFin (FourTerm α β γ δ n)) 3
    (fun i hi => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by omega⟩
      have := isEmpty_fourTerm (α := α) (β := β) (γ := γ) (δ := δ) j
      exact Fintype.card_eq_zero)
  rw [fourTermTorsion, fourTermTorsion, dif_pos ⟨h₁', h₂'⟩, dif_pos ⟨h₁, h₂⟩]
  by_cases h : (Torsion.matrixComplex _ (fourTermDifferential_mul h₁' h₂')).Acyclic
  · rw [if_pos h, if_pos (hiff.2 h), habs h]
  · rw [if_neg h, if_neg (mt hiff.1 h)]

/-- **Changes of the bases** with determinants of square `1`. -/
theorem fourTermTorsion_mul (a : α' ≃ α) (b : β' ≃ β) (c : γ' ≃ γ) (e : δ' ≃ δ)
    {A : Matrix α' α ℝ} {B : Matrix β' β ℝ} {C : Matrix γ' γ ℝ} {D : Matrix δ' δ ℝ}
    (hA : (A.submatrix a.symm id).det ^ 2 = 1) (hB : (B.submatrix b.symm id).det ^ 2 = 1)
    (hC : (C.submatrix c.symm id).det ^ 2 = 1) (hD : (D.submatrix e.symm id).det ^ 2 = 1)
    (h₁ : d₁ * d₀ = 0) (h₂ : d₂ * d₁ = 0)
    (hQ₀ : d₀' * A = B * d₀) (hQ₁ : d₁' * B = C * d₁) (hQ₂ : d₂' * C = D * d₂) :
    fourTermTorsion d₀' d₁' d₂' = fourTermTorsion d₀ d₁ d₂ := by
  have cancel : ∀ {μ ν ν' m : Type} [Fintype ν] [DecidableEq ν] [Fintype ν'] (f : ν' ≃ ν)
      (P : Matrix ν' ν ℝ), (P.submatrix f.symm id).det ^ 2 = 1 → ∀ (X : Matrix m ν' ℝ),
      X * P = 0 → X = 0 := by
    intro μ ν ν' m _ _ _ f P hP X hX
    have hu : IsUnit (P.submatrix f.symm id).det := by
      refine isUnit_iff_ne_zero.2 fun h => ?_
      rw [h, zero_pow two_ne_zero] at hP
      exact zero_ne_one hP
    have h1 : X.submatrix id f.symm * P.submatrix f.symm id = 0 := by
      rw [submatrix_mul_equiv, hX, submatrix_zero, Pi.zero_apply, Pi.zero_apply]
    have h2 : X.submatrix id f.symm = 0 := by
      have := congrArg (fun Y => Y * (P.submatrix f.symm id)⁻¹) h1
      simp only [Matrix.mul_assoc, Matrix.zero_mul] at this
      rwa [mul_nonsing_inv _ hu, Matrix.mul_one] at this
    ext i j
    simpa using congrFun₂ h2 i (f j)
  have h₁' : d₁' * d₀' = 0 := cancel (μ := α) a A hA _ (by
    rw [Matrix.mul_assoc, hQ₀, ← Matrix.mul_assoc, hQ₁, Matrix.mul_assoc, h₁, Matrix.mul_zero])
  have h₂' : d₂' * d₁' = 0 := cancel (μ := β) b B hB _ (by
    rw [Matrix.mul_assoc, hQ₁, ← Matrix.mul_assoc, hQ₂, Matrix.mul_assoc, h₂, Matrix.mul_zero])
  refine fourTermTorsion_eq_of_expansion (σ₁ := Empty) (σ₂ := Empty) (σ₃ := Empty) h₁ h₂ h₁' h₂'
    hQ₀ hQ₁ hQ₂ 0 0 0 ((Equiv.sumEmpty _ _).trans a)
    (((Equiv.refl β').sumCongr (Equiv.sumEmpty _ _)).trans ((Equiv.sumEmpty _ _).trans b))
    (((Equiv.refl γ').sumCongr (Equiv.sumEmpty _ _)).trans ((Equiv.sumEmpty _ _).trans c))
    ((Equiv.sumEmpty _ _).trans e) ?_ ?_ ?_ ?_
  · exact hA ▸ congrArg (fun X : Matrix α α ℝ => X.det ^ 2) (by ext x y; simp)
  · exact hB ▸ congrArg (fun X : Matrix β β ℝ => X.det ^ 2) (by ext x y; simp)
  · exact hC ▸ congrArg (fun X : Matrix γ γ ℝ => X.det ^ 2) (by ext x y; simp)
  · exact hD ▸ congrArg (fun X : Matrix δ δ ℝ => X.det ^ 2) (by ext x y; simp)

/-- Other orders and names of the bases give the same torsion. -/
theorem fourTermTorsion_submatrix (a : α' ≃ α) (b : β' ≃ β) (c : γ' ≃ γ) (e : δ' ≃ δ)
    (h₁ : d₁ * d₀ = 0) (h₂ : d₂ * d₁ = 0) :
    fourTermTorsion (d₀.submatrix b a) (d₁.submatrix c b) (d₂.submatrix e c) =
      fourTermTorsion d₀ d₁ d₂ := by
  refine fourTermTorsion_mul a b c e (A := (1 : Matrix α α ℝ).submatrix a id)
    (B := (1 : Matrix β β ℝ).submatrix b id) (C := (1 : Matrix γ γ ℝ).submatrix c id)
    (D := (1 : Matrix δ δ ℝ).submatrix e id) ?_ ?_ ?_ ?_ h₁ h₂ ?_ ?_ ?_
  all_goals first
    | simp [submatrix_submatrix]; done
    | (rw [submatrix_mul_equiv, Matrix.mul_one]
       ext i j
       simp [Matrix.mul_apply, Matrix.one_apply])

/-- **Cancellation in the degrees one and two.**  A block `e` of `d₁` with determinant of square
`1` is cancelled. -/
theorem fourTermTorsion_cancel_one {k : Type} [Fintype k] [DecidableEq k] {a₀ : Matrix β' α ℝ}
    {c₀ : Matrix k α ℝ} {a : Matrix γ' β' ℝ} {b : Matrix γ' k ℝ} {c : Matrix k β' ℝ}
    {e : Matrix k k ℝ} {a₂ : Matrix δ γ' ℝ} {c₂ : Matrix δ k ℝ} (he : e.det ^ 2 = 1)
    (h₁ : fromBlocks a b c e * fromRows a₀ c₀ = 0)
    (h₂ : fromCols a₂ c₂ * fromBlocks a b c e = 0) :
    fourTermTorsion a₀ (a - b * e⁻¹ * c) a₂ =
      fourTermTorsion (fromRows a₀ c₀) (fromBlocks a b c e) (fromCols a₂ c₂) := by
  have hu : IsUnit e.det := by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    rw [h, zero_pow two_ne_zero] at he
    exact zero_ne_one he
  have h₁s := h₁
  have h₂s := h₂
  rw [fromBlocks_mul_fromRows, ← fromRows_zero, fromRows_ext_iff] at h₁
  rw [fromCols_mul_fromBlocks, ← fromCols_zero, fromCols_ext_iff] at h₂
  have hc₀ : c₀ = -(e⁻¹ * (c * a₀)) := by
    rw [eq_neg_of_add_eq_zero_left h₁.2, Matrix.mul_neg, neg_neg,
      nonsing_inv_mul_cancel_left e c₀ hu]
  have hc₂ : c₂ = -(a₂ * b * e⁻¹) := by
    rw [eq_neg_of_add_eq_zero_left h₂.2, Matrix.neg_mul, mul_nonsing_inv_cancel_right e c₂ hu,
      neg_neg]
  refine fourTermTorsion_eq_of_expansion (σ₁ := Empty) (σ₂ := k) (σ₃ := Empty)
    (Qα := 1) (Qβ := fromCols 1 0) (Qγ := fromCols 1 (-(b * e⁻¹))) (Qδ := 1) h₁s h₂s ?_ ?_ ?_ ?_ ?_
    0 (fromCols 0 1) 0 (Equiv.sumEmpty _ _)
    ((Equiv.refl β').sumCongr (Equiv.sumEmpty k Empty))
    ((Equiv.refl γ').sumCongr (Equiv.emptySum Empty k)) (Equiv.sumEmpty _ _) ?_ ?_ ?_ ?_
  · rw [Matrix.sub_mul, Matrix.mul_assoc (b * e⁻¹), sub_eq_zero]
    rw [eq_neg_iff_add_eq_zero.2 h₁.1, hc₀, Matrix.mul_neg, neg_neg]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sub_eq_zero]
    rw [eq_neg_iff_add_eq_zero.2 h₂.1, hc₂, Matrix.neg_mul, neg_neg]
  · rw [Matrix.mul_one, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  · rw [mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul,
      Matrix.one_mul, Matrix.neg_mul, Matrix.neg_mul, nonsing_inv_mul_cancel_right e b hu,
      add_neg_cancel, ← sub_eq_add_neg]
  · rw [mul_fromCols, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, hc₂, Matrix.mul_assoc]
  · refine (congrArg (fun X => det X ^ 2) ?_).trans (?_ : (1 : Matrix α α ℝ).det ^ 2 = 1)
    · ext i j; simp
    · simp
  · rw [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.zero_mul, zero_add, zero_add,
      Matrix.one_mul, Matrix.one_mul]
    refine (congrArg (fun X => det X ^ 2) ?_).trans (?_ : (fromBlocks 1 0 c e).det ^ 2 = 1)
    · ext (i | i) (j | j) <;> rfl
    · rw [det_fromBlocks_zero₁₂, det_one, one_mul, he]
  · refine (congrArg (fun X => det X ^ 2) ?_).trans
      (?_ : (fromBlocks 1 (-(b * e⁻¹)) 0 (1 : Matrix k k ℝ)).det ^ 2 = 1)
    · ext (i | i) (j | j) <;> rfl
    · rw [det_fromBlocks_zero₂₁, det_one, det_one, one_mul, one_pow]
  · refine (congrArg (fun X => det X ^ 2) ?_).trans (?_ : (1 : Matrix δ δ ℝ).det ^ 2 = 1)
    · ext i j; simp
    · simp

end Gauge.SplittingTorsion
