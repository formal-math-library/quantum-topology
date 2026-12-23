/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CompactThom.SumSymbol
import Canon.Lemmas.KTheory.CompactThom.SumSystem

/-!
# The comparison of the graph of a sum of symbols with the products of the graphs

A constant intertwiner between the ambient spaces of the product of the graphs of two symbols and
of the graph of their sum, whose compression to the images has no kernel at any pair of points.

## Main results

* `KTheory.CompactThom.compareMatrix`: the intertwiner.
* `KTheory.CompactThom.eq_zero_of_compare`: its compression has no kernel.
-/

open Filter Matrix Topology
open scoped OnePoint Kronecker

namespace KTheory.CompactThom

variable {G X Y ι κ ι' κ' : Type*}

/-- The columns of the comparison matrix. -/
abbrev Source (ι κ ι' κ' : Type*) : Type _ :=
  ((ι ⊕ κ) × (ι' ⊕ κ')) ⊕ ((κ × κ') ⊕ ((κ × ι') ⊕ (ι × κ')))

/-- The rows of the comparison matrix. -/
abbrev Target (ι κ ι' κ' : Type*) : Type _ :=
  (((ι × ι') ⊕ (κ × κ')) ⊕ ((κ × ι') ⊕ (ι × κ'))) ⊕ (((ι ⊕ κ) × κ') ⊕ (κ × (ι' ⊕ κ')))

/-- The comparison applied to a vector. -/
def compareVector (x : Source ι κ ι' κ' → ℂ) : Target ι κ ι' κ' → ℂ
  | .inl (.inl (.inl (i, i'))) => x (.inl (.inl i, .inl i'))
  | .inl (.inl (.inr p)) => x (.inr (.inl p))
  | .inl (.inr (.inl (k, i'))) => x (.inl (.inr k, .inl i')) + x (.inr (.inr (.inl (k, i'))))
  | .inl (.inr (.inr (i, k'))) => x (.inl (.inl i, .inr k')) + x (.inr (.inr (.inr (i, k'))))
  | .inr (.inl (.inl i, k')) => x (.inl (.inl i, .inr k')) - x (.inr (.inr (.inr (i, k'))))
  | .inr (.inl (.inr k, k')) => x (.inl (.inr k, .inr k')) + x (.inr (.inl (k, k')))
  | .inr (.inr (k, .inl i')) => x (.inl (.inr k, .inl i')) - x (.inr (.inr (.inl (k, i'))))
  | .inr (.inr (k, .inr k')) => x (.inl (.inr k, .inr k')) - x (.inr (.inl (k, k')))

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']

/-- The comparison matrix. -/
def compareMatrix : Matrix (Target ι κ ι' κ') (Source ι κ ι' κ') ℂ :=
  Matrix.of fun r l => compareVector (Pi.single l 1) r

variable [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

/-- The comparison matrix applied to a vector. -/
theorem compareMatrix_mulVec (x : Source ι κ ι' κ' → ℂ) :
    compareMatrix *ᵥ x = compareVector x := by
  funext r
  rcases r with ((⟨i, i'⟩ | ⟨k, k'⟩) | (⟨k, i'⟩ | ⟨i, k'⟩)) | (⟨i | k, k'⟩ | ⟨k, i' | k'⟩) <;>
    simp [compareMatrix, compareVector, mulVec, dotProduct, Pi.single_apply,
      Fintype.sum_sum_type, sub_eq_add_neg]

variable (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (A' : Matrix ι' ι' ℂ) (B' : Matrix κ' κ' ℂ)

/-- The matrix on the columns that four matrices give. -/
def sourceBlock : Matrix (Source ι κ ι' κ') (Source ι κ ι' κ') ℂ :=
  fromBlocks (fromBlocks A 0 0 B ⊗ₖ fromBlocks A' 0 0 B') 0 0
    (fromBlocks (B ⊗ₖ B') 0 0 (fromBlocks (B ⊗ₖ A') 0 0 (A ⊗ₖ B')))

/-- The matrix on the rows that four matrices give. -/
def targetBlock : Matrix (Target ι κ ι' κ') (Target ι κ ι' κ') ℂ :=
  fromBlocks (fromBlocks (fromBlocks (A ⊗ₖ A') 0 0 (B ⊗ₖ B')) 0 0
      (fromBlocks (B ⊗ₖ A') 0 0 (A ⊗ₖ B'))) 0 0
    (fromBlocks (fromBlocks A 0 0 B ⊗ₖ B') 0 0 (B ⊗ₖ fromBlocks A' 0 0 B'))

/-- The comparison is natural. -/
theorem targetBlock_mul_compareMatrix :
    targetBlock A B A' B' * compareMatrix = compareMatrix * sourceBlock A B A' B' := by
  refine Matrix.ext_of_mulVec_single fun l => ?_
  generalize (Pi.single l (1 : ℂ) : Source ι κ ι' κ' → ℂ) = x
  rw [← mulVec_mulVec, ← mulVec_mulVec, compareMatrix_mulVec, compareMatrix_mulVec]
  funext r
  rcases r with ((⟨i, i'⟩ | ⟨k, k'⟩) | (⟨k, i'⟩ | ⟨i, k'⟩)) | (⟨i | k, k'⟩ | ⟨k, i' | k'⟩) <;>
    simp [targetBlock, sourceBlock, compareVector, fromBlocks_mulVec_inl,
      fromBlocks_mulVec_inr, kronecker_mulVec_apply, ← Pi.add_def, ← Pi.sub_def, mulVec_add,
      mulVec_sub, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The adjoint of the comparison is natural. -/
theorem sourceBlock_mul_compareMatrix_conjTranspose :
    sourceBlock A B A' B' * compareMatrixᴴ = compareMatrixᴴ * targetBlock A B A' B' := by
  have h := congrArg conjTranspose (targetBlock_mul_compareMatrix Aᴴ Bᴴ A'ᴴ B'ᴴ)
  simpa only [conjTranspose_mul, targetBlock, sourceBlock, fromBlocks_conjTranspose,
    conjTranspose_kronecker, conjTranspose_zero, conjTranspose_conjTranspose] using h.symm

variable {A B A' B'} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TopologicalSpace Y]
  [T2Space Y] [LocallyCompactSpace Y] [Group G] [MulAction G X] [MulAction G Y]
  {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {c : X → Matrix κ ι ℂ} {q : X → ℝ}
  {ρ' : G →* Matrix ι' ι' ℂ} {π' : G →* Matrix κ' κ' ℂ} {d : Y → Matrix κ' ι' ℂ} {r : Y → ℝ}
  (hc : IsProperSymbol ρ π c q) (hd : IsProperSymbol ρ' π' d r)

/-- The matrix of the columns at a pair of points. -/
noncomputable def sourceValue (a : OnePoint X) (b : OnePoint Y) :
    Matrix (Source ι κ ι' κ') (Source ι κ ι' κ') ℂ :=
  fromBlocks ((hc.graphProjection.map (evalHom a)) ⊗ₖ (hd.graphProjection.map (evalHom b))) 0 0 1

/-- The matrix of the rows at a pair of points. -/
noncomputable def targetValue (a : OnePoint X) (b : OnePoint Y) :
    Matrix (Target ι κ ι' κ') (Target ι κ ι' κ') ℂ :=
  fromBlocks ((hc.sum hd).graphProjection.map (evalHom (onePointCollapse X Y (a, b)))) 0 0
    (fromBlocks ((hc.graphProjection.map (evalHom a)) ⊗ₖ (1 : Matrix κ' κ' ℂ)) 0 0
      ((1 : Matrix κ κ ℂ) ⊗ₖ (hd.graphProjection.map (evalHom b))))

/-- The compression of the comparison to the images has no kernel. -/
theorem eq_zero_of_compare (a : OnePoint X) (b : OnePoint Y) (x : Source ι κ ι' κ' → ℂ)
    (hx : sourceValue hc hd a b *ᵥ x = x)
    (hy : targetValue hc hd a b *ᵥ (compareMatrix *ᵥ x) = 0) : x = 0 := by
  rw [compareMatrix_mulVec] at hy
  set y := compareVector x with hydef
  set P := hc.graphProjection.map (evalHom a) with hP
  set Q := hd.graphProjection.map (evalHom b) with hQ
  have hPP : P * P = P := (hc.isIdempotentElem_graphProjection.map (evalHom a).mapMatrix).eq
  have hQQ : Q * Q = Q := (hd.isIdempotentElem_graphProjection.map (evalHom b).mapMatrix).eq
  -- the components of the vector
  let U : Matrix (ι ⊕ κ) (ι' ⊕ κ') ℂ := Matrix.of fun u v => x (.inl (u, v))
  let x₂ : Matrix κ κ' ℂ := Matrix.of fun k k' => x (.inr (.inl (k, k')))
  let f : Matrix κ ι' ℂ := Matrix.of fun k i' => x (.inr (.inr (.inl (k, i'))))
  let g : Matrix ι κ' ℂ := Matrix.of fun i k' => x (.inr (.inr (.inr (i, k'))))
  have hU : P * U * Qᵀ = U := by
    ext u v
    have h := congrFun hx (.inl (u, v))
    rw [sourceValue, fromBlocks_mulVec_inl] at h
    exact (kronecker_mulVec_uncurry P Q U (u, v)).symm.trans h
  have hPU : P * U = U := by
    conv_rhs => rw [← hU]
    conv_lhs => rw [← hU]
    rw [Matrix.mul_assoc P U, ← Matrix.mul_assoc P P, hPP]
  have hUQ : Q * Uᵀ = Uᵀ := by
    rw [← transpose_transpose (Q * Uᵀ), transpose_mul, transpose_transpose]
    conv_rhs => rw [← hU]
    conv_lhs => rw [← hU]
    rw [Matrix.mul_assoc _ Qᵀ, ← transpose_mul, hQQ]
  let V : Matrix (ι ⊕ κ) κ' ℂ := Matrix.of fun u k' => y (.inr (.inl (u, k')))
  let W : Matrix (ι' ⊕ κ') κ ℂ := Matrix.of fun v k => y (.inr (.inr (k, v)))
  have hPV : P * V = 0 := by
    ext u k'
    have h := congrFun hy (.inr (.inl (u, k')))
    rw [targetValue, fromBlocks_mulVec_inr, fromBlocks_mulVec_inl] at h
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (kronecker_mulVec_uncurry P 1 V (u, k')).symm
    rw [transpose_one, Matrix.mul_one]
  have hQW : Q * W = 0 := by
    ext v k
    have h := congrFun hy (.inr (.inr (k, v)))
    rw [targetValue, fromBlocks_mulVec_inr, fromBlocks_mulVec_inr] at h
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (kronecker_mulVec_uncurry 1 Q Wᵀ (k, v)).symm
    rw [Matrix.one_mul, ← transpose_mul, transpose_apply]
  have hS : (hc.sum hd).graphProjection.map (evalHom (onePointCollapse X Y (a, b))) *ᵥ
      (fun s => y (.inl s)) = 0 := funext fun s => by
    have h := congrFun hy (.inl s)
    rwa [targetValue, fromBlocks_mulVec_inl] at h
  suffices U = 0 ∧ x₂ = 0 ∧ f = 0 ∧ g = 0 by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := this
    funext l
    rcases l with ⟨u, v⟩ | (⟨k, k'⟩ | (⟨k, i'⟩ | ⟨i, k'⟩))
    · exact congrFun (congrFun h₁ u) v
    · exact congrFun (congrFun h₂ k) k'
    · exact congrFun (congrFun h₃ k) i'
    · exact congrFun (congrFun h₄ i) k'
  have hV₁ : V.submatrix Sum.inl id = U.submatrix Sum.inl Sum.inr - g := rfl
  have hV₂ : V.submatrix Sum.inr id = U.submatrix Sum.inr Sum.inr + x₂ := rfl
  have hW₁ : W.submatrix Sum.inl id = (U.submatrix Sum.inr Sum.inl - f)ᵀ := rfl
  have hW₂ : W.submatrix Sum.inr id = (U.submatrix Sum.inr Sum.inr - x₂)ᵀ := rfl
  have hU₀ : U.submatrix Sum.inl Sum.inl = 0 → U.submatrix Sum.inl Sum.inr = 0 →
      U.submatrix Sum.inr Sum.inl = 0 → U.submatrix Sum.inr Sum.inr = 0 → U = 0 :=
    fun h₁ h₂ h₃ h₄ => by
      ext (i | k) (i' | k')
      exacts [congrFun (congrFun h₁ i) i', congrFun (congrFun h₂ i) k',
        congrFun (congrFun h₃ k) i', congrFun (congrFun h₄ k) k']
  induction a using OnePoint.rec with
  | infty =>
    rw [onePointCollapse_infty_left, IsProperSymbol.map_evalHom_infty] at hS
    rw [IsProperSymbol.map_evalHom_infty] at hP
    rw [hP] at hPU hPV
    have h₁ := rows_eq_zero_of_fromBlocks_mul hPU
    have h₁₁ : U.submatrix Sum.inl Sum.inl = 0 := Matrix.ext fun i i' =>
      congrFun (congrFun h₁ i) (Sum.inl i')
    have h₁₂ : U.submatrix Sum.inl Sum.inr = 0 := Matrix.ext fun i k' =>
      congrFun (congrFun h₁ i) (Sum.inr k')
    have hx₂ : x₂ = -U.submatrix Sum.inr Sum.inr :=
      eq_neg_of_add_eq_zero_right (hV₂.symm.trans (rows_eq_zero_of_fromBlocks_mul' hPV))
    have hfg : ∀ t, y (.inl (.inr t)) = 0 := fun t => by
      have h := congrFun hS (.inr t)
      rwa [fromBlocks_mulVec_inr, one_mulVec] at h
    have hf : f = -U.submatrix Sum.inr Sum.inl := eq_neg_of_add_eq_zero_right <|
      Matrix.ext fun k i' => hfg (.inl (k, i'))
    have hg : g = 0 := by
      have h : U.submatrix Sum.inl Sum.inr + g = 0 := Matrix.ext fun i k' => hfg (.inr (i, k'))
      rwa [h₁₂, zero_add] at h
    suffices U.submatrix Sum.inr Sum.inl = 0 ∧ U.submatrix Sum.inr Sum.inr = 0 by
      rw [hx₂, hf, hg, this.1, this.2, neg_zero, neg_zero]
      exact ⟨hU₀ h₁₁ h₁₂ this.1 this.2, rfl, rfl, rfl⟩
    induction b using OnePoint.rec with
    | infty =>
      rw [IsProperSymbol.map_evalHom_infty] at hQ
      rw [hQ] at hUQ hQW
      have h₂ := rows_eq_zero_of_fromBlocks_mul hUQ
      have h₃ := hW₂.symm.trans (rows_eq_zero_of_fromBlocks_mul' hQW)
      rw [hx₂, transpose_eq_zero, sub_neg_eq_add, ← two_smul ℂ, smul_eq_zero] at h₃
      exact ⟨Matrix.ext fun k i' => congrFun (congrFun h₂ i') (Sum.inr k),
        h₃.resolve_left two_ne_zero⟩
    | coe y₀ =>
      rw [IsProperSymbol.map_evalHom_coe] at hQ
      rw [hQ] at hUQ hQW
      have h₂ : (U.submatrix Sum.inr Sum.inr)ᵀ = d y₀ * (U.submatrix Sum.inr Sum.inl)ᵀ :=
        congrArg (fun M => M.submatrix id Sum.inr) (rows_eq_of_graphValue_mul hd hUQ)
      have h₃ := rows_add_eq_zero_of_graphValue_mul hd hQW
      rw [hW₁, hW₂, hf, hx₂, sub_neg_eq_add, sub_neg_eq_add, transpose_add, transpose_add, h₂,
        Matrix.mul_add, mul_mul_of_mul_eq_smul (hd.conjTranspose_mul y₀)] at h₃
      have h₄ : (U.submatrix Sum.inr Sum.inl)ᵀ = 0 := by
        refine (smul_eq_zero.1 (show (2 + 2 * (r y₀ : ℂ)) • (U.submatrix Sum.inr Sum.inl)ᵀ = 0 by
          linear_combination (norm := module) h₃)).resolve_left ?_
        exact_mod_cast (show (0 : ℝ) < 2 + 2 * r y₀ by linarith [hd.nonneg y₀]).ne'
      rw [h₄, Matrix.mul_zero] at h₂
      exact ⟨transpose_eq_zero.1 h₄, transpose_eq_zero.1 h₂⟩
  | coe x₀ =>
    rw [IsProperSymbol.map_evalHom_coe] at hP
    rw [hP] at hPU hPV
    have h₁ := rows_eq_of_graphValue_mul hc hPU
    have h₂₁ : U.submatrix Sum.inr Sum.inl = c x₀ * U.submatrix Sum.inl Sum.inl :=
      congrArg (fun M => M.submatrix id Sum.inl) h₁
    have h₂₂ : U.submatrix Sum.inr Sum.inr = c x₀ * U.submatrix Sum.inl Sum.inr :=
      congrArg (fun M => M.submatrix id Sum.inr) h₁
    have hV := rows_add_eq_zero_of_graphValue_mul hc hPV
    rw [hV₁, hV₂] at hV
    induction b using OnePoint.rec with
    | infty =>
      rw [onePointCollapse_infty_right, IsProperSymbol.map_evalHom_infty] at hS
      rw [IsProperSymbol.map_evalHom_infty] at hQ
      rw [hQ] at hUQ hQW
      have h₂ := rows_eq_zero_of_fromBlocks_mul hUQ
      have h₁₁ : U.submatrix Sum.inl Sum.inl = 0 := Matrix.ext fun i i' =>
        congrFun (congrFun h₂ i') (Sum.inl i)
      have h₃ := hW₂.symm.trans (rows_eq_zero_of_fromBlocks_mul' hQW)
      rw [transpose_eq_zero, sub_eq_zero] at h₃
      have hfg : ∀ t, y (.inl (.inr t)) = 0 := fun t => by
        have h := congrFun hS (.inr t)
        rwa [fromBlocks_mulVec_inr, one_mulVec] at h
      have hf : U.submatrix Sum.inr Sum.inl + f = 0 := Matrix.ext fun k i' => hfg (.inl (k, i'))
      have hg : U.submatrix Sum.inl Sum.inr + g = 0 := Matrix.ext fun i k' => hfg (.inr (i, k'))
      rw [h₁₁, Matrix.mul_zero] at h₂₁
      rw [h₂₁, zero_add] at hf
      rw [← h₃, eq_neg_of_add_eq_zero_right hg, h₂₂, Matrix.mul_add,
        mul_mul_of_mul_eq_smul (hc.conjTranspose_mul x₀)] at hV
      have h₄ : U.submatrix Sum.inl Sum.inr = 0 := by
        refine (smul_eq_zero.1 (show (2 + 2 * (q x₀ : ℂ)) • U.submatrix Sum.inl Sum.inr = 0 by
          linear_combination (norm := module) hV)).resolve_left ?_
        exact_mod_cast (show (0 : ℝ) < 2 + 2 * q x₀ by linarith [hc.nonneg x₀]).ne'
      rw [h₄, Matrix.mul_zero] at h₂₂
      rw [h₄, zero_add] at hg
      exact ⟨hU₀ h₁₁ h₄ h₂₁ h₂₂, h₃.symm.trans h₂₂, hf, hg⟩
    | coe y₀ =>
      rw [onePointCollapse_coe, IsProperSymbol.map_evalHom_coe] at hS
      rw [IsProperSymbol.map_evalHom_coe] at hQ
      rw [hQ] at hUQ hQW
      have h₂ := rows_eq_of_graphValue_mul hd hUQ
      have h₁₂ : U.submatrix Sum.inl Sum.inr = U.submatrix Sum.inl Sum.inl * (d y₀)ᵀ :=
        transpose_injective ((congrArg (fun M => M.submatrix id Sum.inl) h₂).trans
          (by rw [transpose_mul, transpose_transpose]; rfl))
      have h₃ := congrArg transpose (rows_add_eq_zero_of_graphValue_mul hd hQW)
      rw [hW₁, hW₂, transpose_add, transpose_mul, transpose_transpose, transpose_transpose,
        transpose_zero] at h₃
      have eC := (hc.sum hd).add_eq_zero_of_graphValue hS
      simp only [sumSymbol, fromBlocks_conjTranspose, conjTranspose_kronecker, conjTranspose_neg,
        conjTranspose_one, conjTranspose_conjTranspose, fromBlocks_mulVec] at eC
      have e₁ : U.submatrix Sum.inl Sum.inl + (c x₀)ᴴ * (U.submatrix Sum.inr Sum.inl + f) +
          (U.submatrix Sum.inl Sum.inr + g) * (d y₀)ᴴᵀ = 0 := by
        ext i i'
        have h := congrFun eC (.inl (i, i'))
        have k₁ := kronecker_mulVec_uncurry (c x₀)ᴴ 1 (U.submatrix Sum.inr Sum.inl + f) (i, i')
        have k₂ := kronecker_mulVec_uncurry 1 (d y₀)ᴴ (U.submatrix Sum.inl Sum.inr + g) (i, i')
        rw [transpose_one, Matrix.mul_one] at k₁
        rw [Matrix.one_mul] at k₂
        rw [Matrix.add_apply, Matrix.add_apply, ← k₁, ← k₂, add_assoc]
        exact h
      have e₂ : x₂ - (U.submatrix Sum.inr Sum.inl + f) * (d y₀)ᵀ +
          c x₀ * (U.submatrix Sum.inl Sum.inr + g) = 0 := by
        ext k k'
        have h := congrFun eC (.inr (k, k'))
        have k₁ := kronecker_mulVec_uncurry 1 (d y₀) (U.submatrix Sum.inr Sum.inl + f) (k, k')
        have k₂ := kronecker_mulVec_uncurry (c x₀) 1 (U.submatrix Sum.inl Sum.inr + g) (k, k')
        rw [Matrix.one_mul] at k₁
        rw [transpose_one, Matrix.mul_one] at k₂
        rw [Matrix.add_apply, Matrix.sub_apply, ← k₁, ← k₂, sub_eq_add_neg, add_assoc]
        rw [neg_mulVec] at h
        exact h
      rw [h₁₂, h₂₁] at e₁ e₂
      rw [h₂₂, h₁₂, ← Matrix.mul_assoc] at hV h₃
      rw [h₂₁] at h₃
      obtain ⟨ha, hb, hf, hg⟩ := eq_zero_of_sum_system (hc.nonneg x₀) (hd.nonneg y₀)
        (hc.conjTranspose_mul x₀) (hc.mul_conjTranspose x₀)
        (by rw [← transpose_mul, hd.conjTranspose_mul, transpose_smul, transpose_one])
        (by rw [← transpose_mul, hd.mul_conjTranspose, transpose_smul, transpose_one]) e₁ e₂ hV h₃
      rw [ha, Matrix.mul_zero] at h₂₁
      rw [ha, Matrix.zero_mul] at h₁₂
      rw [h₁₂, Matrix.mul_zero] at h₂₂
      exact ⟨hU₀ ha h₁₂ h₂₁ h₂₂, hb, hf, hg⟩

end KTheory.CompactThom
