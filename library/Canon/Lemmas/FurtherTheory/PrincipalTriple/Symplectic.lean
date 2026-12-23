/-
A triple of the compact symplectic group with trivial commutant that is not principal.
-/
import Canon.Lemmas.FurtherTheory.PrincipalTriple.Spin
import Canon.Lemmas.Gauge.SerreTypeC

/-!
# A triple of `Sp(3)` with trivial commutant

The sum of the irreducible representations of `su(2)` of dimensions two and four is symplectic.  Its
triple in the Lie algebra of `Sp(3)` has no commutant, but the centraliser of `t₁ + i t₂` has
dimension at least four, whereas the rank of `Sp(3)` is three.

## Main results

* `FurtherTheory.PrincipalTriple.twoFourTriple`: the triple.
* `FurtherTheory.PrincipalTriple.eq_zero_of_commute_twoFourTriple`: only zero commutes with it.
* `FurtherTheory.PrincipalTriple.not_isPrincipalTriple_twoFourTriple`: it is not principal.
-/

open Module Matrix Gauge
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.PrincipalTriple

/-! ### The symplectic Lie algebra -/

section Symplectic

variable {H e x X : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ}

/-- The centraliser of a matrix in the complexified Lie algebra of `Sp(3)`. -/
theorem mem_complexCentralizer_compactSymplectic_iff :
    X ∈ complexCentralizer compactSymplecticThree x ↔
      J (Fin 3) ℂ * Xᵀ * J (Fin 3) ℂ = X ∧ x * X = X * x := by
  rw [← mem_span_lieAlgebra_compactSymplectic_iff, ← sub_eq_zero (a := x * X)]
  rfl

/-- The lower diagonal block of a matrix in the symplectic Lie algebra. -/
theorem symplectic_apply (h : J (Fin 3) ℂ * Xᵀ * J (Fin 3) ℂ = X) (i j : Fin 3) :
    X (Sum.inr i) (Sum.inr j) = -X (Sum.inl j) (Sum.inl i) := by
  conv_lhs => rw [← h]
  rw [← fromBlocks_toBlocks Xᵀ, J, fromBlocks_multiply, fromBlocks_multiply]
  simp [toBlocks₁₁]

/-- The diagonal matrices in the symplectic Lie algebra. -/
theorem symplectic_diagonal (a : Fin 3 → ℂ) :
    J (Fin 3) ℂ * (diagonal (Sum.elim a (-a)))ᵀ * J (Fin 3) ℂ = diagonal (Sum.elim a (-a)) := by
  have h : diagonal (-a) = -diagonal a := (diagonal_neg a).symm
  rw [← fromBlocks_diagonal, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, h]
  simp

/-- The triple of a raising matrix in the symplectic Lie algebra lies in the Lie algebra of
`Sp(3)`. -/
theorem ofRaise_mem_compactSymplectic (hH : Hᴴ = H) (hHJ : J (Fin 3) ℂ * Hᵀ * J (Fin 3) ℂ = H)
    (heJ : J (Fin 3) ℂ * eᵀ * J (Fin 3) ℂ = e) (a : Fin 3) :
    ofRaise H e a ∈ lieAlgebra compactSymplecticThree := by
  have hJH : (J (Fin 3) ℂ)ᴴ = -J (Fin 3) ℂ := by
    simp [J, fromBlocks_conjTranspose, fromBlocks_neg]
  have heJ' : J (Fin 3) ℂ * eᴴᵀ * J (Fin 3) ℂ = eᴴ := by
    have h := congrArg conjTranspose heJ
    rw [conjTranspose_mul, conjTranspose_mul, hJH, ← mul_assoc, neg_mul, mul_neg, neg_mul,
      neg_neg] at h
    exact h
  refine (mem_lieAlgebra_compactSymplectic_iff _).2 ⟨?_, ?_⟩
  · fin_cases a
    · simp only [ofRaise, Matrix.cons_val, Fin.zero_eta, conjTranspose_smul, conjTranspose_sub,
        conjTranspose_conjTranspose, Complex.star_def, map_div₀, map_one, Complex.conj_ofNat]
      module
    · simp only [ofRaise, Matrix.cons_val, Fin.mk_one, conjTranspose_smul, conjTranspose_add,
        conjTranspose_conjTranspose, Complex.star_def, map_div₀, map_neg, Complex.conj_I,
        Complex.conj_ofNat]
      module
    · simp [ofRaise, hH]
  · fin_cases a
    · simp [ofRaise, mul_sub, sub_mul, heJ, heJ']
    · simp [ofRaise, mul_add, add_mul, heJ, heJ']
    · simp [ofRaise, hHJ]

/-- Some centraliser in the complexified Lie algebra of `Sp(3)` has dimension at most three. -/
theorem exists_finrank_compactSymplectic_le :
    ∃ x ∈ Submodule.span ℂ (lieAlgebra compactSymplecticThree),
      finrank ℂ (complexCentralizer compactSymplecticThree x) ≤ 3 := by
  let d : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim ![1, 2, 3] (-![1, 2, 3])
  have hd : Function.Injective d := by
    rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;> simp [d] at h ⊢ <;> norm_num at h
  refine ⟨diagonal d, (mem_span_lieAlgebra_compactSymplectic_iff _).2 (symplectic_diagonal _), ?_⟩
  let φ : complexCentralizer compactSymplecticThree (diagonal d) →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun X i => (X : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (Sum.inl i) (Sum.inl i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun ⟨X, hX⟩ h0 => by
    obtain ⟨hJ, hc⟩ := mem_complexCentralizer_compactSymplectic_iff.1 hX
    have h : ∀ i, X (Sum.inl i) (Sum.inl i) = 0 := fun i => congrFun h0 i
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rcases eq_or_ne i j with rfl | hij
    · rcases i with i | i
      · exact h i
      · exact (symplectic_apply hJ i i).trans (neg_eq_zero.2 (h i))
    · have h1 := congrFun (congrFun hc i) j
      rw [diagonal_mul, mul_diagonal, mul_comm] at h1
      by_contra h0
      exact hij (hd (mul_left_cancel₀ h0 h1))
  simpa using LinearMap.finrank_le_finrank_of_injective hφ

end Symplectic

/-! ### The triple -/

/-- The weights of the sum of the irreducible representations of dimensions two and four. -/
def twoFourWeight : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  diagonal (Sum.elim ![1 / 2, 3 / 2, 1 / 2] (-![1 / 2, 3 / 2, 1 / 2]))

/-- The raising matrix of the sum of the irreducible representations of dimensions two and four. -/
def twoFourRaise : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  fromBlocks !![0, 0, 0; 0, 0, (√3 : ℂ); 0, 0, 0] !![1, 0, 0; 0, 0, 0; 0, 0, 2] 0
    !![0, 0, 0; 0, 0, 0; 0, -(√3 : ℂ), 0]

/-- The sum of the irreducible representations of dimensions two and four. -/
def twoFourTriple : Fin 3 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  ofRaise twoFourWeight twoFourRaise

theorem conjTranspose_twoFourWeight : twoFourWeightᴴ = twoFourWeight := by
  rw [twoFourWeight, diagonal_conjTranspose]
  congr 1
  ext (i | i) <;> fin_cases i <;> simp

theorem conjTranspose_twoFourRaise : twoFourRaiseᴴ =
    fromBlocks !![0, 0, 0; 0, 0, 0; 0, (√3 : ℂ), 0] 0 !![1, 0, 0; 0, 0, 0; 0, 0, 2]
      !![0, 0, 0; 0, 0, -(√3 : ℂ); 0, 0, 0] := by
  rw [twoFourRaise, fromBlocks_conjTranspose, conjTranspose_zero]
  congr 1 <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem twoFourWeight_commutator :
    twoFourWeight * twoFourRaise - twoFourRaise * twoFourWeight = twoFourRaise := by
  rw [sub_eq_iff_eq_add, twoFourWeight, twoFourRaise, ← fromBlocks_diagonal, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_add]
  congr 1 <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMul_diagonal] <;> ring

theorem twoFourRaise_commutator :
    twoFourRaise * twoFourRaiseᴴ - twoFourRaiseᴴ * twoFourRaise = (2 : ℂ) • twoFourWeight := by
  have h3 : (√3 : ℂ) * √3 = 3 := by norm_cast; simp
  rw [sub_eq_iff_eq_add, conjTranspose_twoFourRaise, twoFourWeight, twoFourRaise,
    ← fromBlocks_diagonal, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul,
    fromBlocks_add]
  congr 1 <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h3] <;> norm_num

theorem symplectic_twoFourRaise :
    J (Fin 3) ℂ * twoFourRaiseᵀ * J (Fin 3) ℂ = twoFourRaise := by
  rw [twoFourRaise, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  congr 1 <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The triple lies in the Lie algebra of `Sp(3)`. -/
theorem twoFourTriple_mem (a : Fin 3) : twoFourTriple a ∈ lieAlgebra compactSymplecticThree :=
  ofRaise_mem_compactSymplectic conjTranspose_twoFourWeight (symplectic_diagonal _)
    symplectic_twoFourRaise a

/-- The triple has the relations of `su(2)`. -/
theorem twoFourTriple_relations :
    twoFourTriple 0 * twoFourTriple 1 - twoFourTriple 1 * twoFourTriple 0 = twoFourTriple 2 ∧
      twoFourTriple 1 * twoFourTriple 2 - twoFourTriple 2 * twoFourTriple 1 = twoFourTriple 0 ∧
      twoFourTriple 2 * twoFourTriple 0 - twoFourTriple 0 * twoFourTriple 2 = twoFourTriple 1 :=
  ofRaise_relations conjTranspose_twoFourWeight twoFourWeight_commutator twoFourRaise_commutator

/-- **Trivial commutant.**  Only zero commutes with the triple in the Lie algebra of `Sp(3)`. -/
theorem eq_zero_of_commute_twoFourTriple {X : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ}
    (hX : X ∈ lieAlgebra compactSymplecticThree)
    (hc : ∀ a, twoFourTriple a * X = X * twoFourTriple a) : X = 0 := by
  have hS := symplectic_apply ((mem_lieAlgebra_compactSymplectic_iff X).1 hX).2
  have he : twoFourRaise * X = X * twoFourRaise := by
    have h : twoFourTriple 0 + Complex.I • twoFourTriple 1 = twoFourRaise := ofRaise_add
    rw [← h, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hc, hc]
  have hH : twoFourWeight * X = X * twoFourWeight := by
    have h : twoFourWeight = Complex.I • twoFourTriple 2 := by
      simp [twoFourTriple, ofRaise, smul_smul]
    rw [h, smul_mul_assoc, mul_smul_comm, hc]
  -- the entries between different weights vanish
  have h0 : ∀ i j, Sum.elim ![1 / 2, 3 / 2, 1 / 2] (-![1 / 2, 3 / 2, 1 / 2]) i ≠
      (Sum.elim ![1 / 2, 3 / 2, 1 / 2] (-![1 / 2, 3 / 2, 1 / 2]) j : ℂ) → X i j = 0 := by
    intro i j hij
    have h := congrFun (congrFun hH i) j
    rw [twoFourWeight, diagonal_mul, mul_diagonal, mul_comm] at h
    by_contra h0
    exact hij (mul_left_cancel₀ h0 h)
  have h3 : (√3 : ℂ) ≠ 0 := by simp
  have h1 := fun i j => congrFun (congrFun he i) j
  have h20 := h1 (Sum.inl 1) (Sum.inl 0)
  have h22 := h1 (Sum.inl 2) (Sum.inr 2)
  have h11 := h1 (Sum.inl 1) (Sum.inl 2)
  have h00 := h1 (Sum.inl 0) (Sum.inr 0)
  have h02 := h1 (Sum.inl 0) (Sum.inr 2)
  simp [twoFourRaise, mul_apply, Fin.sum_univ_three] at h20 h22 h11 h00 h02
  rw [hS] at h22 h00 h02
  have e22 : X (Sum.inl 2) (Sum.inl 2) = 0 := by linear_combination -h22 / 4
  have e00 : X (Sum.inl 0) (Sum.inl 0) = 0 := by linear_combination -h00 / 2
  have e02 : X (Sum.inl 0) (Sum.inl 2) = 0 := by linear_combination -h02 / 2 - h20 / 2
  have e11 : X (Sum.inl 1) (Sum.inl 1) = 0 := by
    rw [e22, mul_zero] at h11
    exact (mul_eq_zero.1 h11.symm).resolve_right h3
  have hP : ∀ i j, X (Sum.inl i) (Sum.inl j) = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | assumption | exact h0 _ _ (by norm_num)
  ext (i | i) (j | j)
  · exact hP i j
  · exact h0 _ _ (by fin_cases i <;> fin_cases j <;> norm_num)
  · exact h0 _ _ (by fin_cases i <;> fin_cases j <;> norm_num)
  · rw [hS, hP, neg_zero, Matrix.zero_apply]

/-- The centraliser of `t₁ + i t₂` has dimension at least four. -/
theorem four_le_finrank_twoFourRaise :
    4 ≤ finrank ℂ (complexCentralizer compactSymplecticThree twoFourRaise) := by
  let v : Fin 4 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
    ![twoFourRaise, fromBlocks 0 !![1, 0, 0; 0, 0, 0; 0, 0, 0] 0 0,
      fromBlocks 0 !![0, 0, 0; 0, 1, 0; 0, 0, 0] 0 0,
      fromBlocks 0 !![0, 1, 0; 1, 0, 0; 0, 0, 0] 0 0]
  have hv : ∀ a, v a ∈ complexCentralizer compactSymplecticThree twoFourRaise := by
    have h : ∀ S : Matrix (Fin 3) (Fin 3) ℂ, Sᵀ = S →
        !![0, 0, 0; 0, 0, (√3 : ℂ); 0, 0, 0] * S = S * !![0, 0, 0; 0, 0, 0; 0, -(√3 : ℂ), 0] →
        fromBlocks 0 S 0 0 ∈ complexCentralizer compactSymplecticThree twoFourRaise := by
      intro S hS hc
      refine mem_complexCentralizer_compactSymplectic_iff.2 ⟨?_, ?_⟩
      · rw [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
        simp [hS]
      · rw [twoFourRaise, fromBlocks_multiply, fromBlocks_multiply]
        simp [hc]
    intro a
    fin_cases a
    · exact mem_complexCentralizer_compactSymplectic_iff.2 ⟨symplectic_twoFourRaise, rfl⟩
    all_goals
      refine h _ ?_ ?_ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> simp
  have hind : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun (congrFun hc (Sum.inl 1)) (Sum.inl 2)
    have h1 := congrFun (congrFun hc (Sum.inl 0)) (Sum.inr 0)
    have h2 := congrFun (congrFun hc (Sum.inl 1)) (Sum.inr 1)
    have h3 := congrFun (congrFun hc (Sum.inl 0)) (Sum.inr 1)
    simp [v, Fin.sum_univ_four, twoFourRaise] at h0 h1 h2 h3
    rw [h0, zero_add] at h1
    intro a
    fin_cases a <;> assumption
  have := finrank_span_eq_card hind
  rw [Fintype.card_fin] at this
  exact this.ge.trans (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hv)))

/-- The triple is not principal. -/
theorem not_isPrincipalTriple_twoFourTriple :
    ¬ IsPrincipalTriple compactSymplecticThree twoFourTriple := fun h => by
  obtain ⟨x, hx, hle⟩ := exists_finrank_compactSymplectic_le
  have h1 := (h.2.2 x hx).trans hle
  rw [twoFourTriple, ofRaise_add] at h1
  exact absurd (four_le_finrank_twoFourRaise.trans h1) (by norm_num)

end FurtherTheory.PrincipalTriple

end
