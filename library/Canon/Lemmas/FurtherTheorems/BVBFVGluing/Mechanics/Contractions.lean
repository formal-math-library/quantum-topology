/-
Contractions of the fields of quantum mechanics.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.Mechanics.PositionWeights

/-!
# Contractions of the fields

## Main definitions

* `FurtherTheorems.BVBFVGluing.contracted`: the exponential of the contraction.

## Main results

* `FurtherTheorems.BVBFVGluing.pderiv_inl_contracted`: its derivative by the value `∫ v` at a time.
-/

open MvPolynomial

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV

variable {κ : Type} [Fintype κ] {k : ℕ}
  (f g : MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ))

/-- The contraction as a linear map. -/
def contractionMap : MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ)
    →ₗ[LaurentPolynomial ℂ] MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ) where
  toFun := fieldContraction
  map_add' f g := by
    simp only [fieldContraction, map_add, smul_add, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [fieldContraction, Derivation.map_smul, RingHom.id_apply, Finset.smul_sum,
      mul_smul_comm, smul_comm c]

/-- The contractions that start at one time, without the propagator. -/
def vertexContraction (l : Fin k) : MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ)
    →ₗ[LaurentPolynomial ℂ] MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ) where
  toFun f := ∑ m, ∑ i, hbarMonomial Complex.I 1 •
    pderiv (Sum.inr (l, Sum.inl i)) (pderiv (Sum.inr (m, Sum.inr i)) f)
  map_add' f g := by simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Derivation.map_smul, RingHom.id_apply, Finset.smul_sum, smul_comm c]

/-- The derivative by a field commutes with the contraction. -/
theorem pderiv_inr_contractionMap (x : Fin k × (κ ⊕ κ)) :
    pderiv (Sum.inr x) (contractionMap f) = contractionMap (pderiv (Sum.inr x) f) := by
  show pderiv _ (fieldContraction f) = fieldContraction _
  simp only [fieldContraction, map_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun i _ => ?_
  have h0 : pderiv (Sum.inr x : Fin k ⊕ Fin k × (κ ⊕ κ))
      ((if m < l then 1 else 0) - X (Sum.inl l) :
        MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ)) = 0 := by
    rw [map_sub, pderiv_X_of_ne (by simp), sub_zero]
    split <;> simp
  rw [pderiv_mul, h0, zero_mul, zero_add, Derivation.map_smul, pderiv_comm (Sum.inr x),
    pderiv_comm (Sum.inr x)]

theorem vertexContraction_contractionMap (l : Fin k) :
    vertexContraction l (contractionMap f) = contractionMap (vertexContraction l f) := by
  simp only [vertexContraction, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    pderiv_inr_contractionMap]

/-- The derivative by the variable of a time. -/
theorem pderiv_inl_contractionMap (l : Fin k) : pderiv (Sum.inl l) (contractionMap f) =
    contractionMap (pderiv (Sum.inl l) f) - vertexContraction l f := by
  classical
  show pderiv _ (fieldContraction f) = fieldContraction _ - ∑ m, ∑ i, _
  simp only [fieldContraction, map_sum]
  have h0 : ∀ l' m : Fin k, pderiv (Sum.inl l : Fin k ⊕ Fin k × (κ ⊕ κ))
      ((if m < l' then 1 else 0) - X (Sum.inl l') :
        MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ)) =
      if l' = l then -1 else 0 := fun l' m => by
    rw [map_sub, pderiv_X, Pi.single_apply]
    have : pderiv (Sum.inl l : Fin k ⊕ Fin k × (κ ⊕ κ)) (if m < l' then 1 else 0 :
        MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ)) = 0 := by split <;> simp
    rw [this]
    by_cases h : l' = l
    · simp [h]
    · simp [h]
  have h1 : ∀ l' m i, pderiv (Sum.inl l : Fin k ⊕ Fin k × (κ ⊕ κ))
      (((if m < l' then 1 else 0) - X (Sum.inl l')) * (hbarMonomial Complex.I 1 •
        pderiv (Sum.inr (l', Sum.inl i)) (pderiv (Sum.inr (m, Sum.inr i)) f))) =
      ((if m < l' then 1 else 0) - X (Sum.inl l')) * (hbarMonomial Complex.I 1 •
        pderiv (Sum.inr (l', Sum.inl i)) (pderiv (Sum.inr (m, Sum.inr i)) (pderiv (Sum.inl l) f))) -
      if l' = l then hbarMonomial Complex.I 1 •
        pderiv (Sum.inr (l', Sum.inl i)) (pderiv (Sum.inr (m, Sum.inr i)) f) else 0 :=
    fun l' m i => by
      rw [pderiv_mul, h0, Derivation.map_smul, pderiv_comm (Sum.inl l), pderiv_comm (Sum.inl l)]
      split <;> ring
  simp only [h1, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single l (fun l' _ h => by simp [h]) (by simp)]
  simp

/-- The derivative of an iterated contraction. -/
theorem pderiv_inl_iterate (l : Fin k) (hf : pderiv (Sum.inl l) f = 0) (j : ℕ) :
    pderiv (Sum.inl l) ((contractionMap ^ (j + 1)) f) =
      -((j + 1 : ℕ) • vertexContraction l ((contractionMap ^ j) f)) := by
  induction j with
  | zero => simp [pderiv_inl_contractionMap, hf]
  | succ j ih =>
    have hs : contractionMap ((contractionMap ^ j) f) = (contractionMap ^ (j + 1)) f := by
      rw [pow_succ', Module.End.mul_apply]
    rw [pow_succ' contractionMap (j + 1), Module.End.mul_apply, pderiv_inl_contractionMap, ih,
      map_neg, map_nsmul, ← vertexContraction_contractionMap, hs, succ_nsmul _ (j + 1), neg_add,
      sub_eq_add_neg]

/-- Two derivatives lower the degree by two. -/
theorem pderiv_pderiv_eq_zero_or (x y : Fin k ⊕ Fin k × (κ ⊕ κ)) :
    pderiv x (pderiv y f) = 0 ∨ (pderiv x (pderiv y f)).totalDegree + 2 ≤ f.totalDegree := by
  by_cases h : pderiv x (pderiv y f) = 0
  · exact Or.inl h
  · have h1 : pderiv y f ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    have h2 := totalDegree_pderiv_lt h
    have h3 := totalDegree_pderiv_lt h1
    exact Or.inr (by omega)

/-- The contraction lowers the degree. -/
theorem totalDegree_contractionMap_le :
    (contractionMap f).totalDegree ≤ f.totalDegree - 1 := by
  show (fieldContraction f).totalDegree ≤ _
  refine totalDegree_finsetSum_le fun l _ => totalDegree_finsetSum_le fun m _ =>
    totalDegree_finsetSum_le fun i _ => ?_
  rcases pderiv_pderiv_eq_zero_or f (Sum.inr (l, Sum.inl i)) (Sum.inr (m, Sum.inr i)) with h | h
  · rw [h, smul_zero, mul_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_mul _ _).trans ?_
    have h1 : ((if m < l then 1 else 0) - X (Sum.inl l) :
        MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ)).totalDegree ≤ 1 := by
      refine (totalDegree_sub _ _).trans (max_le ?_ (totalDegree_X _).le)
      split <;> simp
    have h2 := totalDegree_smul_le (hbarMonomial Complex.I 1)
      (pderiv (Sum.inr (l, Sum.inl i)) (pderiv (Sum.inr (m, Sum.inr i)) f))
    omega

theorem totalDegree_iterate_le (j : ℕ) :
    ((contractionMap ^ j) f).totalDegree ≤ f.totalDegree - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := totalDegree_contractionMap_le ((contractionMap ^ j) f)
    omega

theorem vertexContraction_eq_zero (l : Fin k) (h : f.totalDegree = 0) :
    vertexContraction l f = 0 := by
  change ∑ m : Fin k, ∑ i : κ, hbarMonomial Complex.I 1 •
    pderiv (Sum.inr (l, Sum.inl i)) (pderiv (Sum.inr (m, Sum.inr i)) f) = 0
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun i _ => ?_
  rcases pderiv_pderiv_eq_zero_or f (Sum.inr (l, Sum.inl i)) (Sum.inr (m, Sum.inr i)) with h' | h'
  · rw [h', smul_zero]
  · omega

/-- The exponential of the contraction. -/
def contracted : MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ) :=
  ∑ j ∈ Finset.range (f.totalDegree + 1),
    hbarMonomial ((j.factorial : ℂ)⁻¹) 0 • fieldContraction^[j] f

/-- One term of the exponential. -/
def contractedTerm (j : ℕ) : MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ) :=
  hbarMonomial ((j.factorial : ℂ)⁻¹) 0 • (contractionMap ^ j) f

theorem contracted_eq : contracted f = ∑ j ∈ Finset.range (f.totalDegree + 1), contractedTerm f j :=
  Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (Module.End.pow_apply contractionMap j f).symm

theorem hbarMonomial_inv_factorial_mul (j : ℕ) : hbarMonomial (((j + 1).factorial : ℂ)⁻¹) 0 *
    ((j + 1 : ℕ) : LaurentPolynomial ℂ) = hbarMonomial ((j.factorial : ℂ)⁻¹) 0 := by
  rw [show ((j + 1 : ℕ) : LaurentPolynomial ℂ) = hbarMonomial ((j + 1 : ℕ) : ℂ) 0 by
    simp [hbarMonomial], hbarMonomial_mul, add_zero, Nat.factorial_succ]
  congr 1
  have h1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
  rw [Nat.cast_mul, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]

theorem pderiv_inl_contractedTerm (l : Fin k) (hf : pderiv (Sum.inl l) f = 0) (j : ℕ) :
    pderiv (Sum.inl l) (contractedTerm f (j + 1)) = -vertexContraction l (contractedTerm f j) := by
  rw [contractedTerm, Derivation.map_smul, pderiv_inl_iterate f l hf, smul_neg, contractedTerm,
    map_smul, ← Nat.cast_smul_eq_nsmul (LaurentPolynomial ℂ), smul_smul,
    hbarMonomial_inv_factorial_mul]

/-- **The derivative of the exponential.** -/
theorem pderiv_inl_contracted (l : Fin k) (hf : pderiv (Sum.inl l) f = 0) :
    pderiv (Sum.inl l) (contracted f) = -vertexContraction l (contracted f) := by
  have h0 : pderiv (Sum.inl l) (contractedTerm f 0) = 0 := by
    rw [contractedTerm, Derivation.map_smul, pow_zero, Module.End.one_apply, hf, smul_zero]
  have hN : vertexContraction l (contractedTerm f f.totalDegree) = 0 := by
    rw [contractedTerm, map_smul, vertexContraction_eq_zero _ l (Nat.le_zero.1
      ((totalDegree_iterate_le f f.totalDegree).trans (Nat.sub_self _).le)), smul_zero]
  rw [contracted_eq, map_sum, Finset.sum_range_succ', h0, add_zero, map_sum, Finset.sum_range_succ,
    hN, add_zero, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => pderiv_inl_contractedTerm f l hf j

end FurtherTheorems.BVBFVGluing
