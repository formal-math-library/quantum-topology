import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Directions

/-!
# The complex of the operators of all directions

The operators of the `r` directions, alternately with their `(p - 1)`th powers, make a complex:
its terms are the functions of `a : Fin r → ℕ` whose value at `a` has degree `p ^ r * m` and
weight `p ^ l * pos (a l)` in the direction `l`, `pos (2 j) = j p`, `pos (2 j + 1) = j p + 1`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.differential`: the differential.
* `GarsideBaxter.FiniteGeneration.term`: the terms.

## Main statements

* `differential_differential`: the differential squares to zero.
* `differential_mem_term`: it raises the degree by one.
-/

noncomputable section

open MvPolynomial

namespace GarsideBaxter.FiniteGeneration

variable (k : Type*) [Field k] (p : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ)

/-- Functions of a multi-index with values in the polynomials. -/
abbrev Forms : Type _ :=
  (Fin r → ℕ) → MvPolynomial (ι × (Fin r → Fin p)) k

variable {r} in
/-- The degree and weights of the piece at a multi-index. -/
def pieceWeight (m : ℕ) (a : Fin r → ℕ) : ℕ × (Fin r → ℕ) :=
  (p ^ r * m, fun l => p ^ (l : ℕ) * position p (a l))

/-- **The term of degree `N`.** -/
def term (m N : ℕ) : Submodule k (Forms k p ι r) where
  carrier := {f | ∀ a, IsWeightedHomogeneous (variableWeight p ι) (f a) (pieceWeight p m a) ∧
    (∑ l, a l ≠ N → f a = 0)}
  zero_mem' _ := ⟨isWeightedHomogeneous_zero k _ _, fun _ => rfl⟩
  add_mem' hf hg a := ⟨(hf a).1.add (hg a).1, fun h => by
    rw [Pi.add_apply, (hf a).2 h, (hg a).2 h, add_zero]⟩
  smul_mem' c _ hf a := ⟨Submodule.smul_mem (weightedHomogeneousSubmodule k _ _) c (hf a).1,
    fun h => by rw [Pi.smul_apply, (hf a).2 h, smul_zero]⟩

variable {r} in
/-- The sign of a step in the direction `l` to `b`. -/
def stepSign (l : Fin r) (b : Fin r → ℕ) : k :=
  (-1) ^ ∑ i ∈ Finset.univ.filter (· < l), b i

/-- **The differential.** -/
def differential : Forms k p ι r →ₗ[k] Forms k p ι r :=
  LinearMap.pi fun b => ∑ l : Fin r, if 0 < b l then
    stepSign k l b • (stepOp k p ι l (b l - 1) ∘ₗ LinearMap.proj (Function.update b l (b l - 1)))
    else 0

variable {k p ι r}

/-- The differential at a place. -/
theorem differential_apply (f : Forms k p ι r) (b : Fin r → ℕ) :
    differential k p ι r f b = ∑ l, if 0 < b l then
      stepSign k l b • stepOp k p ι l (b l - 1) (f (Function.update b l (b l - 1))) else 0 := by
  rw [differential, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Changing an entry below `l` changes the parity of the sign. -/
theorem stepSign_update_of_lt {l i : Fin r} (hi : i < l) {b : Fin r → ℕ} (hb : 0 < b i) :
    stepSign k l (Function.update b i (b i - 1)) = -stepSign k l b := by
  have hmem : i ∈ Finset.univ.filter (· < l) := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
  have e : ∑ j ∈ Finset.univ.filter (· < l), b j =
      ∑ j ∈ Finset.univ.filter (· < l), Function.update b i (b i - 1) j + 1 := by
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem, Function.update_self,
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
    omega
  rw [stepSign, stepSign, e, pow_succ]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Changing an entry from `l` on keeps the sign. -/
theorem stepSign_update_of_le {l i : Fin r} (hi : l ≤ i) (b : Fin r → ℕ) (v : ℕ) :
    stepSign k l (Function.update b i v) = stepSign k l b := by
  rw [stepSign, stepSign]
  congr 1
  exact Finset.sum_congr rfl fun j hj =>
    Function.update_of_ne (((Finset.mem_filter.1 hj).2.trans_le hi).ne) _ _

variable [Fact p.Prime] [CharP k p]

/-- **The differential squares to zero.** -/
theorem differential_differential (f : Forms k p ι r) :
    differential k p ι r (differential k p ι r f) = 0 := by
  funext b
  let F : Fin r × Fin r → MvPolynomial (ι × (Fin r → Fin p)) k := fun z =>
    if 0 < b z.1 then stepSign k z.1 b • stepOp k p ι z.1 (b z.1 - 1)
      (if 0 < Function.update b z.1 (b z.1 - 1) z.2 then
        stepSign k z.2 (Function.update b z.1 (b z.1 - 1)) •
          stepOp k p ι z.2 (Function.update b z.1 (b z.1 - 1) z.2 - 1)
            (f (Function.update (Function.update b z.1 (b z.1 - 1)) z.2
              (Function.update b z.1 (b z.1 - 1) z.2 - 1)))
      else 0) else 0
  have hF : differential k p ι r (differential k p ι r f) b = ∑ z, F z := by
    rw [differential_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : 0 < b l
    · simp only [F, if_pos hl]
      rw [differential_apply, map_sum, Finset.smul_sum]
    · simp [F, hl]
  rw [hF, Pi.zero_apply]
  have hdiag : ∀ l, F (l, l) = 0 := fun l => by
    simp only [F, Function.update_self]
    by_cases h1 : 0 < b l
    · by_cases h2 : 0 < b l - 1
      · rw [if_pos h1, if_pos h2, map_smul, ← Module.End.mul_apply]
        have := stepOp_succ_mul (k := k) p (ι := ι) l (b l - 1 - 1)
        rw [show b l - 1 - 1 + 1 = b l - 1 by omega] at this
        rw [this, LinearMap.zero_apply, smul_zero, smul_zero]
      · rw [if_pos h1, if_neg h2, map_zero, smul_zero]
    · rw [if_neg h1]
  have hswap : ∀ z, F z + F z.swap = 0 := by
    intro z
    obtain ⟨l, i⟩ := z
    rcases eq_or_ne l i with rfl | hli
    · simp [hdiag l]
    · simp only [F, Prod.swap_prod_mk, Function.update_of_ne hli.symm, Function.update_of_ne hli]
      by_cases hl : 0 < b l
      · by_cases hi : 0 < b i
        · rw [if_pos hl, if_pos hi, if_pos hi, if_pos hl, map_smul, map_smul, smul_smul, smul_smul,
            Function.update_comm hli, ← Module.End.mul_apply, ← Module.End.mul_apply,
            (commute_stepOp p l i _ _).eq, ← add_smul]
          rcases hli.lt_or_gt with h | h
          · rw [stepSign_update_of_lt h hl, stepSign_update_of_le h.le, mul_neg, mul_comm,
              neg_add_cancel, zero_smul]
          · rw [stepSign_update_of_le h.le, stepSign_update_of_lt h hi, mul_neg, mul_comm,
              add_neg_cancel, zero_smul]
        · simp [hl, hi]
      · simp [hl]
  refine Finset.sum_involution (fun z _ => z.swap) (fun z _ => hswap z) (fun z _ hne heq => ?_)
    (fun _ _ => Finset.mem_univ _) (fun z _ => Prod.swap_swap z)
  obtain ⟨l, i⟩ := z
  obtain rfl : i = l := congrArg Prod.fst heq
  exact hne (hdiag _)

omit [CharP k p] in
/-- A step maps a piece to the next one. -/
theorem isWeightedHomogeneous_stepOp (l : Fin r) (m : ℕ) {a : Fin r → ℕ}
    {q : MvPolynomial (ι × (Fin r → Fin p)) k}
    (hq : IsWeightedHomogeneous (variableWeight p ι) q (pieceWeight p m a)) :
    IsWeightedHomogeneous (variableWeight p ι) (stepOp k p ι l (a l) q)
      (pieceWeight p m (Function.update a l (a l + 1))) := by
  have e : pieceWeight p m (Function.update a l (a l + 1)) =
      pieceWeight p m a + (0, Pi.single l
        ((if Even (a l) then 1 else p - 1) * p ^ (l : ℕ))) := by
    refine Prod.ext (by simp [pieceWeight]) (funext fun i => ?_)
    by_cases hi : i = l
    · subst hi
      simp [pieceWeight, position_succ, mul_add, mul_comm]
    · simp [pieceWeight, hi]
  rw [e]
  unfold stepOp
  split_ifs with h
  · simpa using isWeightedHomogeneous_directionOp p l hq
  · exact isWeightedHomogeneous_directionOp_pow p l (p - 1) hq

omit [CharP k p] in
/-- **The differential raises the degree by one.** -/
theorem differential_mem_term {m N : ℕ} {f : Forms k p ι r} (hf : f ∈ term k p ι r m N) :
    differential k p ι r f ∈ term k p ι r m (N + 1) := by
  intro b
  rw [differential_apply]
  refine ⟨Submodule.sum_mem (weightedHomogeneousSubmodule k _ _) fun l _ => ?_,
    fun hb => Finset.sum_eq_zero fun l _ => ?_⟩
  · split_ifs with hl
    · refine Submodule.smul_mem (weightedHomogeneousSubmodule k _ _) _ ?_
      have h := isWeightedHomogeneous_stepOp l m (hf (Function.update b l (b l - 1))).1
      rwa [Function.update_self, show b l - 1 + 1 = b l by omega, Function.update_idem,
        Function.update_eq_self] at h
    · exact Submodule.zero_mem _
  · split_ifs with hl
    · rw [(hf _).2, map_zero, smul_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), Function.update_self,
        Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hb
      omega
    · rfl

end GarsideBaxter.FiniteGeneration
