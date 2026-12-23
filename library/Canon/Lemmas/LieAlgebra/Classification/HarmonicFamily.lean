/-
Families in an abelian group that a Cartan matrix of finite type annihilates.
-/
import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixClassification

/-!
# Harmonic families

Let `M` be a Cartan matrix of finite type and `r` a family of elements of an abelian group with
`∑ j, M j i • r j = 0` for all `i`. If no member of the family is zero, then the components of `M`
are of type `A`.

## Main results

* `CartanMatrix.IsFiniteType.exists_equiv_A`: the case of one component.
* `CartanMatrix.IsFiniteType.exists_equiv_blockDiagonal_A`: the general case.
-/

open Matrix

namespace CartanMatrix

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℤ} {V : Type*} [AddCommGroup V] {r : ι → V}

/-- Combinations of the equations. -/
private theorem sum_mulVec_smul_eq_zero (hr : ∀ i, ∑ j, M j i • r j = 0) (c : ι → ℤ) :
    ∑ j, (M *ᵥ c) j • r j = 0 := by
  simp only [mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [mul_comm (M _ i), mul_smul, ← Finset.smul_sum, hr, smul_zero]

/-- A member of the family is zero if the matrix takes an integral vector to its place. -/
private theorem eq_zero_of_mulVec_eq [DecidableEq ι] (hr : ∀ i, ∑ j, M j i • r j = 0) (c : ι → ℤ)
    (k : ι) (h : M *ᵥ c = Pi.single k 1) : r k = 0 := by
  have h1 := sum_mulVec_smul_eq_zero hr c
  rw [h, Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)] at h1
  simpa using h1

/-- A sum with at most one member that is not zero. -/
private theorem sum_ite_val {n : ℕ} (k : ℕ) (a : ℤ) :
    (∑ j : Fin n, if j.val = k then a else 0) = if k < n then a else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩ (fun j _ hj => if_neg fun h => hj (Fin.ext h)) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

/-- Rows with members that are not zero next to the diagonal, and perhaps at one more place. -/
private theorem sum_chain {n : ℕ} (i k : Fin n) (f : Fin n → ℤ) (a b c d : ℤ)
    (h : ∀ j, f j = (if j.val = i then a else 0) + (if j.val = i + 1 then b else 0) +
      (if j.val + 1 = i then c else 0) + if j.val = k then d else 0) :
    ∑ j, f j = a + (if i.val + 1 < n then b else 0) + (if 0 < i.val then c else 0) + d := by
  have h1 (j : Fin n) : (if j.val + 1 = i then c else 0) =
      if j.val = i - 1 then (if 0 < i.val then c else 0) else 0 := by
    split_ifs <;> omega
  simp only [h, h1, Finset.sum_add_distrib, sum_ite_val, if_pos i.isLt, if_pos k.isLt]
  congr 2
  split_ifs <;> omega

/-- The columns of the matrices of the classification other than `A n` span a vector with one
member that is not zero. -/
private theorem IsDynkin.eq_or_exists {n : ℕ} {X : Matrix (Fin n) (Fin n) ℤ} (hX : IsDynkin X) :
    1 ≤ n ∧ X = CartanMatrix.A n ∨ ∃ c k, X *ᵥ c = Pi.single k 1 := by
  cases hX with
  | A n hn => exact .inl ⟨hn, rfl⟩
  | B n hn =>
    let c (j : ℕ) : ℤ := if j = 0 ∨ j + 1 = n then 1 else 2
    refine .inr ⟨fun j => c j, ⟨1, hn⟩, funext fun i => ?_⟩
    refine (sum_chain i i _ (2 * c i) (-(if i.val + 2 = n then 2 else 1) * c (i + 1)) (-c (i - 1)) 0
      fun j => ?_).trans ?_
    · simp only [CartanMatrix.B, of_apply, Fin.ext_iff]
      grind
    · simp only [Pi.single_apply, Fin.ext_iff, c]
      grind
  | C n hn =>
    refine .inr ⟨fun j => 1, ⟨0, by omega⟩, funext fun i => ?_⟩
    refine (sum_chain i i _ 2 (-1) (-(if i.val + 1 = n then 2 else 1)) 0 fun j => ?_).trans ?_
    · simp only [CartanMatrix.C, of_apply, Fin.ext_iff]
      grind
    · simp only [Pi.single_apply, Fin.ext_iff]
      grind
  | D n hn =>
    let c (j : ℕ) : ℤ := if j = 0 ∨ n ≤ j + 2 then 1 else 2
    refine .inr ⟨fun j => c j, ⟨1, by omega⟩, funext fun i => ?_⟩
    refine (sum_chain i ⟨if i.val + 1 = n then n - 3 else n - 1, by split_ifs <;> omega⟩ _ (2 * c i)
      (if i.val + 2 = n then 0 else -c (i + 1)) (if i.val + 1 = n then 0 else -c (i - 1))
      (if i.val + 1 = n then -2 else if i.val + 3 = n then -1 else 0) fun j => ?_).trans ?_
    · obtain h | h | h | h : i.val + 1 = n ∨ i.val + 2 = n ∨ i.val + 3 = n ∨ i.val + 3 < n := by
        omega
      all_goals
        simp only [CartanMatrix.D, of_apply, Fin.ext_iff, c]
        grind
    · simp only [Pi.single_apply, Fin.ext_iff, c]
      grind
  | E₆ => exact .inr ⟨![2, 3, 4, 6, 4, 2], 3, by decide⟩
  | E₇ => exact .inr ⟨![2, 2, 3, 4, 3, 2, 1], 0, by decide⟩
  | E₈ => exact .inr ⟨![2, 3, 4, 6, 5, 4, 3, 2], 7, by decide⟩
  | F₄ => exact .inr ⟨![2, 3, 2, 1], 0, by decide⟩
  | G₂ => exact .inr ⟨![2, 1], 0, by decide⟩

/-- A family that a matrix of type `A` annihilates is linear. -/
private theorem eq_smul_of_A {m : ℕ} {r : Fin (m + 1) → V}
    (hr : ∀ i, ∑ j, CartanMatrix.A (m + 1) j i • r j = 0) (k : Fin (m + 1)) :
    r k = ((k : ℕ) + 1) • r 0 := by
  let c (i : ℕ) : ℤ := -((k - i : ℕ) : ℤ)
  have h : CartanMatrix.A (m + 1) *ᵥ (fun i => c i) =
      Pi.single k 1 - Pi.single 0 (((k : ℕ) + 1 : ℕ) : ℤ) := funext fun i => by
    refine (sum_chain i i _ (2 * c i) (-c (i + 1)) (-c (i - 1)) 0 fun j => ?_).trans ?_
    · simp only [CartanMatrix.A, of_apply, Fin.ext_iff]
      grind
    · simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff, c, Fin.val_zero]
      grind
  have h1 := sum_mulVec_smul_eq_zero hr fun i => c i
  simp only [h, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib] at h1
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp),
    Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp), sub_eq_zero] at h1
  simpa only [Pi.single_eq_same, one_smul, natCast_zsmul] using h1

/-- An indecomposable Cartan matrix of finite type that annihilates a family without zeros is of
type `A`, and the family is linear along the chain. -/
theorem IsFiniteType.exists_equiv_A [Nonempty ι] (hM : IsFiniteType M) (hind : IsIndecomposable M)
    (hr : ∀ i, ∑ j, M j i • r j = 0) (h0 : ∀ i, r i ≠ 0) :
    ∃ (n : ℕ) (e : Fin (n + 1) ≃ ι), M.submatrix e e = CartanMatrix.A (n + 1) ∧
      ∀ j, r (e j) = ((j : ℕ) + 1) • r (e 0) := by
  classical
  obtain ⟨n, X, hX, f, hf, rfl⟩ := hM.isStandard hind
  have h (i) : ∑ j, M.submatrix f f j i • r (f j) = 0 :=
    (hf.sum_comp fun j => M j (f i) • r j).trans (hr _)
  obtain ⟨hn, hA⟩ | ⟨c, k, hc⟩ := hX.eq_or_exists
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hA] at h
    exact ⟨m, .ofBijective f hf, hA, eq_smul_of_A h⟩
  · exact absurd (eq_zero_of_mulVec_eq h c k hc) (h0 _)

omit [Fintype ι] in
/-- A matrix with a symmetric zero pattern is a sum of indecomposable matrices. -/
private theorem exists_isIndecomposable [Finite ι] (hM : ∀ i j, M i j = 0 → M j i = 0) :
    ∃ (m : ℕ) (f : ι → Fin m), f.Surjective ∧ (∀ i j, M i j ≠ 0 → f i = f j) ∧
      ∀ a, IsIndecomposable (M.submatrix (Subtype.val : {i // f i = a} → ι) Subtype.val) := by
  let s : Setoid ι :=
    { r i j := ∀ p : ι → Prop, (∀ i j, p i → M j i ≠ 0 → p j) → (p i ↔ p j)
      iseqv := ⟨fun _ _ _ => .rfl, fun h p hp => (h p hp).symm,
        fun h h' p hp => (h p hp).trans (h' p hp)⟩ }
  obtain ⟨m, ⟨u⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  have hs (i j) (h : M i j ≠ 0) : u ⟦i⟧ = u ⟦j⟧ := congrArg u (Quotient.sound fun p hp =>
    ⟨fun hi => hp i j hi fun h' => h (hM _ _ h'), fun hj => hp j i hj h⟩)
  refine ⟨m, fun i => u ⟦i⟧, u.surjective.comp Quotient.mk_surjective, hs, fun a p i j hi hp => ?_⟩
  exact ((Quotient.exact (u.injective (i.2.trans j.2.symm)) (fun i => ∃ h, p ⟨i, h⟩)
    fun i j ⟨hi, h⟩ hij => ⟨(hs j i hij).trans hi, hp ⟨i, hi⟩ _ h hij⟩).1 ⟨i.2, hi⟩).2

/-- A Cartan matrix of finite type that annihilates a family without zeros is a sum of matrices of
type `A`, and the family is linear along each chain. -/
theorem IsFiniteType.exists_equiv_blockDiagonal_A (hM : IsFiniteType M)
    (hr : ∀ i, ∑ j, M j i • r j = 0) (h0 : ∀ i, r i ≠ 0) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (e : (Σ a, Fin (n a + 1)) ≃ ι),
      M.submatrix e e = blockDiagonal' (fun a => CartanMatrix.A (n a + 1)) ∧
        ∀ a j, r (e ⟨a, j⟩) = ((j : ℕ) + 1) • r (e ⟨a, 0⟩) := by
  obtain ⟨m, f, hf, hMf, hind⟩ := exists_isIndecomposable hM.zero_symm
  have h (a) : ∃ (n : ℕ) (e : Fin (n + 1) ≃ {i // f i = a}),
      (M.submatrix Subtype.val Subtype.val).submatrix e e = CartanMatrix.A (n + 1) ∧
        ∀ j, r (e j) = ((j : ℕ) + 1) • r (e 0) := by
    have : Nonempty {i // f i = a} := nonempty_subtype.2 (hf a)
    refine IsFiniteType.exists_equiv_A (r := fun i : {i // f i = a} => r i)
      (hM.submatrix Subtype.val_injective) (hind a) (fun i => ?_) fun i => h0 i
    refine ((Finset.sum_subtype {j | f j = a} (by simp) fun j => M j i • r j).symm.trans ?_).trans
      (hr i)
    exact Finset.sum_filter_of_ne fun j _ h =>
      (hMf j i fun h' => h (by rw [h', zero_smul])).trans i.2
  choose n e he hre using h
  refine ⟨m, n, (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f), ?_, fun a j => hre a j⟩
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst hab
    rw [blockDiagonal'_apply_eq, ← he]
    rfl
  · rw [blockDiagonal'_apply_ne _ _ _ hab]
    by_contra h
    exact hab ((e a i).2.symm.trans ((hMf _ _ h).trans (e b j).2))

end CartanMatrix
