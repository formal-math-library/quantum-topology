import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.Other.Proofs.Lemmas.Algebra.Antisymmetrizer
import Canon.Published3.GroupTheory.Antisymmetrizer

/-!
# Antisymmetrizers from generators

Let `s i` be elements of a ring that satisfy the relations of the adjacent transpositions. By the
Coxeter presentation of the symmetric group, `m` consecutive ones of them, from `s a` on, are the
images of the adjacent transpositions of `m + 1` letters under a homomorphism. It takes the official
antisymmetrizer of the group of all permutations to `Canon.Antisymmetrizer.alternatingSum s a m`.

## Main results

* `alternatingSum_gen`: the antisymmetrizer of the adjacent transpositions themselves.
* `exists_map_antisymmetrizer`: the antisymmetrizer of any elements with these relations.
-/

open Equiv Canon.Antisymmetrizer

noncomputable section

namespace Published3.Links.Antisymmetrizer

/-- The adjacent transposition of `i` and `i + 1`, for `i < m`. -/
def adj (m i : ℕ) : Perm (Fin (m + 1)) :=
  if h : i < m then swap (Fin.castSucc ⟨i, h⟩) (Fin.succ ⟨i, h⟩) else 1

/-- The adjacent transpositions in the group ring. -/
def gen (m i : ℕ) : MonoidAlgebra ℤ (Perm (Fin (m + 1))) := MonoidAlgebra.of ℤ _ (adj m i)

/-- The adjacent transpositions satisfy their relations. -/
theorem relations_gen (m : ℕ) : Relations (gen m) m where
  mul_self i hi := by
    rw [gen, ← map_mul, adj, dif_pos hi, swap_mul_self, map_one]
  braid i hi := by
    simp only [gen, ← map_mul]
    congr 1
    have hi' : i < m := by omega
    rw [adj, dif_pos hi', adj, dif_pos hi]
    have e : Fin.castSucc (⟨i + 1, hi⟩ : Fin m) = Fin.succ ⟨i, hi'⟩ := rfl
    have h1 : Fin.castSucc (⟨i, hi'⟩ : Fin m) ≠ Fin.succ ⟨i, hi'⟩ := by simp [Fin.ext_iff]
    have h2 : Fin.succ (⟨i, hi'⟩ : Fin m) ≠ Fin.succ ⟨i + 1, hi⟩ := by simp [Fin.ext_iff]
    have h3 : Fin.castSucc (⟨i, hi'⟩ : Fin m) ≠ Fin.succ ⟨i + 1, hi⟩ := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      omega
    rw [e, swap_mul_swap_mul_swap h1 h3, swap_comm (Fin.castSucc _) (Fin.succ _),
      swap_comm (Fin.succ _) (Fin.succ _), swap_mul_swap_mul_swap h2.symm h3.symm, swap_comm]
  comm i j hij hj := by
    simp only [gen, ← map_mul]
    congr 1
    have hi : i < m := by omega
    rw [adj, dif_pos hi, adj, dif_pos hj]
    refine (Perm.disjoint_swap_swap ?_).commute
    simp [Fin.ext_iff]
    omega

/-- The official antisymmetrizer of the group of all permutations. -/
theorem antisymmetrizer_top (m : ℕ) :
    Published3.antisymmetrizer ℤ (⊤ : Subgroup (Perm (Fin (m + 1)))) =
      ∑ τ, (Perm.sign τ : ℤ) • MonoidAlgebra.of ℤ (Perm (Fin (m + 1))) τ := by
  simp [Published3.antisymmetrizer]

/-- The official antisymmetrizer changes sign under the adjacent transpositions. -/
theorem antisymmetrizer_mul_gen {m i : ℕ} (hi : i < m) :
    Published3.antisymmetrizer ℤ (⊤ : Subgroup (Perm (Fin (m + 1)))) * gen m i =
      -Published3.antisymmetrizer ℤ (⊤ : Subgroup (Perm (Fin (m + 1)))) := by
  have hs : Perm.sign (adj m i) = -1 := by
    rw [adj, dif_pos hi]
    exact Perm.sign_swap (by simp [Fin.ext_iff])
  rw [antisymmetrizer_top, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulRight (adj m i)) _ _ fun τ => ?_
  rw [gen, smul_mul_assoc, ← map_mul, coe_mulRight, Perm.sign_mul, hs]
  simp

/-- A sign change under the generators from the right passes to coset sums. -/
theorem mul_cosetSum {R : Type*} [Ring R] {s : ℕ → R} {b : R} :
    ∀ (m a : ℕ), (∀ j, a ≤ j → j < a + m → b * s j = -b) →
      b * cosetSum s a m = (m + 1) • b
  | 0, _, _ => by simp [cosetSum]
  | m + 1, a, hb => by
    rw [cosetSum, mul_sub, mul_one, ← mul_assoc,
      mul_cosetSum m (a + 1) (fun j hj hj' => hb j (by omega) (by omega)), smul_mul_assoc,
      hb a le_rfl (by omega), smul_neg, sub_neg_eq_add, succ_nsmul' b (m + 1)]

/-- A sign change under the generators from the right passes to alternating sums. -/
theorem mul_alternatingSum {R : Type*} [Ring R] {s : ℕ → R} {b : R} :
    ∀ (m a : ℕ), (∀ j, a ≤ j → j < a + m → b * s j = -b) →
      b * alternatingSum s a m = (m + 1).factorial • b
  | 0, _, _ => by simp [alternatingSum]
  | m + 1, a, hb => by
    rw [alternatingSum, ← mul_assoc, mul_cosetSum (m + 1) a hb, smul_mul_assoc,
      mul_alternatingSum m (a + 1) (fun j hj hj' => hb j (by omega) (by omega)), smul_smul,
      Nat.factorial_succ (m + 1)]

/-- A permutation acts on the alternating sum by its sign. -/
theorem of_mul_alternatingSum (m : ℕ) (τ : Perm (Fin (m + 1))) :
    MonoidAlgebra.of ℤ _ τ * alternatingSum (gen m) 0 m =
      (Perm.sign τ : ℤ) • alternatingSum (gen m) 0 m := by
  have hτ : τ ∈ Submonoid.closure (Set.range fun i : Fin m => swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hτ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have h := (relations_gen m).mul_alternatingSum m 0 (by omega) i (Nat.zero_le _) (by omega)
    rw [gen, adj, dif_pos i.2] at h
    dsimp only
    rw [Perm.sign_swap (by simp [Fin.ext_iff])]
    simpa using h
  | one => rw [map_one, one_mul, Perm.sign_one, Units.val_one, one_smul]
  | mul x y _ _ hx hy =>
    rw [map_mul, mul_assoc, hy, mul_smul_comm, hx, smul_smul, Perm.sign_mul, mul_comm]
    simp

/-- **Antisymmetrizers.** The alternating sum of all adjacent transpositions is the official
antisymmetrizer of the group of all permutations. -/
theorem alternatingSum_gen (m : ℕ) : alternatingSum (gen m) 0 m =
    Published3.antisymmetrizer ℤ (⊤ : Subgroup (Perm (Fin (m + 1)))) := by
  have h1 := mul_alternatingSum (s := gen m) m 0 fun j _ hj =>
    antisymmetrizer_mul_gen (show j < m by omega)
  have h2 : Published3.antisymmetrizer ℤ (⊤ : Subgroup (Perm (Fin (m + 1)))) *
      alternatingSum (gen m) 0 m = (m + 1).factorial • alternatingSum (gen m) 0 m := by
    rw [antisymmetrizer_top, Finset.sum_mul]
    simp_rw [smul_mul_assoc, of_mul_alternatingSum, smul_smul, ← Units.val_mul, Int.units_mul_self]
    simp [Fintype.card_perm]
  refine MonoidAlgebra.coeff_injective (nsmul_right_injective (Nat.factorial_ne_zero (m + 1)) ?_)
  exact (map_nsmul MonoidAlgebra.coeffAddEquiv _ _).symm.trans
    ((congrArg MonoidAlgebra.coeff (h2.symm.trans h1)).trans
      (map_nsmul MonoidAlgebra.coeffAddEquiv _ _))

section Map

variable {R S : Type*} [Ring R] [Ring S] {s : ℕ → R} {t : ℕ → S} (f : R →+* S) {a N : ℕ}
  (h : ∀ i < N, t (a + i) = f (s i))

include h

/-- Coset sums are carried along a ring homomorphism that shifts the generators. -/
theorem map_cosetSum : ∀ m i, i + m ≤ N → cosetSum t (a + i) m = f (cosetSum s i m)
  | 0, _, _ => (map_one f).symm
  | m + 1, i, hi => by
    rw [cosetSum, cosetSum, map_sub, map_one, map_mul, ← map_cosetSum m (i + 1) (by omega),
      ← h i (by omega), add_assoc]

/-- Alternating sums are carried along a ring homomorphism that shifts the generators. -/
theorem map_alternatingSum :
    ∀ m i, i + m ≤ N → alternatingSum t (a + i) m = f (alternatingSum s i m)
  | 0, _, _ => (map_one f).symm
  | m + 1, i, hi => by
    rw [alternatingSum, alternatingSum, map_mul, ← map_alternatingSum m (i + 1) (by omega),
      ← map_cosetSum f h (m + 1) i hi, add_assoc]

end Map

/-- **Antisymmetrizers from generators.** If elements `s i` of a ring satisfy the relations of the
adjacent transpositions, a homomorphism from the group ring of the permutations of `m + 1` letters
takes the adjacent transpositions to `s a, …, s (a + m - 1)`, and it takes the official
antisymmetrizer of all permutations to the alternating sum of these elements. -/
theorem exists_map_antisymmetrizer {R : Type*} [Ring R] {s : ℕ → R} {N : ℕ} (hs : Relations s N)
    {a m : ℕ} (h : a + m ≤ N) : ∃ f : MonoidAlgebra ℤ (Perm (Fin (m + 1))) →+* R,
      (∀ i : Fin m, f (MonoidAlgebra.of ℤ _ (swap i.castSucc i.succ)) = s (a + i)) ∧
        f (Published3.antisymmetrizer ℤ ⊤) = alternatingSum s a m := by
  let u : Fin m → Rˣ := fun i =>
    ⟨s (a + i), s (a + i), hs.mul_self _ (by omega), hs.mul_self _ (by omega)⟩
  obtain ⟨φ, hφ⟩ := Perm.exists_lift_of_coxeter_relations u
    (fun i => Units.ext (hs.mul_self _ (by omega)))
    (fun i j hij => Units.ext (hs.comm _ _ (by omega) (by omega)))
    (fun i j hij => Units.ext (by
      have := hs.braid (a + i) (by omega)
      rwa [show a + (i : ℕ) + 1 = a + j by omega] at this))
  let f : MonoidAlgebra ℤ (Perm (Fin (m + 1))) →+* R :=
    (MonoidAlgebra.lift ℤ R (Perm (Fin (m + 1))) ((Units.coeHom R).comp φ)).toRingHom
  have hf : ∀ i : Fin m, f (MonoidAlgebra.of ℤ _ (swap i.castSucc i.succ)) = s (a + i) := fun i =>
    (MonoidAlgebra.lift_of ((Units.coeHom R).comp φ) _).trans (congrArg Units.val (hφ i))
  refine ⟨f, hf, ?_⟩
  rw [← alternatingSum_gen]
  refine (map_alternatingSum (s := gen m) f (a := a) (N := m) (fun i hi => ?_) m 0 (by omega)).symm
  rw [gen, adj, dif_pos hi]
  exact (hf ⟨i, hi⟩).symm

end Published3.Links.Antisymmetrizer
