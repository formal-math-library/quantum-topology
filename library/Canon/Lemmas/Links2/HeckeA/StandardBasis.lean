import Canon.Published2.HeckeA.StandardBasis

/-!
# Products in the standard basis of the Hecke algebra of type A

* `Published2.HeckeA.T_mul_standardBasis_of_lt`, `Published2.HeckeA.T_mul_standardBasis_of_gt`: the
  product of a generator with a basis vector.
* `Published2.HeckeA.standardTrace_mul`: the value of the standard trace on a product of two basis
  vectors.
* `Published2.HeckeA.standardTrace_comm`: the standard trace is a trace.
-/

open Garside.Perm StandardForms.JimboHecke

namespace Published2.HeckeA

variable {R : Type*} [CommRing R] (a b : R) {m : ℕ}

/-- A word without superfluous letters is a reduced word of its permutation. -/
theorem isReducedWord_wordPerm {w : List (Fin m)} (hw : IsReduced w) :
    IsReducedWord (k := m + 1) (wordPerm w) w :=
  ⟨toPerm_prod_map_σ w, fun v hv =>
    (isReduced_iff_forall_le w).1 hw v ((toPerm_prod_map_σ v).symm.trans hv)⟩

/-- Every permutation has a reduced word. -/
theorem exists_isReducedWord {n : ℕ} (π : Equiv.Perm (Fin n)) : ∃ w, IsReducedWord π w := by
  rcases n with _ | m
  · exact ⟨[], Subsingleton.elim _ _, fun _ _ => Nat.zero_le _⟩
  · obtain ⟨w, rfl, hw⟩ := exists_isReduced π
    exact ⟨w, isReducedWord_wordPerm hw⟩

/-- The permutation of a word has at most as many inversions as the word has letters. -/
theorem invCount_toPerm_le {n : ℕ} (w : List (Fin (n - 1))) :
    invCount (Braid.BraidGroup.toPerm n (w.map Braid.BraidGroup.σ).prod) ≤ w.length := by
  rcases n with _ | m
  · rw [Subsingleton.elim (Braid.BraidGroup.toPerm 0 _) 1, invCount_one]
    exact Nat.zero_le _
  · rw [toPerm_prod_map_σ (m := m) w]
    exact invCount_wordPerm_le (m := m) w

/-- A reduced word has as many letters as the permutation has inversions. -/
theorem length_eq_invCount {n : ℕ} {π : Equiv.Perm (Fin n)} {w : List (Fin (n - 1))}
    (h : IsReducedWord π w) : w.length = invCount π := by
  refine le_antisymm ?_ (h.1 ▸ invCount_toPerm_le w)
  rcases n with _ | m
  · exact (h.2 [] (Subsingleton.elim _ _)).trans (Nat.zero_le _)
  · obtain ⟨v, rfl, hv⟩ := exists_isReduced π
    exact (h.2 v (toPerm_prod_map_σ v)).trans_eq hv.symm

/-- The standard basis is the lift of the permutations along the generators. -/
theorem standardBasis_eq_permBraid (π : Equiv.Perm (Fin (m + 1))) :
    standardBasis a b (m + 1) π =
      permBraid (m := m) (fun i => (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1))) π := by
  obtain ⟨w, rfl, hw⟩ := exists_isReduced π
  rw [standardBasis_apply a b (isReducedWord_wordPerm hw),
    permBraid_wordPerm (braidRel_T a b) hw]

/-- The basis vector of the identity is `1`. -/
theorem standardBasis_one (n : ℕ) : standardBasis a b n 1 = 1 :=
  standardBasis_apply a b (w := []) ⟨map_one _, fun _ _ => Nat.zero_le _⟩

/-- The basis vector of the transposition of two neighbours is the generator. -/
theorem standardBasis_adjSwap (i : Fin m) :
    standardBasis a b (m + 1) (adjSwap i) =
      (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1)) := by
  rw [standardBasis_eq_permBraid, permBraid_adjSwap (braidRel_T a b)]

/-- Basis vectors multiply to a basis vector when the numbers of inversions add up. -/
theorem standardBasis_mul {n : ℕ} {π ρ : Equiv.Perm (Fin n)}
    (h : invCount (π * ρ) = invCount π + invCount ρ) :
    standardBasis a b n π * standardBasis a b n ρ = standardBasis a b n (π * ρ) := by
  cases n with
  | zero => rw [Subsingleton.elim π 1, one_mul, standardBasis_one, one_mul]
  | succ m => simp only [standardBasis_eq_permBraid, permBraid_mul (braidRel_T a b) h]

/-- The product of a generator with a basis vector, if the length grows. -/
theorem T_mul_standardBasis_of_lt {i : Fin m} {π : Equiv.Perm (Fin (m + 1))}
    (h : π⁻¹ i.castSucc < π⁻¹ i.succ) :
    (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1)) * standardBasis a b (m + 1) π =
      standardBasis a b (m + 1) (adjSwap i * π) := by
  rw [← standardBasis_adjSwap, standardBasis_mul]
  rw [invCount_adjSwap_mul_of_lt h, invCount_adjSwap, add_comm]

/-- The product of a generator with a basis vector, if the length drops. -/
theorem T_mul_standardBasis_of_gt {i : Fin m} {π : Equiv.Perm (Fin (m + 1))}
    (h : π⁻¹ i.succ < π⁻¹ i.castSucc) :
    (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1)) * standardBasis a b (m + 1) π =
      a • standardBasis a b (m + 1) π + b • standardBasis a b (m + 1) (adjSwap i * π) := by
  have h' : (adjSwap i * π)⁻¹ i.castSucc < (adjSwap i * π)⁻¹ i.succ := by
    simpa [mul_inv_rev] using h
  have e := T_mul_standardBasis_of_lt a b h'
  rw [adjSwap_mul_cancel_left] at e
  rw [← e, ← mul_assoc, HeckeAlgebraB.T_mul_self, add_mul, smul_mul_assoc,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- The standard trace of a basis vector. -/
theorem standardTrace_standardBasis {n : ℕ} (π : Equiv.Perm (Fin n)) :
    standardTrace a b n (standardBasis a b n π) = if π = 1 then 1 else 0 := by
  rw [standardTrace, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- The standard trace of a product of two basis vectors is a power of `b` if the permutations are
inverse to each other, and `0` otherwise. -/
theorem standardTrace_mul {n : ℕ} (π ρ : Equiv.Perm (Fin n)) :
    standardTrace a b n (standardBasis a b n π * standardBasis a b n ρ) =
      if π * ρ = 1 then b ^ invCount π else 0 := by
  rcases n with _ | m
  · rw [Subsingleton.elim π 1, Subsingleton.elim ρ 1, standardBasis_one, one_mul,
      ← standardBasis_one a b, standardTrace_standardBasis]
    simp
  · induction hk : invCount π generalizing π ρ with
    | zero =>
      obtain ⟨w, rfl, hw⟩ := exists_isReduced π
      rw [hw, List.length_eq_zero_iff] at hk
      rw [hk, wordPerm_nil, standardBasis_one, one_mul, standardTrace_standardBasis, one_mul,
        pow_zero]
    | succ k ih =>
      have hne : π ≠ 1 := by
        rintro rfl
        simp at hk
      obtain ⟨i, hi⟩ := exists_descent_of_ne_one hne
      obtain ⟨τ, rfl⟩ : ∃ τ, π = τ * adjSwap i := ⟨π * adjSwap i, by rw [mul_assoc]; simp⟩
      have hi' : τ i.castSucc < τ i.succ := by simpa using hi
      have hl := invCount_mul_adjSwap_of_lt hi'
      have hτ : invCount τ = k := by omega
      rw [← standardBasis_mul a b (by rw [hl, invCount_adjSwap]), standardBasis_adjSwap, mul_assoc]
      have key : τ * ρ = 1 → ρ⁻¹ i.castSucc < ρ⁻¹ i.succ := fun h => by
        rwa [← eq_inv_of_mul_eq_one_left h]
      have key' : τ * adjSwap i * ρ = 1 → ρ⁻¹ i.succ < ρ⁻¹ i.castSucc := fun h => by
        rwa [← eq_inv_of_mul_eq_one_left h]
      have hne' : ρ⁻¹ i.castSucc ≠ ρ⁻¹ i.succ := fun e => i.castSucc_lt_succ.ne (ρ⁻¹.injective e)
      rcases hne'.lt_or_gt with h | h
      · rw [T_mul_standardBasis_of_lt a b h, ih τ _ hτ, ← mul_assoc,
          if_neg fun e => (key' e).not_gt h, if_neg fun e => (key' e).not_gt h]
      · rw [T_mul_standardBasis_of_gt a b h, mul_add, mul_smul_comm, mul_smul_comm, map_add,
          map_smul, map_smul, ih τ _ hτ, ih τ _ hτ, if_neg fun e => (key e).not_gt h, smul_zero,
          zero_add, ← mul_assoc, smul_eq_mul, mul_ite, mul_zero, pow_succ']

/-- The standard trace is a trace. -/
theorem standardTrace_comm {n : ℕ} (x y : HeckeAlgebraB R a b n) :
    standardTrace a b n (x * y) = standardTrace a b n (y * x) := by
  have h : ∀ π, standardTrace a b n ∘ₗ LinearMap.mulLeft R (standardBasis a b n π) =
      standardTrace a b n ∘ₗ LinearMap.mulRight R (standardBasis a b n π) := fun π =>
    (standardBasis a b n).ext fun ρ => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        standardTrace_mul]
      by_cases e : π * ρ = 1
      · rw [if_pos e, if_pos (mul_eq_one_comm.1 e), eq_inv_of_mul_eq_one_left e, invCount_inv]
      · rw [if_neg e, if_neg fun e' => e (mul_eq_one_comm.1 e')]
  have h' : standardTrace a b n ∘ₗ LinearMap.mulRight R y =
      standardTrace a b n ∘ₗ LinearMap.mulLeft R y :=
    (standardBasis a b n).ext fun π => LinearMap.congr_fun (h π) y
  exact LinearMap.congr_fun h' x

end Published2.HeckeA
