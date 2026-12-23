import Canon.Lemmas.FurtherTheorems.BandWordProblem.Simples

/-!
# A positive word for a canonical factor

A canonical factor is the product of the band generators of the strands `i` and `π i`, for its
permutation `π` and the strands `i` with `π i < i`, taken in decreasing order. The number of these
letters tells whether the factor is `1` or `δ`.
-/

open Equiv

namespace FurtherTheorems.BandWordProblem

open Braid Braid.BraidGroup Braid.DualSimples

variable {n : ℕ}

/-- The pairs `(i, π i)` of the `r` greatest strands `i` with `π i < i`, in decreasing order of
`i`. -/
def descents (π : Perm (Fin n)) (r : ℕ) : List (Fin n × Fin n) :=
  (((List.finRange n).reverse.take r).filter fun i => π i < i).map fun i => (i, π i)

/-- One more strand is taken into account. -/
theorem descents_succ (π : Perm (Fin n)) {r : ℕ} {i : Fin n} (hi : (i : ℕ) + (r + 1) = n) :
    descents π (r + 1) = descents π r ++ if π i < i then [(i, π i)] else [] := by
  have hr : (List.finRange n).reverse[r]? = some i := by
    rw [List.getElem?_reverse (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    simp only [List.length_finRange, List.getElem_finRange, Option.some.injEq]
    exact Fin.ext (by simp; omega)
  rw [descents, List.take_add_one, hr, Option.toList_some, List.filter_append, List.map_append,
    descents]
  split_ifs with h <;> simp [h]

/-- The first letters of the word of a canonical factor, and what is left of the factor. -/
theorem exists_prod_descents {A : BraidGroup n}
    (hA : A ∈ Garside.simples (bandGenerators n) (dualGarside n)) {r : ℕ} (hr : r ≤ n) :
    ∃ R ∈ Garside.simples (bandGenerators n) (dualGarside n),
      A = ((descents (toPerm n A) r).map fun x => band x.1 x.2).prod * R ∧
      (∀ i : Fin n, n ≤ (i : ℕ) + r → toPerm n R i = i) ∧
      ∀ i : Fin n, (i : ℕ) + r < n → (toPerm n A i < i → toPerm n R i = toPerm n A i) ∧
        (i ≤ toPerm n A i → i ≤ toPerm n R i) := by
  induction r with
  | zero =>
    refine ⟨A, hA, by simp [descents], fun i hi => ?_, fun i _ => ⟨fun _ => rfl, id⟩⟩
    have := i.isLt
    omega
  | succ r ih =>
    obtain ⟨R, hR, hAR, hfix, hrest⟩ := ih (by omega)
    set i : Fin n := ⟨n - (r + 1), by omega⟩ with hi
    have hir : (i : ℕ) + (r + 1) = n := by simp [hi]; omega
    obtain ⟨h1, h2⟩ := hrest i (by omega)
    have hdesc := isDescending_toPerm hR
    rw [descents_succ _ hir]
    by_cases hlt : toPerm n A i < i
    · have hRi := h1 hlt
      have hle := (band_le_iff_sameCycle hR i (toPerm n R i)).2 ⟨1, by simp⟩
      have hR' := inv_mul_mem_simples hR (one_le_iff.2 (band_mem_bandSubmonoid i (toPerm n R i)))
        hle (dualPrefixLE_refl R)
      have hperm : ∀ k, toPerm n ((band i (toPerm n R i))⁻¹ * R) k =
          swap i (toPerm n R i) (toPerm n R k) := by
        intro k
        rw [map_mul, map_inv, toPerm_band, swap_inv, Perm.mul_apply]
      refine ⟨_, hR', ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rw [if_pos hlt, List.map_append, List.prod_append, ← hRi]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [mul_assoc, mul_inv_cancel_left]
        exact hAR
      · rw [hperm]
        by_cases hki : k = i
        · rw [hki, swap_apply_right]
        · have hk' : (k : ℕ) ≠ i := fun e => hki (Fin.ext e)
          have hRk := hfix k (by omega)
          rw [hRk, swap_apply_of_ne_of_ne hki]
          intro e
          rw [← hRi, ← e] at hlt
          change (k : ℕ) < i at hlt
          omega
      · have hki : k < i := by change (k : ℕ) < i; omega
        obtain ⟨h3, h4⟩ := hrest k (by omega)
        rw [hperm]
        refine ⟨fun hk' => ?_, fun hk' => ?_⟩
        · rw [h3 hk', swap_apply_of_ne_of_ne]
          · exact (hk'.trans hki).ne
          · intro e
            rw [← h3 hk'] at e
            exact hki.ne ((toPerm n R).injective e)
        · have h5 := h4 hk'
          by_cases hRk : toPerm n R k = i
          · rw [hRk, swap_apply_left]
            refine ((hdesc k).2 h5 _ ?_).1
            rw [← hRk]
            exact ⟨2, by simp [pow_succ]⟩
          · rw [swap_apply_of_ne_of_ne hRk fun e => hki.ne ((toPerm n R).injective e)]
            exact h5
    · have h3 := h2 (not_lt.1 hlt)
      have hRi : toPerm n R i = i := by
        refine le_antisymm (not_lt.1 fun h4 => ?_) h3
        have h5 := hfix (toPerm n R i) (by
          change (i : ℕ) < toPerm n R i at h4
          omega)
        exact h4.ne' ((toPerm n R).injective h5)
      refine ⟨R, hR, by simpa [if_neg hlt] using hAR, fun k hk => ?_,
        fun k hk => hrest k (by omega)⟩
      by_cases hki : k = i
      · rw [hki, hRi]
      · have hk' : (k : ℕ) ≠ i := fun e => hki (Fin.ext e)
        exact hfix k (by omega)

/-- The strands of every letter are in decreasing order. -/
theorem lt_of_mem_descents {π : Perm (Fin n)} {r : ℕ} {x : Fin n × Fin n} (hx : x ∈ descents π r) :
    x.2 < x.1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  simpa using (List.mem_filter.1 hi).2

/-- A canonical factor is the product of its letters. -/
theorem prod_descents {A : BraidGroup n}
    (hA : A ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    ((descents (toPerm n A) n).map fun x => band x.1 x.2).prod = A := by
  obtain ⟨R, hR, h, hfix, -⟩ := exists_prod_descents hA le_rfl
  have hR1 : R = 1 := toPerm_injOn_simples hR (dual_one_mem_simples n) (by
    ext i
    rw [hfix i (by omega), map_one, Perm.one_apply])
  rw [hR1, mul_one] at h
  exact h.symm

/-- The number of letters of a canonical factor is its exponent sum. -/
theorem length_descents {A : BraidGroup n}
    (hA : A ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    Multiplicative.toAdd (exponentSum n A) = (descents (toPerm n A) n).length := by
  conv_lhs => rw [← prod_descents hA]
  exact DualGarside.toAdd_exponentSum_bandWord _ fun x hx => lt_of_mem_descents hx

/-- Only the trivial factor has no letters. -/
theorem length_descents_eq_zero_iff {A : BraidGroup n}
    (hA : A ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    (descents (toPerm n A) n).length = 0 ↔ A = 1 := by
  have h := length_descents hA
  refine ⟨fun h0 => DualGarside.eq_one_of_exponentSum_eq_zero hA.1 (by rw [h, h0]; rfl), ?_⟩
  rintro rfl
  rw [map_one, toAdd_one] at h
  exact_mod_cast h.symm

/-- Only the factor `δ` has `n - 1` letters. -/
theorem length_descents_add_one_eq_iff (hn : 0 < n) {A : BraidGroup n}
    (hA : A ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    (descents (toPerm n A) n).length + 1 = n ↔ A = dualGarside n := by
  have h := length_descents hA
  have hδ := DualGarside.toAdd_exponentSum_dualGarside n
  refine ⟨fun h0 => inv_mul_eq_one.1 (DualGarside.eq_one_of_exponentSum_eq_zero hA.2 ?_), ?_⟩
  · rw [toAdd_exponentSum_mul, toAdd_exponentSum_inv, h, hδ]
    omega
  · rintro rfl
    rw [hδ] at h
    omega

end FurtherTheorems.BandWordProblem
