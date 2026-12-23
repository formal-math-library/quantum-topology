import Canon.Lemmas.JonesRep.SuNormalised
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generating `su(2)` and `su(3)` from a diagonal and a mixing unitary matrix

The hypotheses of `JonesRep.mem_of_normalised` (a Lie algebra of skew-Hermitian matrices
normalised by a diagonal unitary matrix `S` with distinct quotients and by a unitary matrix `B`
that is no direct sum contains all traceless skew-Hermitian matrices) in the form in which a
sector of dimension two or three of a unitary representation of the braid group on three
strands provides them: `S` and `B` are the two generators, `S` in its eigenbasis.

* `JonesRep.not_splits_of_card_le_three`: in size at most three, a unitary matrix every row of
  which has at least two nonzero entries is no direct sum for any splitting of the indices.
* `JonesRep.mem_of_card_le_three`: the resulting form of the theorem in size at most three.
* `JonesRep.exists_ne_apply_ne_zero_of_braid`: the hypothesis on the rows of `B` from the braid
  relation `S B S = B S B`, when no basis vector is an eigenvector of `B`.
-/

namespace JonesRep

open Matrix

variable {N : Type*} [Fintype N] [DecidableEq N] {L : Submodule ℝ (Matrix N N ℂ)}

/-- In a type with at most three elements, two distinct elements are all the elements, or all
but one. -/
theorem exists_third_of_card_le_three (hcard : Fintype.card N ≤ 3) {j k : N} (hjk : j ≠ k) :
    (∀ a, a = j ∨ a = k) ∨ ∃ l, l ≠ j ∧ l ≠ k ∧ ∀ a, a = j ∨ a = k ∨ a = l := by
  by_cases h : ∀ a, a = j ∨ a = k
  · exact Or.inl h
  · push Not at h
    obtain ⟨l, hlj, hlk⟩ := h
    refine Or.inr ⟨l, hlj, hlk, fun a => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨haj, hak, hal⟩ := hcon
    have hc : ({j, k, l, a} : Finset N).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using Ne.symm hal
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hlk, Ne.symm hak⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hjk, Ne.symm hlj, Ne.symm haj⟩
    have h4 := Finset.card_le_univ ({j, k, l, a} : Finset N)
    omega

/-- **No splitting in size at most three.** A unitary matrix of size at most three every row
of which has at least two nonzero entries is not a direct sum: there are no sets `T`, `T'` of
indices, `T` neither empty nor everything, such that the columns in `T` vanish outside the rows
in `T'` and the rows in `T'` vanish outside the columns in `T`. -/
theorem not_splits_of_card_le_three (hcard : Fintype.card N ≤ 3) {B : Matrix N N ℂ}
    (hB : Bᴴ * B = 1) (hrow : ∀ c a, ∃ a', a' ≠ a ∧ B c a' ≠ 0) (T T' : Finset N)
    (hT : T.Nonempty) (hT1 : T ≠ Finset.univ) (h1 : ∀ t ∈ T, ∀ r, r ∉ T' → B r t = 0)
    (h2 : ∀ r ∈ T', ∀ c, c ∉ T → B r c = 0) : False := by
  have hcolne : ∀ t, ∃ r, B r t ≠ 0 := by
    intro t
    by_contra hzero
    push Not at hzero
    have h := congrFun (congrFun hB t) t
    rw [Matrix.mul_apply, one_apply_eq] at h
    simp [hzero] at h
  -- a row in `T'` has two nonzero entries, both in `T`
  obtain ⟨t, ht⟩ := hT
  obtain ⟨r, hr⟩ := hcolne t
  have hrT' : r ∈ T' := by
    by_contra h
    exact hr (h1 t ht r h)
  obtain ⟨t₂, ht₂, hBt₂⟩ := hrow r t
  have ht₂T : t₂ ∈ T := by
    by_contra h
    exact hBt₂ (h2 r hrT' t₂ h)
  -- so `T` is all but one index `c`, and a row that meets the column `c` is supported there
  obtain ⟨c, hc⟩ : ∃ c, c ∉ T := by
    by_contra h
    push Not at h
    exact hT1 (Finset.eq_univ_iff_forall.2 h)
  have hall : ∀ x, x = t ∨ x = t₂ ∨ x = c := by
    rcases exists_third_of_card_le_three hcard (Ne.symm ht₂) with h | ⟨l, -, -, h⟩
    · rcases h c with h' | h'
      · exact absurd (h' ▸ ht) hc
      · exact absurd (h' ▸ ht₂T) hc
    · have hcl : c = l := by
        rcases h c with h' | h' | h'
        · exact absurd (h' ▸ ht) hc
        · exact absurd (h' ▸ ht₂T) hc
        · exact h'
      subst hcl
      exact h
  obtain ⟨r', hr'⟩ := hcolne c
  have hr'T' : r' ∉ T' := fun h => hr' (h2 r' h c hc)
  obtain ⟨a', ha', hBa'⟩ := hrow r' c
  rcases hall a' with rfl | rfl | rfl
  · exact hBa' (h1 _ ht r' hr'T')
  · exact hBa' (h1 _ ht₂T r' hr'T')
  · exact ha' rfl

/-- **Density seed in dimension at most three.** Let `L` be a real subspace of skew-Hermitian
matrices of size at most three that is closed under commutators, stable under conjugation by
the invertible diagonal matrix with entries `d` whose quotients `d j / d k`, `j ≠ k`, are
pairwise distinct and different from `1`, and stable under conjugation by a unitary matrix `B`
every row of which has at least two nonzero entries, and by its inverse. If `L` contains a
matrix that is not a scalar, then `L` contains every traceless skew-Hermitian matrix. -/
theorem mem_of_card_le_three (hcard : Fintype.card N ≤ 3) (hL : LieClosed L)
    (hskew : ∀ X ∈ L, Xᴴ = -X) {d : N → ℂ} (hd : ∀ a, d a ≠ 0)
    (hratio : ∀ a b j k, j ≠ k → d a * d k = d j * d b → a = j ∧ b = k)
    (hS : ∀ X ∈ L, diagonal d * X * diagonal (fun a => (d a)⁻¹) ∈ L) {B : Matrix N N ℂ}
    (hBu : Bᴴ * B = 1) (hB : ∀ X ∈ L, B * X * Bᴴ ∈ L) (hB' : ∀ X ∈ L, Bᴴ * X * B ∈ L)
    (hrow : ∀ c a, ∃ a', a' ≠ a ∧ B c a' ≠ 0) {X : Matrix N N ℂ} (hX : X ∈ L)
    (hXs : ∀ c : ℂ, X ≠ c • (1 : Matrix N N ℂ)) {W : Matrix N N ℂ} (hW : Wᴴ = -W)
    (htr : W.trace = 0) : W ∈ L :=
  mem_of_normalised hL hskew hd hratio hS hBu hB hB'
    (not_splits_of_card_le_three hcard hBu hrow) hX hXs hW htr

/-- **Rows of a braid partner.** Let `B` be unitary and let `S` be the diagonal matrix with
nonzero entries `s`, with the braid relation `S * B * S = B * S * B`. If no basis vector is an
eigenvector of `B`, that is, every column of `B` has a nonzero entry off the diagonal, then
every row of `B` has at least two nonzero entries. -/
theorem exists_ne_apply_ne_zero_of_braid {s : N → ℂ} (hs0 : ∀ a, s a ≠ 0) {B : Matrix N N ℂ}
    (hB : Bᴴ * B = 1) (hbraid : diagonal s * B * diagonal s = B * diagonal s * B)
    (hE : ∀ a, ∃ c, c ≠ a ∧ B c a ≠ 0) (c a : N) : ∃ a', a' ≠ a ∧ B c a' ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hB' : B * Bᴴ = 1 := mul_eq_one_comm.1 hB
  -- the row `c` vanishes outside the column `a`, so the column `a` vanishes outside the row `c`
  have hca : B c a ≠ 0 := by
    intro h0
    have h := congrFun (congrFun hB' c) c
    rw [Matrix.mul_apply, one_apply_eq, Finset.sum_eq_zero] at h
    · exact zero_ne_one h
    · intro e _
      by_cases he : e = a
      · rw [he, h0, zero_mul]
      · rw [hcon e he, zero_mul]
  have hcol : ∀ x, x ≠ c → B x a = 0 := by
    intro x hx
    have h := congrFun (congrFun hB' x) c
    rw [Matrix.mul_apply, one_apply_ne hx, Finset.sum_eq_single a] at h
    · rw [conjTranspose_apply] at h
      exact (mul_eq_zero.1 h).resolve_right (star_ne_zero.2 hca)
    · intro e _ he
      rw [conjTranspose_apply, hcon e he, star_zero, mul_zero]
    · simp
  by_cases hac : a = c
  · subst hac
    obtain ⟨x, hx, hBx⟩ := hE a
    exact hBx (hcol x hx)
  · -- the braid relation moves the defect to the column `c`
    obtain ⟨x, hx, hBx⟩ := hE c
    apply hBx
    have h := congrFun (congrFun hbraid x) a
    rw [mul_diagonal, diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single c] at h
    · rw [mul_diagonal, hcol x hx] at h
      have h' : B x c * s c * B c a = 0 := by
        rw [← h]
        ring
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_right hca)).resolve_right (hs0 c)
    · intro e _ he
      rw [hcol e he, mul_zero]
    · simp

end JonesRep
