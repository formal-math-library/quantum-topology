/-
The word of the crossing of two blocks of strands.
-/
import Canon.Lemmas.Links2.HeckeA.StandardBasis

/-!
# The word of the crossing of two blocks of strands

The permutation that moves the first `j` points, in their order, behind the last `n` points is the
product of `j * n` transpositions of neighbouring points: one point after the other, the last one
of the block first, moves across the `n` points.

* `Published3.Hecke.blockWord n j`: the word of this product.
* `Published3.Hecke.standardBasis_eq_blockWord`: the element of the permutation in the Hecke algebra
  is the product of the generators along the word.
-/

namespace Published3.Hecke

open HeckeAlgebraB Garside.Perm Published2.HeckeA

/-- The numbers of the neighbours that are exchanged when the first `j` points move, the last one
of them first, across the next `n` points. -/
def blockWord (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 => (List.range n).reverse ++ (blockWord n j).map (· + 1)

/-- The number of the transpositions. -/
theorem length_blockWord (n : ℕ) : ∀ j, (blockWord n j).length = j * n
  | 0 => (Nat.zero_mul n).symm
  | j + 1 => by
    rw [blockWord, List.length_append, List.length_reverse, List.length_range, List.length_map,
      length_blockWord n j, Nat.succ_mul, Nat.add_comm]

/-- The transpositions exchange neighbours among the first `n + j` points. -/
theorem lt_of_mem_blockWord (n : ℕ) : ∀ (j : ℕ), ∀ i ∈ blockWord n j, i + 1 < n + j
  | 0, i, h => absurd h List.not_mem_nil
  | j + 1, i, h => by
    rw [blockWord, List.mem_append, List.mem_reverse, List.mem_range, List.mem_map] at h
    rcases h with h | ⟨i, h, rfl⟩
    · omega
    · have := lt_of_mem_blockWord n j i h
      omega

/-- The permutation of the natural numbers that belongs to a word. -/
def natPerm (w : List ℕ) : Equiv.Perm ℕ :=
  (w.map fun i => Equiv.swap i (i + 1)).prod

/-- The first letter of a word acts last. -/
theorem natPerm_cons (i : ℕ) (w : List ℕ) (x : ℕ) :
    natPerm (i :: w) x =
      if natPerm w x = i then i + 1 else if natPerm w x = i + 1 then i else natPerm w x := by
  rw [natPerm, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rfl

/-- The first part of a word acts last. -/
theorem natPerm_append (v w : List ℕ) (x : ℕ) : natPerm (v ++ w) x = natPerm v (natPerm w x) := by
  rw [natPerm, List.map_append, List.prod_append, Equiv.Perm.mul_apply]
  rfl

/-- The point `0` moves across `n` points. -/
theorem natPerm_range (n x : ℕ) :
    natPerm (List.range n).reverse x = if x = 0 then n else if x ≤ n then x - 1 else x := by
  induction n with
  | zero =>
    change x = _
    split_ifs <;> omega
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      natPerm_cons, ih]
    split_ifs <;> omega

/-- A word moved up by one fixes `0` and acts on the other points as the word. -/
theorem natPerm_map_succ (w : List ℕ) (x : ℕ) :
    natPerm (w.map (· + 1)) x = if x = 0 then 0 else natPerm w (x - 1) + 1 := by
  induction w with
  | nil =>
    change x = if x = 0 then 0 else x - 1 + 1
    split_ifs <;> omega
  | cons i w ih =>
    rw [List.map_cons, natPerm_cons, ih, natPerm_cons]
    split_ifs <;> omega

/-- The first `j` points move behind the next `n` points. -/
theorem natPerm_blockWord (n : ℕ) : ∀ j x : ℕ,
    natPerm (blockWord n j) x = if x < j then x + n else if x < n + j then x - j else x
  | 0, x => by
    change x = _
    split_ifs <;> omega
  | j + 1, x => by
    rw [blockWord, natPerm_append, natPerm_map_succ, natPerm_blockWord n j]
    have h := natPerm_range n
    split_ifs <;> rw [h] <;> split_ifs <;> first | omega | contradiction

/-- The permutation of a word, as a permutation of natural numbers. -/
theorem wordPerm_val {m : ℕ} (w : List (Fin m)) (x : Fin (m + 1)) :
    (wordPerm w x : ℕ) = natPerm (w.map Fin.val) x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [wordPerm_cons, Equiv.Perm.mul_apply, adjSwap_val, List.map_cons, natPerm_cons, ih]

/-- A permutation that moves `j` points behind `n` points has `j * n` inversions. -/
theorem invCount_block {m n j : ℕ} (hm : m = n + j) (π : Equiv.Perm (Fin m))
    (hπ : ∀ x, (π x : ℕ) = if (x : ℕ) < j then x + n else x - j) : invCount π = j * n := by
  subst hm
  have h : inversions π = (Finset.univ : Finset (Fin j × Fin n)).image fun p =>
      ((⟨p.1, by omega⟩, ⟨p.2 + j, by omega⟩) : Fin (n + j) × Fin (n + j)) := by
    ext ⟨x, y⟩
    rw [mem_inversions, Fin.lt_def, Fin.lt_def, hπ, hπ, Finset.mem_image]
    dsimp only
    constructor
    · rintro ⟨h₁, h₂⟩
      have h₃ : (x : ℕ) < j ∧ j ≤ (y : ℕ) := by split_ifs at h₂ <;> omega
      have h₄ : (y : ℕ) - j < n := by have := y.isLt; omega
      exact ⟨(⟨x, h₃.1⟩, ⟨y - j, h₄⟩), Finset.mem_univ _,
        Prod.ext rfl (Fin.ext (Nat.sub_add_cancel h₃.2))⟩
    · rintro ⟨⟨p, q⟩, -, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      dsimp only
      split_ifs <;> omega
  rw [invCount, h, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  rintro ⟨p, q⟩ ⟨p', q'⟩ h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext (Nat.add_right_cancel h.2))

variable {R : Type*} [CommRing R] (a b : R)

/-- The generator with the number `i` of the Hecke algebra on `m` strands; `1` when there is no
generator with this number. -/
def gen (m i : ℕ) : HeckeAlgebraB R a b m :=
  if h : i < m - 1 then T a b ⟨i, h⟩ else 1

/-- The element of the permutation that moves the first `j` points behind the other `n` points is
the product of the generators along the word. -/
theorem standardBasis_eq_blockWord {m n j : ℕ} (hm : m = n + j) (π : Equiv.Perm (Fin m))
    (hπ : ∀ x, (π x : ℕ) = if (x : ℕ) < j then x + n else x - j) :
    standardBasis a b m π = ((blockWord n j).map (gen a b m)).prod := by
  cases m with
  | zero =>
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ j = 0 := by omega
    rw [Subsingleton.elim π 1, standardBasis_one]
    rfl
  | succ m =>
    have hlt : ∀ i ∈ blockWord n j, i < m := fun i hi => by
      have := lt_of_mem_blockWord n j i hi
      omega
    obtain ⟨w, hw⟩ : ∃ w : List (Fin m), w.map Fin.val = blockWord n j :=
      ⟨(blockWord n j).pmap Fin.mk hlt, by simp [List.map_pmap]⟩
    have hπw : wordPerm w = π := Equiv.ext fun x => Fin.ext <| by
      rw [wordPerm_val, hw, natPerm_blockWord, hπ, if_pos (c := (x : ℕ) < n + j) (hm ▸ x.isLt)]
    have hr : Garside.Perm.IsReduced w := by
      rw [Garside.Perm.IsReduced, hπw, invCount_block hm π hπ, ← length_blockWord n j, ← hw,
        List.length_map]
    rw [← hπw, standardBasis_apply a b (isReducedWord_wordPerm hr), ← hw, List.map_map]
    refine congrArg (fun f => (w.map f).prod) (funext fun i => ?_)
    rw [Function.comp_apply, gen, dif_pos (show (i : ℕ) < m + 1 - 1 from i.isLt)]

end Published3.Hecke
