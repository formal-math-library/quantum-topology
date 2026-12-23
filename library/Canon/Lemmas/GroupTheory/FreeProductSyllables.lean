/-
Syllables of conjugates of cyclically reduced elements of a free product.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.CoprodI

/-!
# Syllables of conjugates in a free product

Multiplication by a fixed element changes only boundedly many of the first letters of a reduced
word. So in a conjugate of a high power of a cyclically reduced word every letter of that word
still occurs, and a cyclically reduced word with a conjugate in the free product of subgroups
`K i` of the factors has all its letters in these subgroups.

## Main results

* `Monoid.CoprodI.Word.exists_drop_suffix_smul`: multiplication changes a bounded head.
* `Monoid.CoprodI.Word.exists_toList_eq_flatten_replicate`: the words of the powers.
* `Monoid.CoprodI.Word.mem_of_conj_mem_range`: the letters of a cyclically reduced word with a
  conjugate in the free product of subgroups lie in these subgroups.
-/

namespace Monoid.CoprodI.Word

section Monoids

variable {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] [DecidableEq ι]
  [∀ i, DecidableEq (M i)]

/-- A letter changes at most the first letter of a reduced word. -/
theorem tail_suffix_of_smul {i : ι} (m : M i) (w : Word M) :
    w.toList.tail <:+ (of m • w).toList := by
  have h₁ : w.toList.tail <:+ (equivPair i w).tail.toList := by
    conv_lhs => rw [← (equivPair i).symm_apply_apply w, equivPair_symm, rcons]
    split_ifs with h
    · exact List.tail_suffix _
    · simp [cons]
  refine h₁.trans ?_
  rw [of_smul_def, rcons]
  split_ifs with h
  · exact List.suffix_refl _
  · exact List.suffix_cons _ _

/-- Multiplication by a fixed element changes a bounded head of a reduced word. -/
theorem exists_drop_suffix_smul (x : CoprodI M) :
    ∃ n, ∀ w : Word M, w.toList.drop n <:+ (x • w).toList := by
  induction x using CoprodI.induction_left with
  | one => exact ⟨0, fun w => by simp⟩
  | mul m x ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun w => ?_⟩
    rw [mul_smul]
    refine (List.IsSuffix.trans ?_ (tail_suffix_of_smul m (x • w)))
    rw [← List.tail_drop]
    obtain ⟨t, ht⟩ := hn w
    rw [← ht]
    cases t with
    | nil => exact List.suffix_refl _
    | cons b t => exact (List.tail_suffix _).trans (List.suffix_append _ _)

/-- The reduced word of the product of a reduced word is that word. -/
theorem prod_smul_empty (w : Word M) : w.prod • (empty : Word M) = w :=
  equiv.apply_symm_apply w

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
/-- The powers of a cyclically reduced word are the repeated word. -/
theorem exists_toList_eq_flatten_replicate {w : Word M}
    (hw : ∀ a ∈ w.toList.getLast?, ∀ b ∈ w.toList.head?, a.1 ≠ b.1) (k : ℕ) :
    ∃ v : Word M, v.toList = (List.replicate k w.toList).flatten ∧ v.prod = w.prod ^ k := by
  rcases eq_or_ne w.toList [] with he | hne
  · exact ⟨empty, by simp [empty, he], by simp [prod, he, empty]⟩
  induction k with
  | zero => exact ⟨empty, by simp [empty], by simp⟩
  | succ k ih =>
    obtain ⟨v, hv, hvp⟩ := ih
    refine ⟨⟨w.toList ++ v.toList, ?_, ?_⟩, ?_, ?_⟩
    · exact fun x hx => (List.mem_append.1 hx).elim (w.ne_one x) (v.ne_one x)
    · refine List.isChain_append.2 ⟨w.chain_ne, v.chain_ne, fun a ha b hb => hw a ha b ?_⟩
      rw [hv] at hb
      cases k with
      | zero => simp at hb
      | succ k => simpa [List.replicate_succ, List.head?_append_of_ne_nil _ hne] using hb
    · simp [hv, List.replicate_succ]
    · rw [pow_succ', ← hvp]
      simp [prod]

end Monoids

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [DecidableEq ι]
  [∀ i, DecidableEq (G i)]

/-- The reduced word of an inverse is the reversed word of the inverses of the letters. -/
theorem toList_inv_smul_empty (x : CoprodI G) :
    (x⁻¹ • (empty : Word G)).toList =
      ((x • (empty : Word G)).toList.map fun l => ⟨l.1, l.2⁻¹⟩).reverse := by
  obtain ⟨w, rfl⟩ : ∃ w : Word G, w.prod = x := ⟨_, equiv.symm_apply_apply x⟩
  rw [prod_smul_empty]
  let v : Word G :=
    { toList := (w.toList.map fun l => ⟨l.1, l.2⁻¹⟩).reverse
      ne_one := by
        intro l hl
        obtain ⟨l', hl', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hl)
        exact inv_ne_one.2 (w.ne_one _ hl')
      chain_ne := by
        rw [List.isChain_reverse, List.isChain_map]
        exact w.chain_ne.imp fun a b h => h.symm }
  have hv : v.prod = w.prod⁻¹ := by
    simp only [prod, v, List.prod_inv_reverse, List.map_reverse, List.map_map]
    congr 2
  rw [← hv, prod_smul_empty]

/-- The letters of an element of the free product of subgroups lie in these subgroups. -/
theorem mem_of_mem_range_lift_subtype (K : ∀ i, Subgroup (G i)) {x : CoprodI G}
    (hx : x ∈ (lift fun i => of.comp (K i).subtype).range) :
    ∀ l ∈ (x • (empty : Word G)).toList, l.2 ∈ K l.1 := by
  obtain ⟨y, rfl⟩ := hx
  induction y using CoprodI.induction_left with
  | one => simp
  | @mul i m y ih =>
    rintro ⟨j, g⟩ hl
    rw [map_mul, mul_smul, lift_of, MonoidHom.comp_apply, mem_smul_iff] at hl
    rcases hl with ⟨-, hl⟩ | ⟨-, rfl, hl | ⟨m', hm', rfl⟩ | ⟨-, rfl⟩⟩
    · exact ih _ hl
    · exact ih _ (List.mem_of_mem_tail hl)
    · exact mul_mem m.2 (ih _ (List.mem_of_head? hm'))
    · exact m.2

/-- A cyclically reduced word with a conjugate in the free product of subgroups of the factors
has all its letters in these subgroups. -/
theorem mem_of_conj_mem_range (K : ∀ i, Subgroup (G i)) {w : Word G}
    (hw : ∀ a ∈ w.toList.getLast?, ∀ b ∈ w.toList.head?, a.1 ≠ b.1) (u : CoprodI G)
    (h : u * w.prod * u⁻¹ ∈ (lift fun i => of.comp (K i).subtype).range) :
    ∀ l ∈ w.toList, l.2 ∈ K l.1 := by
  intro l hl
  have hne : w.toList ≠ [] := List.ne_nil_of_mem hl
  obtain ⟨n, hn⟩ := exists_drop_suffix_smul u
  have hpow := exists_toList_eq_flatten_replicate hw
  obtain ⟨a, ha, hap⟩ := hpow n
  have hlen : n ≤ a.toList.length := by
    rw [ha, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    exact Nat.le_mul_of_pos_right n (List.length_pos_iff.2 hne)
  obtain ⟨v, hv, hvp⟩ := hpow (n + (1 + n))
  have hv' : v.toList = a.toList ++ (w.toList ++ a.toList) := by
    simp [hv, ha, List.replicate_add, List.flatten_append]
  -- the letters of `w` after the first `n` of `w ^ N * u⁻¹`
  have hpre : a.toList ++ w.toList <+: ((v.prod * u⁻¹) • (empty : Word G)).toList := by
    have h₁ := hn (v.prod⁻¹ • (empty : Word G))
    rw [← mul_smul, ← inv_inv (u * v.prod⁻¹), mul_inv_rev, inv_inv,
      toList_inv_smul_empty (v.prod * u⁻¹), toList_inv_smul_empty v.prod, prod_smul_empty, hv',
      List.map_append, List.reverse_append, List.map_append, List.reverse_append,
      List.append_assoc, List.drop_append_of_le_length (by simpa using hlen)] at h₁
    have h₂ := (List.suffix_append _ _).trans h₁
    rw [← List.reverse_append, ← List.map_append, List.reverse_suffix] at h₂
    simpa [List.map_map, Function.comp_def] using h₂.map fun l => (⟨l.1, l.2⁻¹⟩ : Σ i, G i)
  obtain ⟨q, hq⟩ := hpre
  have h₃ : l ∈ ((u * (v.prod * u⁻¹)) • (empty : Word G)).toList := by
    rw [mul_smul]
    refine (hn _).subset ?_
    rw [← hq, List.append_assoc, List.drop_append_of_le_length hlen]
    simp [hl]
  refine mem_of_mem_range_lift_subtype K ?_ l h₃
  rw [← mul_assoc, hvp, ← conj_pow]
  exact pow_mem h _

end Monoid.CoprodI.Word
