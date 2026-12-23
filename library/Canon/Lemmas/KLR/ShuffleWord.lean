import Canon.Lemmas.KLR.BasisGraded
import Canon.Lemmas.KLR.Concat

/-!
# Markings of a sequence and their shuffles

A marking `s : Fin m → Bool` of `m` positions has a shuffle permutation
`KLRAlgebra.shufflePerm s`, which moves the positions marked `true` to the left and those marked
`false` to the right and keeps the order within each kind. Its inversions are the pairs `a < b`
with `a` marked `false` and `b` marked `true` (`KLRAlgebra.mem_inversions_shufflePerm`), and
`KLRAlgebra.shuffleWord s` is a reduced word of it.

Every permutation `v` of the positions is, for each `p ≤ m`, in exactly one way the product
`u * shufflePerm s` of a permutation `u` of the two blocks `{a | a < p}`, `{a | p ≤ a}`
(`KLRAlgebra.IsBlockPerm p u`) and the shuffle of a marking with `p` positions marked `true`
(`KLRAlgebra.eq_blockPart_mul_shufflePerm`, `KLRAlgebra.mul_shufflePerm_injective`), and the
inversions add up (`KLRAlgebra.invCount_mul_shufflePerm`).

For a sequence `i` of content `ν' + ν''`, the markings whose letters marked `true` have content
`ν'` (`KLRAlgebra.Seq.IsMarking`) are those for which the shuffled sequence is the
concatenation of a sequence of content `ν'` and a sequence of content `ν''`, the subsequences
`KLRAlgebra.Seq.markedLeft`, `KLRAlgebra.Seq.markedRight` of the letters marked `true` and
`false` (`KLRAlgebra.Seq.markedLeft_append_markedRight`).
-/

universe u v

open Finset

open Garside.Perm (invCount inversions mem_inversions)

namespace KLRAlgebra

variable {I : Type u}

section Marking

variable {m : ℕ}

/-- The number of positions that a marking marks `true`. -/
def markCount (s : Fin m → Bool) : ℕ := (univ.filter fun a => s a = true).card

/-- The number of positions marked `true` and the number of positions marked `false` by a marking of
`m` positions add up to `m`. -/
theorem markCount_add_card_false (s : Fin m → Bool) :
    markCount s + (univ.filter fun a => s a = false).card = m := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun a => s a = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Fewer positions before `a` carry the mark of `a` than positions in all. -/
private theorem card_filter_lt_lt_card {s : Fin m → Bool} {b : Bool} {a : Fin m} (h : s a = b) :
    (univ.filter fun c => c < a ∧ s c = b).card < (univ.filter fun c => s c = b).card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c hc => ?_).2 ⟨a, ?_, ?_⟩)
  · rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.2⟩
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ a, h⟩
  · rw [Finset.mem_filter]
    exact fun hc => lt_irrefl a hc.2.1

/-- Of two positions with the same mark, the later one has more positions of this mark before
it. -/
private theorem card_filter_lt_lt_card_filter_lt {s : Fin m → Bool} {b : Bool} {a a' : Fin m}
    (haa' : a < a') (h : s a = b) :
    (univ.filter fun c => c < a ∧ s c = b).card < (univ.filter fun c => c < a' ∧ s c = b).card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c hc => ?_).2 ⟨a, ?_, ?_⟩)
  · rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.1.trans haa', hc.2.2⟩
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ a, haa', h⟩
  · rw [Finset.mem_filter]
    exact fun hc => lt_irrefl a hc.2.1

/-- The place of the position `a` after the shuffle of the marking `s`. -/
private def shuffleVal (s : Fin m → Bool) (a : Fin m) : ℕ :=
  if s a = true then (univ.filter fun b => b < a ∧ s b = true).card
  else markCount s + (univ.filter fun b => b < a ∧ s b = false).card

/-- The shuffle puts a position marked `true` at one of the first `markCount s` places. -/
private theorem shuffleVal_lt_markCount {s : Fin m → Bool} {a : Fin m} (h : s a = true) :
    shuffleVal s a < markCount s := by
  rw [shuffleVal, if_pos h]
  exact card_filter_lt_lt_card h

/-- The shuffle puts a position marked `false` after the first `markCount s` places. -/
private theorem markCount_le_shuffleVal {s : Fin m → Bool} {a : Fin m} (h : s a = false) :
    markCount s ≤ shuffleVal s a := by
  rw [shuffleVal, if_neg (by rw [h]; exact Bool.false_ne_true)]
  exact Nat.le_add_right _ _

/-- The place of a position after the shuffle of a marking of `m` positions is less than `m`. -/
private theorem shuffleVal_lt (s : Fin m → Bool) (a : Fin m) : shuffleVal s a < m := by
  cases h : s a
  · rw [shuffleVal, if_neg (by rw [h]; exact Bool.false_ne_true)]
    have h1 := card_filter_lt_lt_card h
    have h2 := markCount_add_card_false s
    omega
  · have h1 := shuffleVal_lt_markCount h
    have h2 := markCount_add_card_false s
    omega

/-- Of two positions with the same mark, the shuffle puts the earlier one before the later one. -/
private theorem shuffleVal_lt_shuffleVal {s : Fin m → Bool} {a b : Fin m} (hab : a < b)
    (h : s a = s b) : shuffleVal s a < shuffleVal s b := by
  cases hb : s b
  · rw [hb] at h
    rw [shuffleVal, shuffleVal, if_neg (by rw [h]; exact Bool.false_ne_true),
      if_neg (by rw [hb]; exact Bool.false_ne_true)]
    exact Nat.add_lt_add_left (card_filter_lt_lt_card_filter_lt hab h) _
  · rw [hb] at h
    rw [shuffleVal, shuffleVal, if_pos h, if_pos hb]
    exact card_filter_lt_lt_card_filter_lt hab h

/-- The shuffle of a marking puts distinct positions at distinct places. -/
private theorem shuffleVal_injective (s : Fin m → Bool) : Function.Injective (shuffleVal s) := by
  have key : ∀ a b : Fin m, a < b → shuffleVal s a ≠ shuffleVal s b := by
    intro a b hab heq
    by_cases h : s a = s b
    · exact (shuffleVal_lt_shuffleVal hab h).ne heq
    · cases ha : s a
      · have hb : s b = true := by
          cases hb : s b
          · exact absurd (ha.trans hb.symm) h
          · rfl
        have h1 := markCount_le_shuffleVal ha
        have h2 := shuffleVal_lt_markCount hb
        omega
      · have hb : s b = false := by
          cases hb : s b
          · rfl
          · exact absurd (ha.trans hb.symm) h
        have h1 := shuffleVal_lt_markCount ha
        have h2 := markCount_le_shuffleVal hb
        omega
  intro a b heq
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd heq (key a b hab)
  · exact hab
  · exact absurd heq.symm (key b a hab)

/-- The shuffle permutation of a marking `s` of `m` positions: it takes the positions marked
`true` to the first `markCount s` positions and the positions marked `false` to the last ones,
keeping the order of the positions of each kind. -/
noncomputable def shufflePerm (s : Fin m → Bool) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun a => ⟨shuffleVal s a, shuffleVal_lt s a⟩)
    (Finite.injective_iff_bijective.1 fun _ _ h =>
      shuffleVal_injective s (congrArg Fin.val h))

/-- The positions marked `true` are those that the shuffle takes to the first block. -/
theorem shufflePerm_lt_iff (s : Fin m → Bool) (a : Fin m) :
    (shufflePerm s a).1 < markCount s ↔ s a = true := by
  change shuffleVal s a < markCount s ↔ _
  cases h : s a
  · have h1 := markCount_le_shuffleVal h
    exact ⟨fun h2 => absurd h2 (not_lt.2 h1), fun h2 => absurd h2 Bool.false_ne_true⟩
  · exact ⟨fun _ => rfl, fun _ => shuffleVal_lt_markCount h⟩

/-- The shuffle keeps the order of two positions with the same mark. -/
theorem shufflePerm_lt_shufflePerm {s : Fin m → Bool} {a b : Fin m} (hab : a < b)
    (h : s a = s b) : shufflePerm s a < shufflePerm s b :=
  shuffleVal_lt_shuffleVal hab h

/-- The positions that the inverse of the shuffle takes to positions marked `true` are those of
the first block. -/
theorem shufflePerm_symm_eq_true_iff (s : Fin m → Bool) (x : Fin m) :
    s ((shufflePerm s).symm x) = true ↔ x.1 < markCount s := by
  rw [← shufflePerm_lt_iff, Equiv.apply_symm_apply]

/-- The inverse of the shuffle keeps the order of two positions of the same block. -/
theorem shufflePerm_symm_lt_symm {s : Fin m → Bool} {x y : Fin m} (hxy : x < y)
    (h : x.1 < markCount s ↔ y.1 < markCount s) :
    (shufflePerm s).symm x < (shufflePerm s).symm y := by
  have hs : s ((shufflePerm s).symm x) = s ((shufflePerm s).symm y) := by
    rw [Bool.eq_iff_iff, shufflePerm_symm_eq_true_iff, shufflePerm_symm_eq_true_iff]
    exact h
  rcases lt_trichotomy ((shufflePerm s).symm x) ((shufflePerm s).symm y) with h1 | h1 | h1
  · exact h1
  · exact absurd ((shufflePerm s).symm.injective h1) hxy.ne
  · have h2 := shufflePerm_lt_shufflePerm h1 hs.symm
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    exact absurd h2 (lt_asymm hxy)

/-- The inversions of the shuffle of a marking are the pairs `a < b` with `a` marked `false`
and `b` marked `true`. -/
theorem mem_inversions_shufflePerm {s : Fin m → Bool} {p : Fin m × Fin m} :
    p ∈ inversions (shufflePerm s) ↔ p.1 < p.2 ∧ s p.1 = false ∧ s p.2 = true := by
  rw [mem_inversions]
  refine and_congr_right fun hlt => ?_
  by_cases h : s p.1 = s p.2
  · refine ⟨fun h1 => absurd (shufflePerm_lt_shufflePerm hlt h) (lt_asymm h1), fun h1 => ?_⟩
    rw [h1.1, h1.2] at h
    exact absurd h Bool.false_ne_true
  · cases h1 : s p.1
    · have h2 : s p.2 = true := by
        cases h2 : s p.2
        · exact absurd (h1.trans h2.symm) h
        · rfl
      refine ⟨fun _ => ⟨rfl, h2⟩, fun _ => ?_⟩
      have h3 := (shufflePerm_lt_iff s p.2).2 h2
      have h4 : ¬ (shufflePerm s p.1).1 < markCount s := fun h5 => by
        rw [shufflePerm_lt_iff, h1] at h5
        exact Bool.false_ne_true h5
      rw [Fin.lt_def]
      omega
    · refine ⟨fun h2 => ?_, fun h2 => absurd h2.1 (by simp)⟩
      have h3 := (shufflePerm_lt_iff s p.1).2 h1
      have h4 : ¬ (shufflePerm s p.2).1 < markCount s := fun h5 => by
        rw [shufflePerm_lt_iff] at h5
        exact h (h1.trans h5.symm)
      rw [Fin.lt_def] at h2
      omega

/-- The exponent of the shuffle of a marking: the sum of `c (i a) (i b)` over the pairs of
positions `a < b` with `a` marked `false` and `b` marked `true`. -/
theorem invPairing_shufflePerm (c : I → I → ℤ) (i : Fin m → I) (s : Fin m → Bool) :
    invPairing c i (shufflePerm s) =
      ∑ a : Fin m, ∑ b : Fin m,
        if a < b ∧ s a = false ∧ s b = true then c (i a) (i b) else 0 := by
  rw [invPairing]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h := mem_inversions_shufflePerm (s := s) (p := (a, b))
  rw [mem_inversions] at h
  exact if_congr h rfl rfl

/-- The positions marked `true`, in increasing order, are the positions that the shuffle takes
to the first block, in the order of their places there. The first block is given by a map `e`
from `Fin n`, `n = markCount s`, that keeps the numbers. -/
theorem ofFn_shufflePerm_symm_of_true {s : Fin m → Bool} {n : ℕ} (hn : n = markCount s)
    (e : Fin n → Fin m) (he : ∀ a, (e a).1 = a.1) :
    List.ofFn (fun a => (shufflePerm s).symm (e a)) =
      (List.finRange m).filter fun a => s a == true := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_
    ((List.sortedLT_finRange _).pairwise.filter _) fun x => ?_
  · rw [List.pairwise_ofFn]
    intro a b hab
    refine shufflePerm_symm_lt_symm (by rw [Fin.lt_def, he, he]; exact hab) ?_
    rw [he, he, ← hn]
    exact ⟨fun _ => b.2, fun _ => a.2⟩
  · rw [List.mem_filter, List.mem_ofFn', beq_iff_eq, ← shufflePerm_lt_iff, ← hn]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨List.mem_finRange _, ?_⟩
      change (shufflePerm s ((shufflePerm s).symm (e a))).1 < _
      rw [Equiv.apply_symm_apply, he]
      exact a.2
    · rintro ⟨-, hx⟩
      exact ⟨⟨_, hx⟩, by
        change (shufflePerm s).symm (e ⟨_, hx⟩) = x
        rw [Equiv.symm_apply_eq]
        exact Fin.ext (he _)⟩

/-- The positions marked `false`, in increasing order, are the positions that the shuffle takes
to the second block, in the order of their places there. The second block is given by a map
`e` from `Fin n`, `markCount s + n = m`, that adds `markCount s` to the numbers. -/
theorem ofFn_shufflePerm_symm_of_false {s : Fin m → Bool} {n : ℕ} (hn : markCount s + n = m)
    (e : Fin n → Fin m) (he : ∀ b, (e b).1 = markCount s + b.1) :
    List.ofFn (fun b => (shufflePerm s).symm (e b)) =
      (List.finRange m).filter fun a => s a == false := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_
    ((List.sortedLT_finRange _).pairwise.filter _) fun x => ?_
  · rw [List.pairwise_ofFn]
    intro a b hab
    refine shufflePerm_symm_lt_symm (by rw [Fin.lt_def, he, he]; omega) ?_
    rw [he, he]
    constructor <;> intro h2 <;> omega
  · rw [List.mem_filter, List.mem_ofFn', beq_iff_eq, ← Bool.not_eq_true, ← shufflePerm_lt_iff]
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨List.mem_finRange _, ?_⟩
      change ¬ (shufflePerm s ((shufflePerm s).symm (e b))).1 < _
      rw [Equiv.apply_symm_apply, he]
      omega
    · rintro ⟨-, hx⟩
      have h2 := (shufflePerm s x).2
      exact ⟨⟨(shufflePerm s x).1 - markCount s, by omega⟩, by
        change (shufflePerm s).symm (e ⟨_, _⟩) = x
        rw [Equiv.symm_apply_eq]
        exact Fin.ext (by rw [he]; simp only; omega)⟩

/-- The reduced word of the shuffle of a marking, among the words of the spanning set. -/
noncomputable def shuffleWord (s : Fin m → Bool) : List ℕ := permWord (shufflePerm s)

/-- The permutation of the word `shuffleWord s` is the shuffle permutation `shufflePerm s`. -/
@[simp]
theorem wordPerm_shuffleWord (s : Fin m → Bool) : wordPerm m (shuffleWord s) = shufflePerm s :=
  wordPerm_permWord _

/-- Every letter `a` of the word of the shuffle of a marking of `m` positions satisfies `a + 1 < m`.
-/
theorem lt_of_mem_shuffleWord (s : Fin m → Bool) : ∀ a ∈ shuffleWord s, a + 1 < m :=
  lt_of_mem_permWord _

/-- The word of a shuffle is reduced. -/
theorem invCount_wordPerm_shuffleWord (s : Fin m → Bool) :
    invCount (wordPerm m (shuffleWord s)) = (shuffleWord s).length := by
  rw [wordPerm_shuffleWord, shuffleWord, length_permWord]

/-- A permutation of `m` positions is a permutation of the two blocks `{a | a < p}` and
`{a | p ≤ a}` when it takes each of them to itself. -/
def IsBlockPerm (p : ℕ) (u : Equiv.Perm (Fin m)) : Prop := ∀ a : Fin m, (u a).1 < p ↔ a.1 < p

/-- The identity is a permutation of the two blocks. -/
theorem IsBlockPerm.one (p : ℕ) : IsBlockPerm p (1 : Equiv.Perm (Fin m)) := fun _ => Iff.rfl

/-- The product of two permutations of the two blocks is a permutation of the two blocks. -/
theorem IsBlockPerm.mul {p : ℕ} {u u' : Equiv.Perm (Fin m)} (h : IsBlockPerm p u)
    (h' : IsBlockPerm p u') : IsBlockPerm p (u * u') := fun a => (h (u' a)).trans (h' a)

/-- The transposition of the neighbouring positions `a`, `a + 1` is a permutation of the blocks
unless `a` is the last position of the first block. -/
theorem isBlockPerm_adjSwap {p a : ℕ} (h : a + 1 ≠ p) : IsBlockPerm p (adjSwap m a) := by
  intro x
  unfold adjSwap
  split_ifs with h1
  · rw [Equiv.swap_apply_def]
    split_ifs with h2 h3
    · rw [h2]
      simp only
      omega
    · rw [h3]
      simp only
      omega
    · exact Iff.rfl
  · exact Iff.rfl

/-- The permutation of a word without the crossing of the last strand of the first block and
the first strand of the second block is a permutation of the blocks. -/
theorem isBlockPerm_wordPerm {p : ℕ} {l : List ℕ} (h : ∀ a ∈ l, a + 1 ≠ p) :
    IsBlockPerm p (wordPerm m l) := by
  induction l with
  | nil => exact IsBlockPerm.one p
  | cons a l ih =>
    rw [wordPerm_cons]
    exact (isBlockPerm_adjSwap (h a List.mem_cons_self)).mul
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- The two positions of an inversion of a permutation of the blocks lie in the same block. -/
private theorem IsBlockPerm.lt_iff_of_mem_inversions {p : ℕ} {u : Equiv.Perm (Fin m)}
    (hu : IsBlockPerm p u) {q : Fin m × Fin m} (hq : q ∈ inversions u) :
    q.1.1 < p ↔ q.2.1 < p := by
  rw [mem_inversions, Fin.lt_def, Fin.lt_def] at hq
  have h1 := hu q.1
  have h2 := hu q.2
  constructor
  · intro h
    by_contra hcon
    have h3 := h1.2 h
    have h4 : ¬ (u q.2).1 < p := fun h5 => hcon (h2.1 h5)
    omega
  · intro h
    omega

/-- The inversions of a permutation of the blocks and of a shuffle add up. -/
theorem invCount_mul_shufflePerm {s : Fin m → Bool} {u : Equiv.Perm (Fin m)}
    (hu : IsBlockPerm (markCount s) u) :
    invCount (u * shufflePerm s) = invCount u + invCount (shufflePerm s) := by
  classical
  set σ := shufflePerm s with hσ
  have hset : inversions (u * σ) =
      (inversions u).image (fun q : Fin m × Fin m => (σ.symm q.1, σ.symm q.2)) ∪
        inversions σ := by
    ext ⟨a, b⟩
    rw [Finset.mem_union, Finset.mem_image, mem_inversions, mem_inversions_shufflePerm]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    constructor
    · rintro ⟨hab, hlt⟩
      by_cases h : s a = s b
      · refine Or.inl ⟨(σ a, σ b), ?_, ?_⟩
        · rw [mem_inversions]
          exact ⟨shufflePerm_lt_shufflePerm hab h, hlt⟩
        · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      · refine Or.inr ⟨hab, ?_⟩
        cases ha : s a
        · refine ⟨rfl, ?_⟩
          cases hb : s b
          · exact absurd (ha.trans hb.symm) h
          · rfl
        · exfalso
          have hb : ¬ s b = true := fun hb => h (ha.trans hb.symm)
          have h1 := (hu (σ a)).2 ((shufflePerm_lt_iff s a).2 ha)
          have h2 : ¬ (u (σ b)).1 < markCount s := fun h3 =>
            hb ((shufflePerm_lt_iff s b).1 ((hu (σ b)).1 h3))
          rw [Fin.lt_def] at hlt
          omega
    · rintro (⟨q, hq, hqe⟩ | ⟨hab, ha, hb⟩)
      · rw [Prod.mk.injEq] at hqe
        obtain ⟨rfl, rfl⟩ := hqe
        have hq' := hq
        rw [mem_inversions] at hq'
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact ⟨shufflePerm_symm_lt_symm hq'.1 (hu.lt_iff_of_mem_inversions hq), hq'.2⟩
      · refine ⟨hab, ?_⟩
        have h1 := (hu (σ b)).2 ((shufflePerm_lt_iff s b).2 hb)
        have h2 : ¬ (u (σ a)).1 < markCount s := fun h3 => by
          have h4 := (shufflePerm_lt_iff s a).1 ((hu (σ a)).1 h3)
          rw [ha] at h4
          exact Bool.false_ne_true h4
        rw [Fin.lt_def]
        omega
  have hdisj : Disjoint
      ((inversions u).image (fun q : Fin m × Fin m => (σ.symm q.1, σ.symm q.2)))
      (inversions σ) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    rw [Finset.mem_image] at h1
    obtain ⟨q, hq, hqe⟩ := h1
    rw [Prod.mk.injEq] at hqe
    obtain ⟨rfl, rfl⟩ := hqe
    rw [mem_inversions_shufflePerm] at h2
    have h3 := hu.lt_iff_of_mem_inversions hq
    rw [← shufflePerm_symm_eq_true_iff, ← shufflePerm_symm_eq_true_iff, h2.2.1, h2.2.2] at h3
    exact Bool.false_ne_true (h3.2 rfl)
  have hinj : Function.Injective (fun q : Fin m × Fin m => (σ.symm q.1, σ.symm q.2)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    rw [Prod.mk.injEq] at h
    rw [Prod.mk.injEq]
    exact ⟨σ.symm.injective h.1, σ.symm.injective h.2⟩
  rw [invCount, hset, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
    invCount, invCount]

/-- A reduced word of a permutation of the blocks followed by the word of a shuffle is
reduced. -/
theorem invCount_wordPerm_append_shuffleWord {s : Fin m → Bool} {l : List ℕ}
    (hl : ∀ a ∈ l, a + 1 ≠ markCount s) (hred : invCount (wordPerm m l) = l.length) :
    invCount (wordPerm m (l ++ shuffleWord s)) = (l ++ shuffleWord s).length := by
  rw [wordPerm_append, wordPerm_shuffleWord, invCount_mul_shufflePerm (isBlockPerm_wordPerm hl),
    hred, List.length_append, shuffleWord, length_permWord]

/-- The marking of a permutation `v` for the first `p` positions: the positions that `v` takes
to the first `p` positions are marked `true`. -/
def markOf (p : ℕ) (v : Equiv.Perm (Fin m)) (a : Fin m) : Bool := decide ((v a).1 < p)

/-- The marking `markOf p v` marks a position `true` exactly when `v` takes it to one of the first
`p` positions. -/
theorem markOf_eq_true_iff {p : ℕ} {v : Equiv.Perm (Fin m)} {a : Fin m} :
    markOf p v a = true ↔ (v a).1 < p := by
  rw [markOf, decide_eq_true_iff]

/-- For `p ≤ m`, the marking `markOf p v` of a permutation `v` of `m` positions marks exactly `p`
positions `true`. -/
theorem markCount_markOf {p : ℕ} (hp : p ≤ m) (v : Equiv.Perm (Fin m)) :
    markCount (markOf p v) = p := by
  have h1 : (univ.filter fun a => markOf p v a = true) =
      (univ.filter fun x : Fin m => x.1 < p).map v.symm.toEmbedding := by
    ext a
    rw [Finset.mem_filter, Finset.mem_map, markOf_eq_true_iff]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨v a, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, v.symm_apply_apply a⟩
    · rintro ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
      exact hx.2
  rw [markCount, h1, Finset.card_map, Fin.card_filter_val_lt, min_eq_right hp]

/-- The marking of the product of a permutation of the blocks and a shuffle is the marking of
the shuffle. -/
theorem markOf_mul_shufflePerm {s : Fin m → Bool} {u : Equiv.Perm (Fin m)}
    (hu : IsBlockPerm (markCount s) u) : markOf (markCount s) (u * shufflePerm s) = s := by
  funext a
  rw [Bool.eq_iff_iff, markOf_eq_true_iff, Equiv.Perm.mul_apply, hu, shufflePerm_lt_iff]

/-- The permutation of the blocks in a permutation `v`: `v` after the inverse of the shuffle of
its marking. -/
noncomputable def blockPart (p : ℕ) (v : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  v * (shufflePerm (markOf p v))⁻¹

/-- Every permutation is a permutation of the blocks after the shuffle of its marking. -/
theorem eq_blockPart_mul_shufflePerm (p : ℕ) (v : Equiv.Perm (Fin m)) :
    v = blockPart p v * shufflePerm (markOf p v) := by
  rw [blockPart, inv_mul_cancel_right]

/-- For `p ≤ m`, the permutation `blockPart p v` is a permutation of the two blocks `{a | a < p}`
and `{a | p ≤ a}`. -/
theorem isBlockPerm_blockPart {p : ℕ} (hp : p ≤ m) (v : Equiv.Perm (Fin m)) :
    IsBlockPerm p (blockPart p v) := by
  intro x
  rw [blockPart, Equiv.Perm.mul_apply, ← markOf_eq_true_iff]
  have h := shufflePerm_symm_eq_true_iff (markOf p v) x
  rw [markCount_markOf hp] at h
  exact h

/-- A permutation is in at most one way a permutation of the blocks after the shuffle of a
marking with `p` positions marked `true`. -/
theorem mul_shufflePerm_injective {p : ℕ} {s s' : Fin m → Bool} {u u' : Equiv.Perm (Fin m)}
    (hs : markCount s = p) (hs' : markCount s' = p) (hu : IsBlockPerm p u)
    (hu' : IsBlockPerm p u') (h : u * shufflePerm s = u' * shufflePerm s') :
    u = u' ∧ s = s' := by
  subst hs
  have h1 : s = s' := by
    rw [← markOf_mul_shufflePerm hu, h]
    rw [← hs'] at hu' ⊢
    exact markOf_mul_shufflePerm hu'
  subst h1
  exact ⟨mul_right_cancel h, rfl⟩

end Marking

section Seq

variable {ν' ν'' : Multiset I}

/-- The letters of `i` at the positions that the permutation `w` takes to the first block. -/
private theorem map_filter_lt (i : Fin (Multiset.card (ν' + ν'')) → I)
    (w : Equiv.Perm (Fin (Multiset.card (ν' + ν'')))) :
    (univ.filter fun a => (w a).1 < Multiset.card ν').val.map i =
      (univ : Finset (Fin (Multiset.card ν'))).val.map
        fun a => i (w.symm (posLeft ν' ν'' a)) := by
  have h1 : (univ.filter fun a => (w a).1 < Multiset.card ν') =
      (univ : Finset (Fin (Multiset.card ν'))).map
        ⟨fun a => w.symm (posLeft ν' ν'' a), fun a b h =>
          posLeft_injective (w.symm.injective h)⟩ := by
    ext a
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨⟨(w a).1, h⟩, Finset.mem_univ _, by
        change w.symm (posLeft ν' ν'' ⟨(w a).1, h⟩) = a
        rw [Equiv.symm_apply_eq]
        exact Fin.ext rfl⟩
    · rintro ⟨x, -, rfl⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      change (w (w.symm (posLeft ν' ν'' x))).1 < _
      rw [Equiv.apply_symm_apply, posLeft_val]
      exact x.2
  rw [h1, Finset.map_val, Multiset.map_map]
  rfl

/-- The letters of `i` at the positions that the permutation `w` takes to the second block. -/
private theorem map_filter_not_lt (i : Fin (Multiset.card (ν' + ν'')) → I)
    (w : Equiv.Perm (Fin (Multiset.card (ν' + ν'')))) :
    (univ.filter fun a => ¬ (w a).1 < Multiset.card ν').val.map i =
      (univ : Finset (Fin (Multiset.card ν''))).val.map
        fun b => i (w.symm (posRight ν' ν'' b)) := by
  have h1 : (univ.filter fun a => ¬ (w a).1 < Multiset.card ν') =
      (univ : Finset (Fin (Multiset.card ν''))).map
        ⟨fun b => w.symm (posRight ν' ν'' b), fun a b h =>
          posRight_injective (w.symm.injective h)⟩ := by
    ext a
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, h⟩
      have h2 : (w a).1 < Multiset.card ν' + Multiset.card ν'' :=
        (Multiset.card_add ν' ν'') ▸ (w a).2
      exact ⟨⟨(w a).1 - Multiset.card ν', by omega⟩, Finset.mem_univ _, by
        change w.symm (posRight ν' ν'' ⟨(w a).1 - Multiset.card ν', _⟩) = a
        rw [Equiv.symm_apply_eq]
        exact Fin.ext (by simp only [posRight_val]; omega)⟩
    · rintro ⟨x, -, rfl⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      change ¬ (w (w.symm (posRight ν' ν'' x))).1 < _
      rw [Equiv.apply_symm_apply, posRight_val]
      omega
  rw [h1, Finset.map_val, Multiset.map_map]
  rfl

/-- A marking `s` of the positions of a sequence `i` of content `ν' + ν''` is a marking for
`(ν', ν'')` when the letters of `i` at the positions marked `true` have content `ν'`; those at
the positions marked `false` then have content `ν''`. -/
def Seq.IsMarking (i : Seq (ν' + ν'')) (s : Fin (Multiset.card (ν' + ν'')) → Bool) : Prop :=
  (univ.filter fun a => s a = true).val.map i = ν'

/-- A marking for `(ν', ν'')` marks as many positions `true` as `ν'` has elements. -/
theorem Seq.IsMarking.markCount_eq {i : Seq (ν' + ν'')}
    {s : Fin (Multiset.card (ν' + ν'')) → Bool} (h : i.IsMarking s) :
    markCount s = Multiset.card ν' := by
  have h1 := congrArg Multiset.card h
  rw [Multiset.card_map] at h1
  exact h1

/-- The letters at the positions marked `false` by a marking for `(ν', ν'')` have content
`ν''`. -/
theorem Seq.IsMarking.map_filter_false {i : Seq (ν' + ν'')}
    {s : Fin (Multiset.card (ν' + ν'')) → Bool} (h : i.IsMarking s) :
    (univ.filter fun a => s a = false).val.map i = ν'' := by
  have h1 : (univ.filter fun a => s a = true).val.map i +
      (univ.filter fun a => s a = false).val.map i = ν' + ν'' := by
    rw [← Multiset.map_add, Finset.filter_val, Finset.filter_val]
    have h2 := Multiset.filter_add_not (fun a => s a = true)
      (univ : Finset (Fin (Multiset.card (ν' + ν'')))).val
    simp only [Bool.not_eq_true] at h2
    rw [h2]
    exact i.2
  rw [h] at h1
  exact add_left_cancel h1

/-- The sequence of the letters of `i` at the positions marked `true`, for a marking for
`(ν', ν'')`. -/
noncomputable def Seq.markedLeft (i : Seq (ν' + ν''))
    (s : Fin (Multiset.card (ν' + ν'')) → Bool) (h : i.IsMarking s) : Seq ν' :=
  ⟨fun a => i ((shufflePerm s).symm (posLeft ν' ν'' a)), by
    rw [← map_filter_lt i.1 (shufflePerm s)]
    refine Eq.trans ?_ h
    congr 2
    ext a
    rw [Finset.mem_filter, Finset.mem_filter, ← h.markCount_eq, shufflePerm_lt_iff]⟩

/-- The sequence of the letters of `i` at the positions marked `false`, for a marking for
`(ν', ν'')`. -/
noncomputable def Seq.markedRight (i : Seq (ν' + ν''))
    (s : Fin (Multiset.card (ν' + ν'')) → Bool) (h : i.IsMarking s) : Seq ν'' :=
  ⟨fun b => i ((shufflePerm s).symm (posRight ν' ν'' b)), by
    rw [← map_filter_not_lt i.1 (shufflePerm s)]
    refine Eq.trans ?_ h.map_filter_false
    congr 2
    ext a
    rw [Finset.mem_filter, Finset.mem_filter, ← h.markCount_eq, shufflePerm_lt_iff,
      Bool.not_eq_true]⟩

/-- The shuffle of a marking takes the sequence to the concatenation of the sequence of its
letters marked `true` and the sequence of its letters marked `false`. -/
theorem Seq.markedLeft_append_markedRight {i : Seq (ν' + ν'')}
    {s : Fin (Multiset.card (ν' + ν'')) → Bool} (h : i.IsMarking s) :
    (i.markedLeft s h).append (i.markedRight s h) = i.comp (shufflePerm s)⁻¹ := by
  ext c
  rcases pos_cases c with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [Seq.append_posLeft]
    rfl
  · rw [Seq.append_posRight]
    rfl

/-- If a permutation takes the sequence `i` to a concatenation of sequences of contents `ν'`
and `ν''`, its marking is a marking of `i` for `(ν', ν'')`. -/
theorem Seq.isMarking_markOf {i : Seq (ν' + ν'')}
    {v : Equiv.Perm (Fin (Multiset.card (ν' + ν'')))} {i' : Seq ν'} {i'' : Seq ν''}
    (h : i.comp v⁻¹ = i'.append i'') : i.IsMarking (markOf (Multiset.card ν') v) := by
  have h1 : (univ.filter fun a => markOf (Multiset.card ν') v a = true) =
      univ.filter fun a => (v a).1 < Multiset.card ν' := by
    ext a
    rw [Finset.mem_filter, Finset.mem_filter, markOf_eq_true_iff]
  rw [Seq.IsMarking, h1, map_filter_lt i.1 v]
  refine Eq.trans (Multiset.map_congr rfl fun a _ => ?_) i'.2
  have h2 := congrArg (fun j : Seq (ν' + ν'') => j (posLeft ν' ν'' a)) h
  simp only [Seq.append_posLeft] at h2
  exact h2

/-- The letters of `i` marked `true`, in their order. -/
theorem Seq.ofFn_markedLeft {i : Seq (ν' + ν'')} {s : Fin (Multiset.card (ν' + ν'')) → Bool}
    (h : i.IsMarking s) :
    List.ofFn (i.markedLeft s h) =
      ((List.finRange (Multiset.card (ν' + ν''))).filter fun a => s a == true).map i := by
  rw [← ofFn_shufflePerm_symm_of_true h.markCount_eq.symm (posLeft ν' ν'') posLeft_val,
    List.map_ofFn]
  rfl

/-- The letters of `i` marked `false`, in their order. -/
theorem Seq.ofFn_markedRight {i : Seq (ν' + ν'')} {s : Fin (Multiset.card (ν' + ν'')) → Bool}
    (h : i.IsMarking s) :
    List.ofFn (i.markedRight s h) =
      ((List.finRange (Multiset.card (ν' + ν''))).filter fun a => s a == false).map i := by
  rw [← ofFn_shufflePerm_symm_of_false (by rw [h.markCount_eq, Multiset.card_add])
    (posRight ν' ν'') (fun b => by rw [posRight_val, h.markCount_eq]), List.map_ofFn]
  rfl

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The crossings along the word of the shuffle of a marking `s`, on the strands coloured by
`i`, are homogeneous of degree minus the sum of `c (i a) (i b)` over the pairs of positions
`a < b` with `a` marked `false` and `b` marked `true`. -/
theorem tauWord_shuffleWord_mul_idem_mem_grading (c : I → I → ℤ) {ν : Multiset I} (i : Seq ν)
    (s : Fin (Multiset.card ν) → Bool) :
    tauWord Q (shuffleWord s) * idem Q i ∈ grading c Q ν
      (-∑ a : Fin (Multiset.card ν), ∑ b : Fin (Multiset.card ν),
        if a < b ∧ s a = false ∧ s b = true then c (i a) (i b) else 0) := by
  rw [← invPairing_shufflePerm, ← wordPerm_shuffleWord s]
  exact tauWord_mul_idem_mem_grading Q c (invCount_wordPerm_shuffleWord s) i

end Seq

end KLRAlgebra
