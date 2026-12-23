import Mathlib.GroupTheory.FreeGroup.Basic
import Canon.Lemmas.QuantumTrace.SLn.Classical.ConjugateWords

/-!
# Syllables of a cyclic word in two letters

A list of pairs `(e, g)` of a sign and an integer spells the word in `x = of 0` and `y = of 1`
whose `x`-letters carry the signs `e`, the one of `(e, g)` followed by `y ^ g`.  Such a list is
tight if equal signs follow each empty gap, cyclically; it then spells a cyclically reduced word,
and it is determined up to rotation by the conjugacy class of its product.

## Main statements

* `FreeGroup.isRotated_of_isConj_syllableProd`.
-/

namespace List

variable {α β : Type*}

/-- Each entry of `l` with the next one, the last with `r`. -/
def succPairs : List α → α → List (α × α)
  | [], _ => []
  | [a], r => [(a, r)]
  | a :: b :: l, r => (a, b) :: succPairs (b :: l) r

/-- Each entry of a cyclic list with the next one. -/
def cyclicPairs : List α → List (α × α)
  | [] => []
  | a :: l => (a :: l).succPairs a

/-- The pairs of a concatenation. -/
theorem succPairs_append (l : List α) (b : α) (l' : List α) (r : α) :
    (l ++ b :: l').succPairs r = l.succPairs b ++ (b :: l').succPairs r := by
  induction l with
  | nil => rfl
  | cons a l ih => cases l with
    | nil => rfl
    | cons a' l => simpa [succPairs] using ih

/-- The pairs consist of entries of the list and the end value. -/
theorem mem_of_mem_succPairs {l : List α} {r : α} {q : α × α} (h : q ∈ l.succPairs r) :
    q.1 ∈ l ∧ q.2 ∈ l ++ [r] := by
  induction l with
  | nil => simp [succPairs] at h
  | cons a l ih => cases l with
    | nil => simp_all [succPairs]
    | cons b l =>
      rcases mem_cons.1 (by simpa [succPairs] using h) with rfl | h'
      · simp
      · exact ⟨mem_cons_of_mem _ (ih h').1, mem_cons_of_mem _ (ih h').2⟩

/-- Mapping commutes with pairing. -/
theorem succPairs_map (f : α → β) (l : List α) (r : α) :
    (l.map f).succPairs (f r) = (l.succPairs r).map (Prod.map f f) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases l with
    | nil => rfl
    | cons b l => simpa [succPairs] using ih

/-- Mapping commutes with cyclic pairing. -/
theorem cyclicPairs_map (f : α → β) (l : List α) :
    (l.map f).cyclicPairs = l.cyclicPairs.map (Prod.map f f) := by
  cases l with
  | nil => rfl
  | cons a l => exact succPairs_map f (a :: l) a

/-- The cyclic pairs consist of entries of the list. -/
theorem mem_of_mem_cyclicPairs {l : List α} {q : α × α} (h : q ∈ l.cyclicPairs) :
    q.1 ∈ l ∧ q.2 ∈ l := by
  cases l with
  | nil => simp [cyclicPairs] at h
  | cons a l =>
    refine ⟨(mem_of_mem_succPairs h).1, ?_⟩
    rcases mem_append.1 (mem_of_mem_succPairs h).2 with h' | h'
    · exact h'
    · simp [mem_singleton.1 h']

/-- A rotation by one permutes the cyclic pairs. -/
theorem cyclicPairs_rotate_one (l : List α) : (l.rotate 1).cyclicPairs.Perm l.cyclicPairs := by
  match l with
  | [] => exact Perm.refl _
  | [a] => simp
  | a :: b :: l =>
    rw [rotate_cons_succ, rotate_zero, cons_append]
    show ((b :: l) ++ a :: []).succPairs b ~ (a :: b :: l).succPairs a
    rw [succPairs_append]
    exact (perm_append_singleton _ _)

/-- Rotations permute the cyclic pairs. -/
theorem cyclicPairs_perm_of_isRotated {l l' : List α} (h : l.IsRotated l') :
    l'.cyclicPairs.Perm l.cyclicPairs := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => simp
  | succ n ih => rw [← rotate_rotate]; exact (cyclicPairs_rotate_one _).trans ih

end List

namespace FreeGroup

open List

/-- The element `x ^ ±1 * y ^ g` of a syllable. -/
def syllableVal (p : Bool × ℤ) : FreeGroup (Fin 2) := mk [(0, p.1)] * of 1 ^ p.2

/-- The product of a list of syllables. -/
def syllableProd (s : List (Bool × ℤ)) : FreeGroup (Fin 2) := (s.map syllableVal).prod

/-- Empty gaps lie between equal signs only. -/
def IsTight (s : List (Bool × ℤ)) : Prop :=
  ∀ q ∈ s.cyclicPairs, q.1.2 = 0 → q.1.1 = q.2.1

/-- The letters of a list of syllables. -/
def syllableWord (s : List (Bool × ℤ)) : List (Fin 2 × Bool) :=
  s.flatMap fun p => (0, p.1) :: replicate p.2.natAbs (1, decide (0 ≤ p.2))

/-- The syllables of a word, with the sum of the exponents before the first `x`-letter. -/
private def readSyllables (L : List (Fin 2 × Bool)) : ℤ × List (Bool × ℤ) :=
  L.foldr (fun l r =>
    if l.1 = 0 then (0, (l.2, r.1) :: r.2) else (r.1 + bif l.2 then 1 else -1, r.2)) (0, [])

/-- No syllables spell the identity. -/
@[simp] theorem syllableProd_nil : syllableProd [] = 1 := rfl

/-- The product with one more syllable. -/
@[simp] theorem syllableProd_cons (p : Bool × ℤ) (s : List (Bool × ℤ)) :
    syllableProd (p :: s) = syllableVal p * syllableProd s := by
  simp [syllableProd]

/-- The product of a concatenation. -/
@[simp] theorem syllableProd_append (s t : List (Bool × ℤ)) :
    syllableProd (s ++ t) = syllableProd s * syllableProd t := by
  simp [syllableProd]

/-- A repeated letter spells a power. -/
theorem mk_replicate (i : Fin 2) (b : Bool) (n : ℕ) :
    mk (replicate n (i, b)) = of i ^ (bif b then (n : ℤ) else -n) := by
  induction n with
  | zero => cases b <;> simp [one_eq_mk]
  | succ n ih =>
    rw [replicate_succ,
      show mk ((i, b) :: replicate n (i, b)) = mk [(i, b)] * mk (replicate n (i, b))
      from (mul_mk (L₁ := [(i, b)])).symm, ih]
    cases b
    · show (of i)⁻¹ * _ = _
      simp only [cond_false, ← zpow_neg_one, ← zpow_add]
      congr 1
      omega
    · show of i * _ = _
      simp only [cond_true, ← _root_.zpow_one_add]
      congr 1
      omega

/-- The letters of syllables spell their product. -/
theorem mk_syllableWord (s : List (Bool × ℤ)) : mk (syllableWord s) = syllableProd s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    have h : syllableWord (p :: s) =
        [(0, p.1)] ++ (replicate p.2.natAbs (1, decide (0 ≤ p.2)) ++ syllableWord s) := rfl
    rw [h, ← mul_mk, ← mul_mk, mk_replicate, ih, syllableProd_cons, syllableVal, mul_assoc]
    congr 3
    rcases le_or_gt 0 p.2 with hp | hp
    · simp [hp]; omega
    · simp [not_le.2 hp]; omega

private theorem readSyllables_replicate (n : ℕ) (b : Bool) (L : List (Fin 2 × Bool)) :
    readSyllables (replicate n (1, b) ++ L) =
      ((readSyllables L).1 + bif b then (n : ℤ) else -n, (readSyllables L).2) := by
  induction n with
  | zero => cases b <;> simp
  | succ n ih =>
    rw [replicate_succ, cons_append, readSyllables, foldr_cons, ← readSyllables, ih]
    cases b <;> simp <;> omega

private theorem readSyllables_syllableWord (s : List (Bool × ℤ)) :
    readSyllables (syllableWord s) = (0, s) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rw [syllableWord, flatMap_cons, cons_append, readSyllables, foldr_cons, ← readSyllables,
      readSyllables_replicate, ← syllableWord, ih]
    obtain ⟨e, g⟩ := p
    rcases le_or_gt 0 g with hg | hg
    · simp [hg]; omega
    · simp [not_le.2 hg]; omega

private theorem exists_split : ∀ (s : List (Bool × ℤ)) (u v : List (Fin 2 × Bool)),
    syllableWord s = u ++ v → (∀ l ∈ v.head?, l.1 = 0) →
      ∃ a b, s = a ++ b ∧ syllableWord a = u ∧ syllableWord b = v
  | [], u, v, h, _ => by
    obtain ⟨rfl, rfl⟩ := append_eq_nil_iff.1 h.symm
    exact ⟨[], [], rfl, rfl, rfl⟩
  | p :: s, u, v, h, hv => by
    have hs : syllableWord (p :: s) = syllableWord [p] ++ syllableWord s := by simp [syllableWord]
    rw [hs] at h
    rcases append_eq_append_iff.1 h with ⟨c, rfl, hc⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨a, b, rfl, ha, hb⟩ := exists_split s c v hc hv
      exact ⟨p :: a, b, rfl, by rw [← ha]; simp [syllableWord], hb⟩
    · rcases u with - | ⟨l, u⟩
      · exact ⟨[], p :: s, rfl, rfl, by rw [hs, hc, nil_append]⟩
      rcases c with - | ⟨c₀, c⟩
      · exact ⟨[p], s, rfl, by simpa using hc, by simp⟩
      exfalso
      have h0 := hv c₀ (by simp)
      simp only [syllableWord, flatMap_cons, flatMap_nil, append_nil, cons_append,
        cons.injEq] at hc
      have : c₀ ∈ u ++ c₀ :: c := by simp
      rw [← hc.2] at this
      rw [eq_of_mem_replicate this] at h0
      simp at h0

private theorem head?_syllableWord (s : List (Bool × ℤ)) :
    ∀ l ∈ (syllableWord s).head?, l.1 = 0 := by
  cases s <;> simp [syllableWord]

private theorem isReduced_syllableWord_append : ∀ (s : List (Bool × ℤ)) (r : Bool × ℤ),
    (∀ q ∈ s.succPairs r, q.1.2 = 0 → q.1.1 = q.2.1) →
      IsReduced (syllableWord s ++ [(0, r.1)])
  | [], r, _ => IsReduced.singleton
  | p :: s, r, h => by
    have hnext : (syllableWord s ++ [(0, r.1)]).head? =
        some (0, ((s ++ [r]).head (by simp)).1) := by
      cases s <;> simp [syllableWord]
    have hmem : (p, (s ++ [r]).head (by simp)) ∈ (p :: s).succPairs r := by
      cases s <;> simp [succPairs]
    have hs : IsReduced (syllableWord s ++ [(0, r.1)]) := by
      refine isReduced_syllableWord_append s r fun q hq => h q ?_
      cases s with
      | nil => simp [succPairs] at hq
      | cons b s => simp [succPairs, hq]
    rw [syllableWord, flatMap_cons, ← syllableWord, append_assoc]
    refine IsChain.append ?_ hs fun a ha b hb => ?_
    · refine IsChain.cons ?_ fun b hb => ?_
      · exact isChain_replicate_of_rel _ fun _ => rfl
      · simp [head?_replicate] at hb
        intro h01
        rw [← hb.2] at h01
        simp at h01
    · rw [hnext] at hb
      obtain rfl := Option.mem_some_iff.1 hb
      intro h01
      rcases eq_or_ne p.2 0 with h0 | h0
      · simp [h0] at ha
        rw [← ha]
        exact h _ hmem h0
      · rw [getLast?_cons, getLast?_replicate, if_neg (by omega)] at ha
        simp at ha
        rw [← ha] at h01
        simp at h01

/-- Tight syllables spell a cyclically reduced word. -/
theorem isCyclicallyReduced_syllableWord {s : List (Bool × ℤ)} (hs : IsTight s) :
    IsCyclicallyReduced (syllableWord s) := by
  cases s with
  | nil => exact IsCyclicallyReduced.nil
  | cons p s =>
    have h := isReduced_syllableWord_append (p :: s) p hs
    refine ⟨h.infix (prefix_append _ _).isInfix, fun a ha b hb => ?_⟩
    have hb' : b = (0, p.1) := by simpa [syllableWord] using hb.symm
    subst hb'
    exact (isChain_append.1 h).2.2 a ha _ rfl

/-- **The conjugacy class determines tight syllables up to rotation.** -/
theorem isRotated_of_isConj_syllableProd {s t : List (Bool × ℤ)} (hs : IsTight s) (ht : IsTight t)
    (h : IsConj (syllableProd s) (syllableProd t)) : s.IsRotated t := by
  rw [← mk_syllableWord, ← mk_syllableWord] at h
  obtain ⟨k, hk⟩ :=
    (isCyclicallyReduced_syllableWord hs).isRotated_of_isConj
      (isCyclicallyReduced_syllableWord ht) h
  rw [rotate_eq_drop_append_take_mod] at hk
  set m := k % (syllableWord s).length
  have hv : ∀ l ∈ ((syllableWord s).drop m).head?, l.1 = 0 := by
    intro l hl
    refine head?_syllableWord t l ?_
    rw [← hk]
    obtain ⟨v, hv⟩ := head?_eq_some_iff.1 hl
    simp [hv]
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_split s _ _ (take_append_drop m _).symm hv
  have hba : syllableWord (b ++ a) = syllableWord t := by
    rw [← hk, ← ha, ← hb]
    simp [syllableWord]
  have := congrArg (Prod.snd ∘ readSyllables) hba
  simp only [Function.comp, readSyllables_syllableWord] at this
  exact this ▸ isRotated_append

/-- No tight syllables, save none, are conjugate to a power of `y`. -/
theorem eq_nil_of_isConj_zpow {s : List (Bool × ℤ)} (hs : IsTight s) {n : ℤ}
    (h : IsConj (syllableProd s) (of 1 ^ n)) : s = [] := by
  rcases s with - | ⟨p, s⟩
  · rfl
  have hn : mk (replicate n.natAbs ((1 : Fin 2), decide (0 ≤ n))) = of 1 ^ n := by
    rw [mk_replicate]
    congr 1
    rcases le_or_gt 0 n with hp | hp
    · simp [hp]; omega
    · simp [not_le.2 hp]; omega
  have hred : IsCyclicallyReduced (replicate n.natAbs ((1 : Fin 2), decide (0 ≤ n))) :=
    ⟨isChain_replicate_of_rel _ fun _ => rfl, fun a ha b hb _ => by
      rw [eq_of_mem_replicate (mem_of_mem_getLast? ha), eq_of_mem_replicate (mem_of_mem_head? hb)]⟩
  rw [← mk_syllableWord, ← hn] at h
  have hm := ((isCyclicallyReduced_syllableWord hs).isRotated_of_isConj hred h).perm.mem_iff
    (a := ((0 : Fin 2), p.1))
  exact absurd (eq_of_mem_replicate (hm.1 (by simp [syllableWord]))) (by simp)

end FreeGroup
