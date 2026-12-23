/-
Chains along a sequence of expansions.
-/
import Canon.Lemmas.Greene.Complementary
import Canon.Lemmas.Greene.JustRightGraph
import Canon.Lemmas.Greene.VertexBasis.Chain
import Canon.Lemmas.Greene.VertexBasis.Segment
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Augmented chains and expansions

Greene's Lemma 9.3 in relative form.  A basis of the vectors up to `N`, augmented by a signed
segment `[k, N]`, is split into two branches, each the new vectors followed by a fixed list of
vectors of the starting basis.  An expansion keeps this shape and changes the norms of the new
vectors by the two steps of complementary strings, so the two fixed ends stay and the strings
stay complementary.

## Main definitions

* `Greene.IsAugmented`: the shape.

## Main statements

* `Greene.IsAugmented.step`: one expansion.
* `Greene.IsAugmented.exists_of_isExpansion`: a sequence of expansions.
-/

namespace Greene

open Matrix

variable {n : ℕ}

/-- The branches `P ++ E` and `Q ++ F` of the vectors up to the index `N`, the second augmented in
front by a signed segment `[k, N]`.  The new parts `P` and `Q` meet neither the other branch nor
the index `0`; `α` and `β` complete their norms to complementary strings. -/
structure IsAugmented (N k : ℕ) (ε δ : ℤ) (P Q E F : List (Fin (n + 1) → ℤ)) (α β : List ℤ) :
    Prop where
  /-- The segment is inside `[1, n]`. -/
  one_le_k : 1 ≤ k
  /-- The segment has at least two indices. -/
  k_lt : k < N
  /-- The indices are at most `n`. -/
  le_n : N ≤ n
  /-- The first sign. -/
  eps_sq : ε * ε = 1
  /-- The second sign. -/
  delta_sq : δ * δ = 1
  /-- The first branch is a chain. -/
  chain_left : IsChainList (P ++ E)
  /-- The augmented second branch is a chain. -/
  chain_right : IsChainList (δ • seg k (N + 1) :: (Q ++ F))
  /-- All vectors live on the indices up to `N`. -/
  supported : ∀ x ∈ P ++ E ++ (Q ++ F), ∀ j, N < j → j ≤ n → x ⬝ᵥ unit j = 0
  /-- The second branch does not meet `N`. -/
  right_unit : ∀ x ∈ Q ++ F, x ⬝ᵥ unit N = 0
  /-- The first branch starts at `N`, and only its first vector meets `N`. -/
  left_unit : ∃ v l, P ++ E = v :: l ∧ v ⬝ᵥ unit N = -ε ∧ ∀ x ∈ l, x ⬝ᵥ unit N = 0
  /-- The new part of the first branch is orthogonal to the second branch. -/
  orth_left : ∀ x ∈ P, ∀ y ∈ δ • seg k (N + 1) :: (Q ++ F), x ⬝ᵥ y = 0
  /-- The first branch is orthogonal to the new part of the second branch. -/
  orth_right : ∀ x ∈ P ++ E, ∀ y ∈ δ • seg k (N + 1) :: Q, x ⬝ᵥ y = 0
  /-- The new parts do not meet the index `0`. -/
  unit_zero : ∀ x ∈ P ++ Q, x ⬝ᵥ unit 0 = 0
  /-- The norms are complementary. -/
  compl : IsComplementary (norms P ++ α) ((((N + 1 - k : ℕ) : ℤ) :: norms Q) ++ β)

/-- The strings at the start of a sequence of expansions. -/
theorem isComplementary_singleton_replicate : ∀ c : ℕ,
    IsComplementary [(c : ℤ) + 2] (2 :: List.replicate c 2)
  | 0 => .base
  | c + 1 => by
    rw [Nat.cast_succ, List.replicate_succ, add_right_comm]
    exact (isComplementary_singleton_replicate c).right

namespace IsAugmented

variable {N k l : ℕ} {ε δ : ℤ} {P Q E F : List (Fin (n + 1) → ℤ)} {α β : List ℤ}

/-- The entry of the segment at `N + 1`. -/
theorem seg_dotProduct_unit_succ (_h : IsAugmented N k ε δ P Q E F α β) (hN : N + 1 ≤ n) :
    (seg k (N + 1) : Fin (n + 1) → ℤ) ⬝ᵥ unit (N + 1) = 0 := by
  rw [seg_dotProduct_unit _ _ hN, if_neg (by omega)]

/-- The entry of the segment at `N`. -/
theorem seg_dotProduct_unit_self (h : IsAugmented N k ε δ P Q E F α β) :
    (seg k (N + 1) : Fin (n + 1) → ℤ) ⬝ᵥ unit N = 1 := by
  rw [seg_dotProduct_unit _ _ h.le_n, if_pos ⟨h.k_lt.le, Nat.lt_succ_self N⟩]

/-- The norm of the segment. -/
theorem seg_dotProduct_self (h : IsAugmented N k ε δ P Q E F α β) :
    (seg k (N + 1) : Fin (n + 1) → ℤ) ⬝ᵥ seg k (N + 1) = ((N + 1 - k : ℕ) : ℤ) := by
  rw [seg_dotProduct_seg (by have := h.le_n; omega), min_self, max_self]

/-- The segment at `0`. -/
theorem seg_dotProduct_unit_zero (h : IsAugmented N k ε δ P Q E F α β) :
    (seg k (N + 1) : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 0 := by
  rw [seg_dotProduct_unit _ _ (Nat.zero_le n), if_neg (by have := h.one_le_k; omega)]

/-- A vector of norm two at the index `N + 1`. -/
theorem step_small (h : IsAugmented N k ε δ P Q E F α β) (hN : N + 1 ≤ n) :
    IsAugmented (N + 1) k ε δ (ε • (unit N - unit (N + 1)) :: P) Q E F α β := by
  have hle := h.le_n
  have hk := h.one_le_k
  have hkN := h.k_lt
  set v : Fin (n + 1) → ℤ := ε • (unit N - unit (N + 1)) with hv
  have hvx : ∀ x ∈ P ++ E ++ (Q ++ F), v ⬝ᵥ x = ε * (x ⬝ᵥ unit N) := fun x hx => by
    rw [hv, smul_dotProduct, sub_dotProduct, dotProduct_comm _ x, dotProduct_comm (unit (N + 1)) x,
      h.supported x hx (N + 1) (Nat.lt_succ_self N) hN, sub_zero, smul_eq_mul]
  have hvR : ∀ x ∈ Q ++ F, v ⬝ᵥ x = 0 := fun x hx => by
    rw [hvx x (List.mem_append_right _ hx), h.right_unit x hx, mul_zero]
  have hw' : (seg k (N + 1 + 1) : Fin (n + 1) → ℤ) = seg k (N + 1) + unit (N + 1) :=
    seg_succ (by omega)
  have hvw : v ⬝ᵥ δ • seg k (N + 1 + 1) = 0 := by
    rw [hv, hw', smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (unit N) (seg k (N + 1)), h.seg_dotProduct_unit_self,
      dotProduct_comm (unit (N + 1)) (seg k (N + 1)), h.seg_dotProduct_unit_succ hN,
      unit_dotProduct_unit _ hN, unit_dotProduct_unit _ hN, if_neg (by omega), if_pos rfl]
    simp
  have hold : ∀ x ∈ P ++ E ++ (Q ++ F),
      δ • seg k (N + 1 + 1) ⬝ᵥ x = δ • seg k (N + 1) ⬝ᵥ x := fun x hx => by
    rw [hw', smul_add, add_dotProduct, smul_dotProduct δ (unit (N + 1)),
      dotProduct_comm (unit (N + 1)) x, h.supported x hx (N + 1) (Nat.lt_succ_self N) hN, smul_zero,
      add_zero]
  obtain ⟨u, r, hur, hu, hr⟩ := h.left_unit
  refine ⟨hk, by omega, hN, h.eps_sq, h.delta_sq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.cons_append]
    refine h.chain_left.cons (fun y hy => ?_) fun y hy => ?_
    · rw [hur] at hy
      obtain rfl : u = y := by simpa using hy
      rw [hvx u (List.mem_append_left _ (hur ▸ List.mem_cons_self)), hu, mul_neg, h.eps_sq]
    · rw [hur] at hy
      rw [hvx y (List.mem_append_left _ (hur ▸ List.mem_cons_of_mem u hy)), hr y hy, mul_zero]
  · obtain ⟨h1, h2, h3⟩ := h.chain_right
    refine ⟨fun y hy => ?_, fun y hy => ?_, h3⟩
    · rw [hold y (List.mem_append_right _ (List.mem_of_mem_head? hy))]
      exact h1 y hy
    · rw [hold y (List.mem_append_right _ (List.mem_of_mem_tail hy))]
      exact h2 y hy
  · intro x hx j hj hjn
    rw [List.cons_append, List.cons_append] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hv, smul_dotProduct, sub_dotProduct, unit_dotProduct_unit _ hjn,
        unit_dotProduct_unit _ hjn, if_neg (by omega), if_neg (by omega)]
      simp
    · exact h.supported x hx j (by omega) hjn
  · exact fun x hx => h.supported x (List.mem_append_right _ hx) _ (Nat.lt_succ_self N) hN
  · refine ⟨v, P ++ E, rfl, ?_, fun x hx =>
      h.supported x (List.mem_append_left _ hx) _ (Nat.lt_succ_self N) hN⟩
    rw [hv, smul_dotProduct, sub_dotProduct, unit_dotProduct_unit _ hN,
      unit_dotProduct_unit _ hN, if_neg (by omega), if_pos rfl]
    simp
  · intro x hx y hy
    rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
    · exact hvw
    · exact hvR y hy
    · rw [dotProduct_comm, hold x (List.mem_append_left _ (List.mem_append_left _ hx)),
        dotProduct_comm]
      exact h.orth_left x hx _ List.mem_cons_self
    · exact h.orth_left x hx y (List.mem_cons_of_mem _ hy)
  · intro x hx y hy
    rw [List.cons_append] at hx
    rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
    · exact hvw
    · exact hvR y (List.mem_append_left _ hy)
    · rw [dotProduct_comm, hold x (List.mem_append_left _ hx), dotProduct_comm]
      exact h.orth_right x hx _ List.mem_cons_self
    · exact h.orth_right x hx y (List.mem_cons_of_mem _ hy)
  · intro x hx
    rw [List.cons_append] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hv, smul_dotProduct, sub_dotProduct, unit_dotProduct_unit _ (Nat.zero_le n),
        unit_dotProduct_unit _ (Nat.zero_le n), if_neg (by omega), if_neg (by omega)]
      simp
    · exact h.unit_zero x hx
  · have hnorm : v ⬝ᵥ v = 2 := by
      rw [hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, h.eps_sq,
        one_mul, sub_dotProduct, dotProduct_sub, dotProduct_sub, unit_dotProduct_unit _ hle,
        unit_dotProduct_unit _ hN, unit_dotProduct_unit _ hle, unit_dotProduct_unit _ hN,
        if_pos rfl, if_pos rfl, if_neg (by omega), if_neg (by omega)]
      norm_num
    have hc := h.compl
    rw [List.cons_append] at hc
    rw [norms_cons, hnorm, List.cons_append, List.cons_append,
      show ((N + 1 + 1 - k : ℕ) : ℤ) = ((N + 1 - k : ℕ) : ℤ) + 1 by omega]
    exact hc.left

/-- A vector of norm at least three at the index `N + 1`. -/
theorem step_big (h : IsAugmented N k ε δ P Q E F α β) (hN : N + 1 ≤ n) :
    IsAugmented (N + 1) N δ ε (δ • (seg k (N + 1) - unit (N + 1)) :: Q) P F E β α := by
  have hle := h.le_n
  have hk := h.one_le_k
  have hkN := h.k_lt
  set v : Fin (n + 1) → ℤ := δ • (seg k (N + 1) - unit (N + 1)) with hv
  set w : Fin (n + 1) → ℤ := ε • seg N (N + 1 + 1) with hw
  have hw' : (seg N (N + 1 + 1) : Fin (n + 1) → ℤ) = unit N + unit (N + 1) := by
    rw [seg_succ (by omega), seg_self_succ]
  have hvx : ∀ x ∈ P ++ E ++ (Q ++ F), v ⬝ᵥ x = δ • seg k (N + 1) ⬝ᵥ x := fun x hx => by
    rw [hv, smul_sub, sub_dotProduct, smul_dotProduct δ (unit (N + 1)),
      dotProduct_comm (unit (N + 1)) x, h.supported x hx (N + 1) (Nat.lt_succ_self N) hN,
      smul_zero, sub_zero]
  have hwx : ∀ x ∈ P ++ E ++ (Q ++ F), w ⬝ᵥ x = ε * (x ⬝ᵥ unit N) := fun x hx => by
    rw [hw, hw', smul_dotProduct, add_dotProduct, dotProduct_comm _ x,
      dotProduct_comm (unit (N + 1)) x, h.supported x hx (N + 1) (Nat.lt_succ_self N) hN, add_zero,
      smul_eq_mul]
  have hvw : v ⬝ᵥ w = 0 := by
    rw [hv, hw, hw', smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_add,
      dotProduct_add, h.seg_dotProduct_unit_self, h.seg_dotProduct_unit_succ hN,
      unit_dotProduct_unit _ hle, unit_dotProduct_unit _ hN, if_neg (by omega), if_pos rfl]
    simp
  obtain ⟨u, r, hur, hu, hr⟩ := h.left_unit
  refine ⟨by omega, Nat.lt_succ_self N, hN, h.delta_sq, h.eps_sq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.chain_right
    rw [List.cons_append]
    refine h3.cons (fun y hy => ?_) fun y hy => ?_
    · rw [hvx y (List.mem_append_right _ (List.mem_of_mem_head? hy))]
      exact h1 y hy
    · rw [hvx y (List.mem_append_right _ (List.mem_of_mem_tail hy))]
      exact h2 y hy
  · refine h.chain_left.cons (fun y hy => ?_) fun y hy => ?_
    · rw [hur] at hy
      obtain rfl : u = y := by simpa using hy
      rw [← hw, hwx u (List.mem_append_left _ (hur ▸ List.mem_cons_self)), hu, mul_neg, h.eps_sq]
    · rw [hur] at hy
      rw [← hw, hwx y (List.mem_append_left _ (hur ▸ List.mem_cons_of_mem u hy)), hr y hy,
        mul_zero]
  · intro x hx j hj hjn
    rw [List.cons_append, List.cons_append] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hv, smul_dotProduct, sub_dotProduct, unit_dotProduct_unit _ hjn,
        seg_dotProduct_unit _ _ hjn, if_neg (by omega), if_neg (by omega)]
      simp
    · refine h.supported x ?_ j (by omega) hjn
      simp only [List.mem_append] at hx ⊢
      tauto
  · intro x hx
    exact h.supported x (List.mem_append_left _ hx) _ (Nat.lt_succ_self N) hN
  · refine ⟨v, Q ++ F, rfl, ?_, fun x hx =>
      h.supported x (List.mem_append_right _ hx) _ (Nat.lt_succ_self N) hN⟩
    rw [hv, smul_dotProduct, sub_dotProduct, h.seg_dotProduct_unit_succ hN,
      unit_dotProduct_unit _ hN, if_pos rfl]
    simp
  · intro x hx y hy
    rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
    · exact hvw
    · rw [hvx y (List.mem_append_left _ hy), dotProduct_comm]
      exact h.orth_right y hy _ List.mem_cons_self
    · rw [dotProduct_comm, ← hw,
        hwx x (List.mem_append_right _ (List.mem_append_left _ hx)),
        h.right_unit x (List.mem_append_left _ hx), mul_zero]
    · rw [dotProduct_comm]
      exact h.orth_right y hy x (List.mem_cons_of_mem _ hx)
  · intro x hx y hy
    rw [List.cons_append] at hx
    rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
    · exact hvw
    · rw [hvx y (List.mem_append_left _ (List.mem_append_left _ hy)), dotProduct_comm]
      exact h.orth_left y hy _ List.mem_cons_self
    · rw [dotProduct_comm, ← hw, hwx x (List.mem_append_right _ hx), h.right_unit x hx, mul_zero]
    · rw [dotProduct_comm]
      exact h.orth_left y hy x (List.mem_cons_of_mem _ hx)
  · intro x hx
    rw [List.cons_append] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hv, smul_dotProduct, sub_dotProduct, h.seg_dotProduct_unit_zero,
        unit_dotProduct_unit _ (Nat.zero_le n), if_neg (by omega)]
      simp
    · refine h.unit_zero x ?_
      simp only [List.mem_append] at hx ⊢
      tauto
  · have hnorm : v ⬝ᵥ v = ((N + 1 - k : ℕ) : ℤ) + 1 := by
      rw [hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, h.delta_sq,
        one_mul, sub_dotProduct, dotProduct_sub, dotProduct_sub, h.seg_dotProduct_self,
        h.seg_dotProduct_unit_succ hN, dotProduct_comm (unit (N + 1)) (seg k (N + 1)),
        h.seg_dotProduct_unit_succ hN, unit_dotProduct_unit _ hN, if_pos rfl]
      ring
    rw [norms_cons, hnorm, show ((N + 1 + 1 - N : ℕ) : ℤ) = 2 by omega]
    have hc := h.compl
    rw [List.cons_append] at hc
    simp only [List.cons_append]
    exact hc.symm.right

/-- **Joining the branches.** If the fixed ends form a chain across, so do the two branches. -/
theorem isChainList_join (h : IsAugmented N k ε δ P Q E F α β) (hE : E ≠ []) (hF : F ≠ [])
    (hEF : IsChainList (E ++ F.reverse)) : IsChainList (P ++ E ++ (Q ++ F).reverse) := by
  obtain ⟨-, -, j1, j2, j3⟩ := hEF.of_append
  refine h.chain_left.append h.chain_right.2.2.reverse (fun x hx y hy => ?_) (fun x hx y hy => ?_)
    fun x hx y hy => ?_
  · rw [List.getLast?_append_of_ne_nil _ hE] at hx
    rw [List.head?_reverse, List.getLast?_append_of_ne_nil _ hF, ← List.head?_reverse] at hy
    exact j1 x hx y hy
  · rw [List.dropLast_append_of_ne_nil hE] at hx
    rw [List.mem_reverse] at hy
    rcases List.mem_append.1 hx with hx | hx
    · exact h.orth_left x hx y (List.mem_cons_of_mem _ hy)
    · rcases List.mem_append.1 hy with hy | hy
      · exact h.orth_right x (List.mem_append_right _ (List.mem_of_mem_dropLast hx)) y
          (List.mem_cons_of_mem _ hy)
      · exact j2 x hx y (List.mem_reverse.2 hy)
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.orth_left x hx y
        (List.mem_cons_of_mem _ (List.mem_reverse.1 (List.mem_of_mem_tail hy)))
    · rw [List.reverse_append, List.tail_append_of_ne_nil (by simpa using hF)] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact j3 x hx y hy
      · exact h.orth_right x (List.mem_append_right _ hx) y
          (List.mem_cons_of_mem _ (List.mem_reverse.1 hy))

/-- **A sequence of expansions.** The fixed ends stay up to an exchange, the new parts keep the
earlier ones, and they receive the vector of each new index up to sign.  The product of the two
signs stays. -/
theorem exists_of_isExpansion {low : ℕ → ℕ} (h : IsAugmented N k ε δ P Q E F α β)
    (hbig : JustRight.Big low (k + 1)) (hrun : ∀ i, k + 1 < i → i ≤ N → low i + 1 = i) :
    ∀ m, N ≤ m → m ≤ n → (∀ j, N < j → j ≤ m → JustRight.IsExpansion low j) →
      ∃ k' ε' δ' P' Q' E' F' α' β', IsAugmented m k' ε' δ' P' Q' E' F' α' β' ∧
        ε' * δ' = ε * δ ∧ JustRight.Big low (k' + 1) ∧ (∀ i, k' + 1 < i → i ≤ m → low i + 1 = i) ∧
        ((E' = E ∧ F' = F ∧ α' = α ∧ β' = β) ∨ (E' = F ∧ F' = E ∧ α' = β ∧ β' = α)) ∧
        (∀ x ∈ P ++ Q, x ∈ P' ++ Q') ∧
        (∀ x ∈ P' ++ Q', x ∈ P ++ Q ∨
          ∃ (j : ℕ) (c : ℤ), N < j ∧ j ≤ m ∧ x = c • (seg (low j) j - unit j)) ∧
        ∀ j, N < j → j ≤ m →
          ∃ c : ℤ, c * c = 1 ∧ c • (seg (low j) j - unit j) ∈ P' ++ Q' := by
  intro m hNm
  induction m, hNm using Nat.le_induction with
  | base =>
    intro _ _
    exact ⟨k, ε, δ, P, Q, E, F, α, β, h, rfl, hbig, hrun, Or.inl ⟨rfl, rfl, rfl, rfl⟩, fun _ hx => hx,
      fun _ hx => Or.inl hx, fun j h1 h2 => by omega⟩
  | succ m hNm ih =>
    intro hmn hexp
    obtain ⟨k', ε', δ', P', Q', E', F', α', β', h', hprod, hbig', hrun', hends, hold, hback, hnew⟩ :=
      ih (by omega) fun j h1 h2 => hexp j h1 (by omega)
    have hkm := h'.k_lt
    by_cases hsmall : low (m + 1) + 1 = m + 1
    · refine ⟨k', ε', δ', _, _, _, _, _, _, h'.step_small hmn, hprod, hbig', fun i h1 h2 => ?_, hends,
        fun x hx => by simpa using Or.inr (List.mem_append.1 (hold x hx)), fun x hx => ?_,
        fun j h1 h2 => ?_⟩
      · rcases h2.eq_or_lt with rfl | h2
        · exact hsmall
        · exact hrun' i h1 (by omega)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr ⟨m + 1, ε', by omega, le_rfl, by
            rw [show low (m + 1) = m by omega, seg_self_succ]⟩
        · exact (hback x hx).imp_right fun ⟨j, c, a, b, e⟩ => ⟨j, c, a, by omega, e⟩
      · rcases h2.eq_or_lt with rfl | h2
        · refine ⟨ε', h'.eps_sq, ?_⟩
          rw [show low (m + 1) = m by omega, seg_self_succ]
          exact List.mem_cons_self
        · obtain ⟨c, hc, hmem⟩ := hnew j h1 (by omega)
          exact ⟨c, hc, by simpa using Or.inr (List.mem_append.1 hmem)⟩
    · obtain ⟨hb, hb', hbet⟩ :=
        (hexp (m + 1) (by omega) le_rfl).resolve_left hsmall
      simp only [JustRight.Big] at hb hb' hbig'
      have hlow : low (m + 1) = k' := by
        rcases Nat.lt_trichotomy (low (m + 1)) k' with e | e | e
        · have := hbet (k' + 1) (by omega) (by omega)
          omega
        · exact e
        · have := hrun' (low (m + 1) + 1) (by omega) (by omega)
          omega
      refine ⟨m, δ', ε', _, _, _, _, _, _, h'.step_big hmn,
        (mul_comm _ _).trans hprod, hb, fun i h1 h2 => by omega, ?_,
        fun x hx => ?_, fun x hx => ?_, fun j h1 h2 => ?_⟩
      · rcases hends with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
        · exact Or.inr ⟨e2, e1, e4, e3⟩
        · exact Or.inl ⟨e2, e1, e4, e3⟩
      · have := hold x hx
        simp only [List.mem_append, List.mem_cons] at this ⊢
        tauto
      · rw [List.cons_append] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr ⟨m + 1, δ', by omega, le_rfl, by rw [hlow]⟩
        · refine (hback x ?_).imp_right fun ⟨j, c, a, b, e⟩ => ⟨j, c, a, by omega, e⟩
          simp only [List.mem_append] at hx ⊢
          tauto
      · rcases h2.eq_or_lt with rfl | h2
        · exact ⟨δ', h'.delta_sq, by rw [hlow]; exact List.mem_cons_self⟩
        · obtain ⟨c, hc, hmem⟩ := hnew j h1 (by omega)
          refine ⟨c, hc, ?_⟩
          simp only [List.mem_append, List.mem_cons] at hmem ⊢
          tauto

end IsAugmented

end Greene
