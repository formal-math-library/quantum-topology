/-
Two branches set end to end.
-/
import Canon.Lemmas.Greene.BergeList.LargeFamilies
import Canon.Lemmas.Greene.VertexBasis.Augmented
import Canon.Lemmas.Greene.VertexBasis.Basis

/-!
# Two branches set end to end

If the fixed ends of an augmented pair of branches are single vectors with entry `1` at the index
`0`, the segment `[k, N)` less the unit vector of `N + 1` joins the branches into one chain with
these two vectors at its ends, and the parameters are of type VII.

## Main definitions

* `Greene.squareList`: the chain.

## Main statements

* `Greene.IsAugmented.isChainList_squareList`, `Greene.IsAugmented.isBergeParameter_squareList`.
-/

namespace Greene

open Matrix

variable {n : ℕ}

/-- The second branch negated and reversed, the segment `[k, N)` less the unit vector of `N + 1`
with the sign `-ε`, and the first branch. -/
def squareList (N k : ℕ) (ε : ℤ) (P Q : List (Fin (n + 1) → ℤ)) (u v : Fin (n + 1) → ℤ) :
    List (Fin (n + 1) → ℤ) :=
  (Q ++ [v]).reverse.map (-·) ++ (-ε) • (seg k N - unit (N + 1)) :: (P ++ [u])

namespace IsAugmented

variable {N k : ℕ} {ε δ : ℤ} {P Q : List (Fin (n + 1) → ℤ)} {u v : Fin (n + 1) → ℤ}
  {α β : List ℤ}

/-- The first branch does not meet the segment. -/
theorem dotProduct_seg_left (h : IsAugmented N k ε δ P Q [u] [v] α β) :
    ∀ x ∈ P ++ [u], x ⬝ᵥ seg k (N + 1) = 0 := fun x hx => by
  have := h.orth_right x hx _ List.mem_cons_self
  rw [dotProduct_smul, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left fun e => by simpa [e] using h.delta_sq

/-- The branches do not meet if their ends do not. -/
theorem dotProduct_cross (h : IsAugmented N k ε δ P Q [u] [v] α β) (huv : u ⬝ᵥ v = 0) :
    ∀ x ∈ P ++ [u], ∀ y ∈ Q ++ [v], y ⬝ᵥ x = 0 := fun x hx y hy => by
  rw [dotProduct_comm]
  rcases List.mem_append.1 hx with hx' | hx'
  · exact h.orth_left x hx' y (List.mem_cons_of_mem _ hy)
  · rcases List.mem_append.1 hy with hy' | hy'
    · exact h.orth_right x hx y (List.mem_cons_of_mem _ hy')
    · rw [List.mem_singleton] at hx' hy'
      rw [hx', hy', huv]

/-- The norm of the joining vector. -/
theorem seg_sub_unit_dotProduct_self (h : IsAugmented N k ε δ P Q [u] [v] α β) (hN : N + 1 ≤ n) :
    ((-ε) • (seg k N - unit (N + 1) : Fin (n + 1) → ℤ)) ⬝ᵥ
        ((-ε) • (seg k N - unit (N + 1))) = ((N + 1 - k : ℕ) : ℤ) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, neg_mul_neg,
    h.eps_sq, one_mul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    seg_dotProduct_seg (by omega), unit_dotProduct_seg hN, seg_dotProduct_unit _ _ hN,
    unit_dotProduct_unit _ hN, if_pos rfl, if_neg (by omega), min_self, max_self]
  have := h.k_lt
  omega

/-- **The chain of two branches set end to end.** -/
theorem isChainList_squareList (h : IsAugmented N k ε δ P Q [u] [v] α β) (hN : N + 1 ≤ n)
    (hsign : ε * δ = 1) (huv : u ⬝ᵥ v = 0) : IsChainList (squareList N k ε P Q u v) := by
  have hw : ∀ x ∈ P ++ [u] ++ (Q ++ [v]), x ⬝ᵥ ((-ε) • (seg k N - unit (N + 1))) =
      -ε * (x ⬝ᵥ seg k (N + 1) - x ⬝ᵥ unit N) := fun x hx => by
    rw [seg_succ h.k_lt.le, dotProduct_smul, dotProduct_sub, dotProduct_add,
      h.supported x hx (N + 1) (Nat.lt_succ_self N) hN, smul_eq_mul]
    ring
  have hleft := h.dotProduct_seg_left
  have hcross := h.dotProduct_cross huv
  obtain ⟨hs1, hs2, hQ⟩ := h.chain_right
  obtain ⟨z, r, hzr, hz, hr⟩ := h.left_unit
  refine hQ.reverse.map_neg.append (h.chain_left.cons (fun y hy => ?_) fun y hy => ?_)
    (fun x hx y hy => ?_) (fun x hx y hy => ?_) fun x hx y hy => ?_
  · rw [dotProduct_comm]
    rw [hzr] at hy
    obtain rfl : z = y := by simpa using hy
    have hmem : z ∈ P ++ [u] := hzr ▸ List.mem_cons_self
    rw [hw z (List.mem_append_left _ hmem), hleft z hmem, hz, zero_sub, neg_neg, neg_mul,
      h.eps_sq]
  · rw [dotProduct_comm]
    rw [hzr] at hy
    have hmem : y ∈ P ++ [u] := hzr ▸ List.mem_cons_of_mem z hy
    rw [hw y (List.mem_append_left _ hmem), hleft y hmem, hr y hy, sub_zero, mul_zero]
  · rw [List.getLast?_map, List.getLast?_reverse] at hx
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain rfl : (-ε) • (seg k N - unit (N + 1)) = y := by simpa using hy
    have hmem : x' ∈ Q ++ [v] := List.mem_of_mem_head? hx'
    rw [neg_dotProduct, hw x' (List.mem_append_right _ hmem), h.right_unit x' hmem, sub_zero]
    have := hs1 x' hx'
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm] at this
    linear_combination this + δ * (x' ⬝ᵥ seg k (N + 1)) * h.eps_sq -
      ε * (x' ⬝ᵥ seg k (N + 1)) * hsign
  · rw [← List.map_dropLast, List.dropLast_reverse] at hx
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    rw [List.mem_reverse] at hx'
    have hmem : x' ∈ Q ++ [v] := List.mem_of_mem_tail hx'
    rw [neg_dotProduct, neg_eq_zero]
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [hw x' (List.mem_append_right _ hmem), h.right_unit x' hmem, sub_zero]
      have := hs2 x' hx'
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm] at this
      rw [(mul_eq_zero.1 this).resolve_left fun e => by simpa [e] using h.delta_sq, mul_zero]
    · exact hcross y hy x' hmem
  · obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    rw [neg_dotProduct, hcross y hy x' (List.mem_reverse.1 hx'), neg_zero]

/-- **The parameters of two branches set end to end: type VII.** -/
theorem isBergeParameter_squareList
    (h : IsAugmented N k ε δ P Q [u] [v] [u ⬝ᵥ u] [v ⬝ᵥ v]) (hN : N + 1 ≤ n)
    (hu : u ⬝ᵥ unit 0 = 1) (hv : v ⬝ᵥ unit 0 = 1) :
    (∀ a ∈ norms (squareList N k ε P Q u v), 2 ≤ a) ∧
      IsBergeParameter (num (norms (squareList N k ε P Q u v)))
        (weightSum [] (decoration (squareList N k ε P Q u v))) := by
  have hn : norms (squareList N k ε P Q u v) =
      (((N + 1 - k : ℕ) : ℤ) :: norms Q ++ [v ⬝ᵥ v]).reverse ++ (norms P ++ [u ⬝ᵥ u]) := by
    rw [squareList, norms_append, norms_map_neg, norms_reverse, norms_cons,
      h.seg_sub_unit_dotProduct_self hN]
    simp
  refine ⟨fun a ha => ?_, ?_⟩
  · rw [hn, List.mem_append, List.mem_reverse] at ha
    exact ha.elim (h.compl.two_le_and_ne_nil.2.1 a) (h.compl.two_le_and_ne_nil.1.1 a)
  have hw : (-ε) • (seg k N - unit (N + 1) : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 0 := by
    rw [smul_dotProduct, sub_dotProduct, seg_dotProduct_unit _ _ (Nat.zero_le n),
      unit_dotProduct_unit _ (Nat.zero_le n), if_neg (by have := h.one_le_k; omega),
      if_neg (by omega)]
    simp
  have hzero : ∀ pre, weightSum pre (decoration P) = 0 ∧
      weightSum pre (decoration (Q.reverse.map (-·))) = 0 := fun pre =>
    ⟨weightSum_decoration_eq_zero fun x hx => h.unit_zero x (List.mem_append_left _ hx),
      weightSum_decoration_eq_zero fun x hx => by
        obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
        rw [neg_dotProduct, h.unit_zero x' (List.mem_append_right _ (List.mem_reverse.1 hx')),
          neg_zero]⟩
  have hc := h.compl.symm.reverse
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hc
  convert hc.isBergeVII_square.isBergeParameter using 2
  · rw [hn]
    simp
  · simp only [squareList, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.cons_append, decoration_cons, decoration_append, decoration_nil,
      weightSum_cons, weightSum_append, weightSum_nil, hzero, hu, hw, neg_dotProduct,
      dotProduct_neg, neg_neg, hv, map_fst_decoration, norms_map_neg, norms_reverse, num_nil,
      List.nil_append, List.cons_append, List.append_assoc]
    rw [h.seg_sub_unit_dotProduct_self hN]
    simp [sub_eq_add_neg, add_comm]

end IsAugmented

end Greene
