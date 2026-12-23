/-
Two branches glued end to end.
-/
import Canon.Lemmas.Greene.VertexBasis.Square
import Canon.Lemmas.Greene.VertexBasis.Standard

/-!
# Two branches glued end to end

The segment `[k, N]` with the entry two at `N`, less the unit vector of `N + 1`, joins the two
branches of an augmented pair with single fixed ends, and the parameters are of type VIII.

## Main definitions

* `Greene.squareGlueList`: the chain.

## Main statements

* `Greene.IsAugmented.isChainList_squareGlueList`,
  `Greene.IsAugmented.isBergeParameter_squareGlueList`.
-/

namespace Greene

open Matrix

variable {n : ℕ}

/-- The second branch reversed, the segment `[k, N]` plus the unit vector of `N` less that of
`N + 1` with the sign `ε`, and the first branch. -/
def squareGlueList (N k : ℕ) (ε : ℤ) (P Q : List (Fin (n + 1) → ℤ)) (u v : Fin (n + 1) → ℤ) :
    List (Fin (n + 1) → ℤ) :=
  (Q ++ [v]).reverse ++ ε • (seg k (N + 1) + unit N - unit (N + 1)) :: (P ++ [u])

namespace IsAugmented

variable {N k : ℕ} {ε δ : ℤ} {P Q : List (Fin (n + 1) → ℤ)} {u v : Fin (n + 1) → ℤ}
  {α β : List ℤ}

/-- The norm of the glueing vector. -/
theorem glue_dotProduct_self (h : IsAugmented N k ε δ P Q [u] [v] α β) (hN : N + 1 ≤ n) :
    (ε • (seg k (N + 1) + unit N - unit (N + 1)) : Fin (n + 1) → ℤ) ⬝ᵥ
        (ε • (seg k (N + 1) + unit N - unit (N + 1))) = ((N + 1 - k : ℕ) : ℤ) + 4 := by
  have := h.k_lt
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, h.eps_sq, one_mul]
  simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
    (try split_ifs) <;> first | omega | contradiction

/-- **The chain of two branches glued end to end.** -/
theorem isChainList_squareGlueList (h : IsAugmented N k ε δ P Q [u] [v] α β) (hN : N + 1 ≤ n)
    (hsign : ε * δ = 1) (huv : u ⬝ᵥ v = 0) : IsChainList (squareGlueList N k ε P Q u v) := by
  have hw : ∀ x ∈ P ++ [u] ++ (Q ++ [v]),
      x ⬝ᵥ (ε • (seg k (N + 1) + unit N - unit (N + 1))) =
        ε * (x ⬝ᵥ seg k (N + 1) + x ⬝ᵥ unit N) := fun x hx => by
    rw [dotProduct_smul, dotProduct_sub, dotProduct_add,
      h.supported x hx (N + 1) (Nat.lt_succ_self N) hN, smul_eq_mul]
    ring
  have hleft := h.dotProduct_seg_left
  have hcross := h.dotProduct_cross huv
  obtain ⟨hs1, hs2, hQ⟩ := h.chain_right
  obtain ⟨z, r, hzr, hz, hr⟩ := h.left_unit
  refine hQ.reverse.append (h.chain_left.cons (fun y hy => ?_) fun y hy => ?_)
    (fun x hx y hy => ?_) (fun x hx y hy => ?_) fun x hx y hy => ?_
  · rw [dotProduct_comm]
    rw [hzr] at hy
    obtain rfl : z = y := by simpa using hy
    have hmem : z ∈ P ++ [u] := hzr ▸ List.mem_cons_self
    rw [hw z (List.mem_append_left _ hmem), hleft z hmem, hz, zero_add, mul_neg, h.eps_sq]
  · rw [dotProduct_comm]
    rw [hzr] at hy
    have hmem : y ∈ P ++ [u] := hzr ▸ List.mem_cons_of_mem z hy
    rw [hw y (List.mem_append_left _ hmem), hleft y hmem, hr y hy, add_zero, mul_zero]
  · rw [List.getLast?_reverse] at hx
    obtain rfl : ε • (seg k (N + 1) + unit N - unit (N + 1)) = y := by simpa using hy
    have hmem : x ∈ Q ++ [v] := List.mem_of_mem_head? hx
    rw [hw x (List.mem_append_right _ hmem), h.right_unit x hmem, add_zero]
    have := hs1 x hx
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm] at this
    linear_combination this + δ * (x ⬝ᵥ seg k (N + 1)) * h.eps_sq -
      ε * (x ⬝ᵥ seg k (N + 1)) * hsign
  · rw [List.dropLast_reverse, List.mem_reverse] at hx
    have hmem : x ∈ Q ++ [v] := List.mem_of_mem_tail hx
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [hw x (List.mem_append_right _ hmem), h.right_unit x hmem, add_zero]
      have := hs2 x hx
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm] at this
      rw [(mul_eq_zero.1 this).resolve_left fun e => by simpa [e] using h.delta_sq, mul_zero]
    · exact hcross y hy x hmem
  · exact hcross y hy x (List.mem_reverse.1 hx)

/-- **The parameters of two branches glued end to end: type VIII.** -/
theorem isBergeParameter_squareGlueList
    (h : IsAugmented N k ε δ P Q [u] [v] [u ⬝ᵥ u] [v ⬝ᵥ v]) (hN : N + 1 ≤ n)
    (hu : u ⬝ᵥ unit 0 = 1) (hv : v ⬝ᵥ unit 0 = 1) :
    (∀ a ∈ norms (squareGlueList N k ε P Q u v), 2 ≤ a) ∧
      IsBergeParameter (num (norms (squareGlueList N k ε P Q u v)))
        (-weightSum [] (decoration (squareGlueList N k ε P Q u v))) := by
  have hn : norms (squareGlueList N k ε P Q u v) =
      (norms Q ++ [v ⬝ᵥ v]).reverse ++ (((N + 1 - k : ℕ) : ℤ) + 4) :: (norms P ++ [u ⬝ᵥ u]) := by
    rw [squareGlueList, norms_append, norms_reverse, norms_cons, h.glue_dotProduct_self hN]
    simp
  refine ⟨fun a ha => ?_, ?_⟩
  · rw [hn, List.mem_append, List.mem_reverse, List.mem_cons] at ha
    rcases ha with ha | rfl | ha
    · exact h.compl.two_le_and_ne_nil.2.1 a (List.mem_cons_of_mem _ ha)
    · omega
    · exact h.compl.two_le_and_ne_nil.1.1 a ha
  have hw : (ε • (seg k (N + 1) + unit N - unit (N + 1)) : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 0 := by
    rw [smul_dotProduct, sub_dotProduct, add_dotProduct, seg_dotProduct_unit _ _ (Nat.zero_le n),
      unit_dotProduct_unit _ (Nat.zero_le n), unit_dotProduct_unit _ (Nat.zero_le n),
      if_neg (by have := h.one_le_k; omega), if_neg (by have := h.k_lt; omega),
      if_neg (by omega)]
    simp
  have hzero : ∀ pre, weightSum pre (decoration P) = 0 ∧
      weightSum pre (decoration Q.reverse) = 0 := fun pre =>
    ⟨weightSum_decoration_eq_zero fun x hx => h.unit_zero x (List.mem_append_left _ hx),
      weightSum_decoration_eq_zero fun x hx =>
        h.unit_zero x (List.mem_append_right _ (List.mem_reverse.1 hx))⟩
  have hc := h.compl.left.symm.reverse
  simp only [List.reverse_cons, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.cons_append, List.nil_append] at hc
  convert hc.isBergeVIII_square_glue.isBergeParameter using 2
  · rw [hn]
    simp [add_assoc]
  · simp only [squareGlueList, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons_append, decoration_cons, decoration_append, decoration_nil, weightSum_cons,
      weightSum_append, weightSum_nil, hzero, hu, hw, hv, map_fst_decoration, norms_reverse,
      num_nil, List.nil_append, List.append_assoc]
    rw [h.glue_dotProduct_self hN]
    simp [add_comm, add_left_comm]
    ring_nf

end IsAugmented

end Greene
