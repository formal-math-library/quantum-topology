import Canon.Lemmas.Graph.Transfer.NetworkWord
import Canon.Lemmas.JonesDichotomy.CodeNetworkProgram
import Canon.Lemmas.JonesDichotomy.CodeRoute
import Canon.Lemmas.JonesDichotomy.NetworkFold

/-!
# The word of a counting network acts as the network

Let `act` send a word of letters written as numbers to a linear map of a module, the first
letter acting first, and let `e` be a family of vectors indexed by the bit words of `B` blocks.
Suppose that a table `T` of cell words realises the code operators on neighbouring bits: the
word of an operator of one bit, placed at a bit, acts on the family as a scalar times the matrix
of the operator; the word of the equality and of the disjunction, placed at two neighbouring
bits, likewise; and the word of the exchange exchanges the two bits. Then the word of every code
operator (`Graph.Transfer.opWord`: a far pair of bits is routed by exchanges) acts as the scalar
times the matrix of the operator (`Graph.Transfer.act_opWord`), and the word of the network of a
formula sends the vector of the zero word to the number of satisfying assignments times a
monomial and the product of the scalars, times itself (`Graph.Transfer.act_netWord_cnfNet`).
-/

namespace Graph.Transfer

open JonesDichotomy JonesRep.Generic

variable {K : Type*} [Field K] {M : Type*} [AddCommMonoid M] [Module K M]

/-- The matrix of an equality or of a disjunction is the diagonal operator of its weight. -/
theorem opMatrix_eq_placeDiag (δ : K) (B : ℕ) {k : Fin 8} (hk : 6 ≤ k.val) (a b : ℕ) :
    opMatrix δ B (k, a, b) = placeDiag B a b (if k.val = 6 then gE δ else gO δ) := by
  fin_cases k
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · rfl
  · rfl

/-- **The word of a code operator acts as the operator.** For a table of cell words that realises
the code operators on neighbouring bits, with the scalars `κ`, the word of a code operator whose
blocks exist (the two blocks of an equality or of a disjunction being different) acts on the
family as the scalar of its kind times its matrix. -/
theorem act_opWord (δ : K) (B : ℕ) (act : List RawLetter → M →ₗ[K] M)
    (happ : ∀ u v, act (u ++ v) = act v ∘ₗ act u) (e : (Fin B → Bool) → M)
    (T : Fin 9 → List RawLetter) (κ : Fin 8 → K)
    (h₁ : ∀ k : Fin 8, k.val < 6 → ∀ b, b < B → ∀ x s,
      act (place (2 * b) (T k.castSucc)) (e s) = κ k • ∑ s', opMatrix δ B (k, b, x) s' s • e s')
    (h₂ : ∀ k : Fin 8, 6 ≤ k.val → ∀ b, b + 1 < B → ∀ s,
      act (place (2 * b) (T k.castSucc)) (e s) =
        κ k • ∑ s', opMatrix δ B (k, b, b + 1) s' s • e s')
    (h₃ : ∀ b, b + 1 < B → ∀ s, act (place (2 * b) (T 8)) (e s) = e (swapBits b s))
    (op : CodeOp) (hop : op.2.1 < B ∧ (6 ≤ op.1.val → op.2.2 < B ∧ op.2.1 ≠ op.2.2))
    (s : Fin B → Bool) :
    act (opWord T B op) (e s) = κ op.1 • ∑ s', opMatrix δ B op s' s • e s' := by
  obtain ⟨k, a, b⟩ := op
  by_cases hk : k.val < 6
  · have hw : opWord T B (k, a, b) = place (2 * a) (T k.castSucc) := if_pos hk
    rw [hw]
    exact h₁ k hk a hop.1 b s
  · have hk6 : 6 ≤ k.val := by omega
    obtain ⟨ha, hb, hab⟩ : a < B ∧ b < B ∧ a ≠ b := ⟨hop.1, (hop.2 hk6).1, (hop.2 hk6).2⟩
    have hw : opWord T B (k, a, b) =
        (((List.range B).filter fun j => min a b < j ∧ j < max a b).reverse.flatMap
            fun j => place (2 * j) (T 8)) ++
          place (2 * min a b) (T k.castSucc) ++
          ((List.range B).filter fun j => min a b < j ∧ j < max a b).flatMap
            fun j => place (2 * j) (T 8) := if_neg hk
    have hlo : min a b + 1 ≤ max a b := by omega
    have hhi : max a b < B := by omega
    have hfilter : ((List.range B).filter fun j => min a b < j ∧ j < max a b) =
        (List.range B).filter fun t => min a b + 1 ≤ t ∧ t < max a b := rfl
    have hcs : ∀ t ∈ ((List.range B).filter fun j => min a b < j ∧ j < max a b).reverse,
        t + 1 < B := by
      intro t ht
      rw [List.mem_reverse, List.mem_filter, decide_eq_true_eq] at ht
      omega
    have hg : ∀ s, act (place (2 * min a b) (T k.castSucc)) (e s) =
        κ k • ∑ s', placeDiag B (min a b) (min a b + 1)
          (if k.val = 6 then gE δ else gO δ) s' s • e s' := by
      intro s
      rw [h₂ k hk6 (min a b) (by omega) s, opMatrix_eq_placeDiag δ B hk6]
    have hroute := act_route_placeDiag B act happ e (fun j => place (2 * j) (T 8)) h₃
      (place (2 * min a b) (T k.castSucc)) (κ k) (if k.val = 6 then gE δ else gO δ)
      (x := min a b) (y := min a b + 1) (by omega) (by omega) hg _ hcs s
    rw [List.reverse_reverse] at hroute
    rw [hw, hroute, hfilter, routeBlock_reverse_filter_range hlo hhi,
      routeBlock_reverse_filter_range hlo hhi, if_neg (by omega), if_neg (by omega),
      if_pos rfl, opMatrix_eq_placeDiag δ B hk6]
    have hG : ∀ x y, (if k.val = 6 then gE δ else gO δ) x y =
        (if k.val = 6 then gE δ else gO δ) y x := by
      intro x y
      split_ifs
      · exact gE_comm δ x y
      · exact gO_comm δ x y
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
    · rw [min_eq_right h.le, max_eq_left h.le, placeDiag_comm B b a hG]

/-- **The word of the network of a formula.** For a table of cell words that realises the code
operators on neighbouring bits, the word of the network of a formula sends the vector of the
zero word to a multiple of itself: the product of the scalars times the monomial of the network
times the number of satisfying assignments. -/
theorem act_netWord_cnfNet (δ : K) (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) (V : ℕ) (Φ : CNF)
    (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) (act : List RawLetter → M →ₗ[K] M)
    (hnil : act [] = LinearMap.id) (happ : ∀ u v, act (u ++ v) = act v ∘ₗ act u)
    (e : (Fin (cnfNet V Φ).1 → Bool) → M) (T : Fin 9 → List RawLetter) (κ : Fin 8 → K)
    (h₁ : ∀ k : Fin 8, k.val < 6 → ∀ b, b < (cnfNet V Φ).1 → ∀ x s,
      act (place (2 * b) (T k.castSucc)) (e s) =
        κ k • ∑ s', opMatrix δ (cnfNet V Φ).1 (k, b, x) s' s • e s')
    (h₂ : ∀ k : Fin 8, 6 ≤ k.val → ∀ b, b + 1 < (cnfNet V Φ).1 → ∀ s,
      act (place (2 * b) (T k.castSucc)) (e s) =
        κ k • ∑ s', opMatrix δ (cnfNet V Φ).1 (k, b, b + 1) s' s • e s')
    (h₃ : ∀ b, b + 1 < (cnfNet V Φ).1 → ∀ s,
      act (place (2 * b) (T 8)) (e s) = e (swapBits b s)) :
    act (netWord T (cnfNet V Φ).1 (cnfNet V Φ).2) (e fun _ => false) =
      (((cnfNet V Φ).2.map fun op => κ op.1).prod * (netScalar δ V Φ * (numSat V Φ : K))) •
        e fun _ => false :=
  act_flatMap_cnfNet δ hδ hΔ V Φ hΦ act hnil happ e (opWord T (cnfNet V Φ).1)
    (fun op => κ op.1) fun op hop s =>
      act_opWord δ (cnfNet V Φ).1 act happ e T κ h₁ h₂ h₃ op (lt_of_mem_cnfNet hΦ op hop) s

end Graph.Transfer
