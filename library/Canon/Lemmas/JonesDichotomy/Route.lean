import Canon.Lemmas.JonesDichotomy.CodeRealise
import Canon.Lemmas.JonesDichotomy.SiteWord

/-!
# Routing two blocks of a register to the first two places

The exchanges of neighbouring blocks of `JonesDichotomy.routeSwaps B a b` bring the blocks
`a ≠ b` of a register of `B` blocks to the places `0` and `1`. Read backwards, they send the
place `0` to `a` and the place `1` to `b` (`routeBlock_routeSwaps_zero`,
`routeBlock_routeSwaps_one`), and each of them exchanges two blocks of the register
(`succ_lt_of_mem_routeSwaps`). So a weight of the bits of the blocks `a`, `b` is the weight of
the blocks `0`, `1` between the exchanges of `routeSwaps` and the same exchanges in the opposite
order (`placeDiag_eq_conj_swaps`). Everything here is about places and about matrices on the bit
strings `Fin B → Bool`: no path and no braid.
-/

namespace JonesRep.Generic

open Matrix JonesDichotomy

variable {B : ℕ}

/-- Every exchange of `routeSwaps` exchanges two blocks of the register. -/
theorem succ_lt_of_mem_routeSwaps {a b t : ℕ} (ha : a < B) (hb : b < B)
    (ht : t ∈ routeSwaps B a b) : t + 1 < B := by
  unfold routeSwaps at ht
  simp only [List.mem_append, List.mem_reverse, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at ht
  rcases ht with ⟨-, h⟩ | ⟨-, -, h⟩
  · omega
  · split_ifs at h <;> omega

/-- The places of an interval of the register, one more at its end. -/
theorem filter_range_le_lt_succ {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < B) :
    ((List.range B).filter fun t => lo ≤ t ∧ t < hi + 1) =
      ((List.range B).filter fun t => lo ≤ t ∧ t < hi) ++ [hi] := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [List.range_succ, List.filter_append, List.filter_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hhi with h | rfl
    · have e1 : ([B].filter fun t => lo ≤ t ∧ t < hi + 1) = [] :=
        List.filter_eq_nil_iff.2 fun t ht => by
          rw [List.mem_singleton.1 ht, decide_eq_true_eq]
          omega
      have e2 : ([B].filter fun t => lo ≤ t ∧ t < hi) = [] :=
        List.filter_eq_nil_iff.2 fun t ht => by
          rw [List.mem_singleton.1 ht, decide_eq_true_eq]
          omega
      rw [ih h, e1, e2, List.append_nil, List.append_nil]
    · have e1 : ([hi].filter fun t => lo ≤ t ∧ t < hi + 1) = [hi] :=
        List.filter_eq_self.2 fun t ht => by
          rw [List.mem_singleton.1 ht, decide_eq_true_eq]
          omega
      have e2 : ([hi].filter fun t => lo ≤ t ∧ t < hi) = [] :=
        List.filter_eq_nil_iff.2 fun t ht => by
          rw [List.mem_singleton.1 ht, decide_eq_true_eq]
          omega
      have e3 : ((List.range hi).filter fun t => lo ≤ t ∧ t < hi + 1) =
          (List.range hi).filter fun t => lo ≤ t ∧ t < hi := by
        refine List.filter_congr fun t ht => ?_
        have := List.mem_range.1 ht
        rw [decide_eq_decide]
        omega
      rw [e1, e2, e3, List.append_nil]

/-- The exchanges of an interval of places, in descending order, turn the places of the interval
by one step: the first place goes to the end and every other place one step down. -/
theorem routeBlock_reverse_filter_range {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < B) (x : ℕ) :
    routeBlock ((List.range B).filter fun t => lo ≤ t ∧ t < hi).reverse x =
      if x = lo then hi else if lo < x ∧ x ≤ hi then x - 1 else x := by
  induction hi, hlo using Nat.le_induction with
  | base =>
    have h0 : ((List.range B).filter fun t => lo ≤ t ∧ t < lo) = [] :=
      List.filter_eq_nil_iff.2 fun t _ => by simp
    rw [h0]
    unfold routeBlock
    rw [List.reverse_nil, List.foldr_nil]
    split_ifs <;> omega
  | succ hi hlo ih =>
    rw [filter_range_le_lt_succ hlo (by omega), List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    unfold routeBlock at ih ⊢
    rw [List.foldr_cons, ih (by omega)]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- The exchanges of `routeSwaps`, with the place of the second block after the first
exchanges written out as `c`. -/
theorem routeBlock_routeSwaps {a b : ℕ} (ha : a < B) (hb : b < B) (hab : a ≠ b) (x : ℕ) :
    ∃ c : ℕ, ((b < a ∧ c = b + 1) ∨ (a < b ∧ c = b)) ∧
      routeBlock (routeSwaps B a b) x =
        routeBlock ((List.range B).filter fun t => 0 ≤ t ∧ t < a).reverse
          (if x = 1 then c else if 1 < x ∧ x ≤ c then x - 1 else x) := by
  refine ⟨if b < a then b + 1 else b, by split_ifs <;> omega, ?_⟩
  have hc : 1 ≤ (if b < a then b + 1 else b) ∧ (if b < a then b + 1 else b) < B := by
    split_ifs <;> omega
  have h1 : ((List.range B).filter fun t => t < a) =
      (List.range B).filter fun t => 0 ≤ t ∧ t < a :=
    List.filter_congr fun t _ => by
      rw [decide_eq_decide]
      omega
  have h2 : ((List.range B).filter fun t => 0 < t ∧ t < (if b < a then b + 1 else b)) =
      (List.range B).filter fun t => 1 ≤ t ∧ t < (if b < a then b + 1 else b) :=
    List.filter_congr fun t _ => by
      rw [decide_eq_decide]
      omega
  unfold routeSwaps
  rw [h1, h2, ← routeBlock_reverse_filter_range hc.1 hc.2]
  unfold routeBlock
  rw [List.foldr_append]

/-- The exchanges of `routeSwaps B a b`, read backwards, send the place `0` to `a`. -/
theorem routeBlock_routeSwaps_zero {a b : ℕ} (ha : a < B) (hb : b < B) (hab : a ≠ b) :
    routeBlock (routeSwaps B a b) 0 = a := by
  obtain ⟨c, -, h⟩ := routeBlock_routeSwaps ha hb hab 0
  rw [h, if_neg (by omega), if_neg (by omega),
    routeBlock_reverse_filter_range (Nat.zero_le a) ha, if_pos rfl]

/-- The exchanges of `routeSwaps B a b`, read backwards, send the place `1` to `b`. -/
theorem routeBlock_routeSwaps_one {a b : ℕ} (ha : a < B) (hb : b < B) (hab : a ≠ b) :
    routeBlock (routeSwaps B a b) 1 = b := by
  obtain ⟨c, hc, h⟩ := routeBlock_routeSwaps ha hb hab 1
  rw [h, if_pos rfl, routeBlock_reverse_filter_range (Nat.zero_le a) ha]
  split_ifs <;> omega

/-- A weight of two blocks between exchanges of neighbouring blocks and the same exchanges in
the opposite order is the weight of the blocks to which the exchanges send the two blocks. -/
theorem prod_map_mul_placeDiag_mul_prod_map
    {S : ℕ → Matrix (Fin B → Bool) (Fin B → Bool) ℂ}
    (hS : ∀ t (ht : t + 1 < B), S t = Matrix.of fun s' s : Fin B → Bool =>
      if s' = s ∘ Equiv.swap (⟨t, by omega⟩ : Fin B) ⟨t + 1, ht⟩ then (1 : ℂ) else 0)
    {cs : List ℕ} (hcs : ∀ c ∈ cs, c + 1 < B) {x y : ℕ} (hx : x < B) (hy : y < B)
    (G : Bool → Bool → ℂ) :
    (cs.map S).prod * placeDiag B x y G * (cs.reverse.map S).prod =
      placeDiag B (routeBlock cs x) (routeBlock cs y) G := by
  induction cs with
  | nil => simp [routeBlock]
  | cons c cs ih =>
    have hc : c + 1 < B := hcs c List.mem_cons_self
    have hcs' : ∀ c' ∈ cs, c' + 1 < B := fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    have hSc : S c = swapMatrix B c := by
      rw [hS c hc]
      funext s' s
      have e : swapBits c s = s ∘ Equiv.swap (⟨c, by omega⟩ : Fin B) ⟨c + 1, hc⟩ := by
        funext j
        rw [show j = ⟨(j : ℕ), j.isLt⟩ from rfl, swapBits_apply hc s j.isLt,
          Function.comp_apply]
        congr 1
        ext
        simp only [Equiv.swap_apply_def, Fin.mk.injEq]
        split_ifs <;> rfl
      unfold swapMatrix
      rw [Matrix.of_apply, e]
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ← mul_assoc, mul_assoc (S c), mul_assoc (S c),
      ih hcs', hSc,
      swapMatrix_mul_placeDiag_mul_swapMatrix hc (routeBlock_lt hcs' hx) (routeBlock_lt hcs' hy)]
    rfl

/-- **(L3-route)** A weight of the bits of the blocks `a ≠ b` is the weight of the blocks `0`,
`1` conjugated by the swaps of adjacent blocks of `routeSwaps` (no path, no braid: matrices on
the bit strings). -/
theorem placeDiag_eq_conj_swaps {a b : ℕ} (ha : a < B) (hb : b < B) (hab : a ≠ b)
    (G : Bool → Bool → ℂ) (S : ℕ → Matrix (Fin B → Bool) (Fin B → Bool) ℂ)
    (hS : ∀ t (ht : t + 1 < B), S t = Matrix.of fun s' s : Fin B → Bool =>
      if s' = s ∘ Equiv.swap (⟨t, by omega⟩ : Fin B) ⟨t + 1, ht⟩ then (1 : ℂ) else 0) :
    placeDiag B a b G =
      ((routeSwaps B a b).map S).prod * placeDiag B 0 1 G *
        ((routeSwaps B a b).reverse.map S).prod := by
  rw [prod_map_mul_placeDiag_mul_prod_map hS (fun c hc => succ_lt_of_mem_routeSwaps ha hb hc)
    (by omega) (by omega), routeBlock_routeSwaps_zero ha hb hab,
    routeBlock_routeSwaps_one ha hb hab]

end JonesRep.Generic
