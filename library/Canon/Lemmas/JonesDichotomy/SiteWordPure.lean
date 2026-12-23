import Canon.Lemmas.JonesApproximation.StrandPerm
import Canon.Lemmas.JonesCounting.AltWord
import Canon.Lemmas.JonesDichotomy.SiteWord

/-!
# The braid words of a network are pure

The braid word of the site word of a list of code operators, at every point of the grid, brings
every strand back to its position: its permutation `Braid.platPerm` is the identity. So its plat
closure carries the orientation `Braid.platOrientation`.

* A twist region has an even number of letters at one generator, and the square of a
  transposition is the identity.
* The inverse full twist of the first four strands is a product of words `i, …, 0, 0, …, i`,
  whose transpositions cancel from the middle.
* A block swap exchanges four strands with the next four, so its permutation is an involution
  (`JonesDichotomy.platPerm_swapNat_mul_self`): the word of the blocks `b`, `b + 1` is the word
  of the blocks `0`, `1` with the letters shifted by `4 b`, and a shifted word acts as the word
  on the positions from the shift on (`JonesDichotomy.platPerm_map_add_apply`).
* The site word of an equality or a disjunction is the gadget, which has no swap, between the
  swaps of a route and the same swaps in the opposite order, so the involutions cancel from the
  middle.

No hypothesis on the operators is needed: the statement holds for every list of code operators.

## Main statement

* `JonesRep.Generic.platPerm_realNat_netSites`: the permutation of the braid word of a network
  is the identity.
-/

namespace JonesDichotomy

open Braid

/-! ### Shifted words -/

/-- The permutation of a word whose letters are shifted by `c` fixes the positions below `c`. -/
theorem platPerm_map_add_apply_of_lt (c : ℕ) (is : List ℕ) {x : ℕ} (hx : x < c) :
    platPerm (is.map fun i => c + i) x = x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, platPerm_cons, Equiv.Perm.mul_apply, ih,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- The permutation of a word whose letters are shifted by `c` is the permutation of the word on
the positions from `c` on. -/
theorem platPerm_map_add_apply (c : ℕ) (is : List ℕ) (j : ℕ) :
    platPerm (is.map fun i => c + i) (c + j) = c + platPerm is j := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, platPerm_cons, Equiv.Perm.mul_apply, ih, platPerm_cons,
      Equiv.Perm.mul_apply]
    generalize platPerm is j = y
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs <;> omega

/-- The permutation of a word fixes the positions above all its letters. -/
theorem platPerm_apply_of_forall_lt (is : List ℕ) {x : ℕ} (h : ∀ i ∈ is, i + 1 < x) :
    platPerm is x = x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hi := h i List.mem_cons_self
    rw [platPerm_cons, Equiv.Perm.mul_apply, ih fun i' hi' => h i' (List.mem_cons_of_mem _ hi'),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-! ### The words of the sites -/

/-- The permutation of the word that lets the first four strands pass the next four is an
involution. -/
theorem platPerm_blockSwap_apply_apply (j : ℕ) :
    platPerm [3, 2, 1, 0, 4, 3, 2, 1, 5, 4, 3, 2, 6, 5, 4, 3]
      (platPerm [3, 2, 1, 0, 4, 3, 2, 1, 5, 4, 3, 2, 6, 5, 4, 3] j) = j := by
  by_cases hj : j < 8
  · interval_cases j <;>
      simp [platPerm_cons, Equiv.swap_apply_def]
  · have h : platPerm [3, 2, 1, 0, 4, 3, 2, 1, 5, 4, 3, 2, 6, 5, 4, 3] j = j :=
      platPerm_apply_of_forall_lt _ (by
        intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        omega)
    rw [h, h]

/-- The permutation of the block swap of the blocks `b`, `b + 1` is an involution. -/
theorem platPerm_swapNat_mul_self (b : ℕ) :
    platPerm ((swapNat b).map Prod.fst) * platPerm ((swapNat b).map Prod.fst) = 1 := by
  have e : (swapNat b).map Prod.fst =
      [3, 2, 1, 0, 4, 3, 2, 1, 5, 4, 3, 2, 6, 5, 4, 3].map fun i => 4 * b + i := by
    unfold swapNat
    rw [List.map_map]
    rfl
  rw [e]
  ext x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hx : x < 4 * b
  · rw [platPerm_map_add_apply_of_lt _ _ hx, platPerm_map_add_apply_of_lt _ _ hx]
  · obtain ⟨j, rfl⟩ : ∃ j, x = 4 * b + j := ⟨x - 4 * b, by omega⟩
    rw [platPerm_map_add_apply, platPerm_map_add_apply, platPerm_blockSwap_apply_apply]

/-- The inverse full twist of the first four strands is a pure braid. -/
theorem platPerm_fullTwistInvNat : platPerm (fullTwistInvNat.map Prod.fst) = 1 := by
  change platPerm [0, 0, 1, 0, 0, 1, 2, 1, 0, 0, 1, 2] = 1
  simp only [platPerm_cons, platPerm_nil, mul_one, Equiv.swap_mul_self_mul, Equiv.swap_mul_self]

/-- The strands of the braid word of a twist region or of a full twist come back to their
positions. -/
theorem platPerm_siteNat_of_ne_zero (k : Fin 4 → ℕ) {s : Site} (hs : s.1 ≠ 0) :
    platPerm ((siteNat k s).map Prod.fst) = 1 := by
  obtain ⟨kind, pos, sgn, v⟩ := s
  fin_cases kind
  · exact absurd rfl hs
  · change platPerm ((List.replicate (2 * k v) (pos, sgn)).map Prod.fst) = 1
    rw [List.map_replicate, JonesCounting.platPerm_replicate, pow_mul, pow_two,
      Equiv.swap_mul_self, one_pow]
  · change platPerm ((List.replicate (k v) fullTwistInvNat).flatten.map Prod.fst) = 1
    rw [List.map_flatten, List.map_replicate, JonesApproximation.platPerm_flatten_replicate,
      platPerm_fullTwistInvNat, one_pow]

/-! ### Site words -/

/-- The permutation of the braid word of a site word with a first site. -/
theorem platPerm_realNat_cons (k : Fin 4 → ℕ) (s : Site) (W : List Site) :
    platPerm ((realNat k (s :: W)).map Prod.fst) =
      platPerm ((siteNat k s).map Prod.fst) * platPerm ((realNat k W).map Prod.fst) := by
  unfold realNat
  rw [List.flatMap_cons, List.map_append, platPerm_append]

/-- The permutation of the braid word of a product of two site words. -/
theorem platPerm_realNat_append (k : Fin 4 → ℕ) (W W' : List Site) :
    platPerm ((realNat k (W ++ W')).map Prod.fst) =
      platPerm ((realNat k W).map Prod.fst) * platPerm ((realNat k W').map Prod.fst) := by
  unfold realNat
  rw [List.flatMap_append, List.map_append, platPerm_append]

/-- The strands of the braid word of a site word without swaps come back to their positions. -/
theorem platPerm_realNat_of_forall_ne_zero (k : Fin 4 → ℕ) {W : List Site}
    (hW : ∀ s ∈ W, s.1 ≠ 0) : platPerm ((realNat k W).map Prod.fst) = 1 := by
  induction W with
  | nil => rfl
  | cons s W ih =>
    rw [platPerm_realNat_cons, platPerm_siteNat_of_ne_zero k (hW s List.mem_cons_self),
      ih fun s' hs' => hW s' (List.mem_cons_of_mem _ hs'), one_mul]

/-- The swaps of a list of blocks followed by the same swaps in the opposite order bring the
strands back to their positions. -/
theorem platPerm_realNat_swaps_mul_reverse (k : Fin 4 → ℕ) (ts : List ℕ) :
    platPerm ((realNat k (ts.map fun t => ((0, t, true, 0) : Site))).map Prod.fst) *
      platPerm ((realNat k (ts.map fun t => ((0, t, true, 0) : Site)).reverse).map Prod.fst) =
        1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have e : platPerm ((siteNat k ((0, t, true, 0) : Site)).map Prod.fst) =
        platPerm ((swapNat t).map Prod.fst) := rfl
    rw [List.map_cons, List.reverse_cons, platPerm_realNat_cons, platPerm_realNat_append,
      platPerm_realNat_cons, e, mul_assoc, ← mul_assoc (platPerm ((realNat k _).map Prod.fst)),
      ih, one_mul]
    change platPerm ((swapNat t).map Prod.fst) * (platPerm ((swapNat t).map Prod.fst) * 1) = 1
    rw [mul_one, platPerm_swapNat_mul_self]

/-- The strands of the braid word of a code operator come back to their positions. -/
theorem platPerm_realNat_opSites (k : Fin 4 → ℕ) (B : ℕ) (op : CodeOp) :
    platPerm ((realNat k (opSites B op)).map Prod.fst) = 1 := by
  obtain ⟨kind, a, b⟩ := op
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  have hg : ∀ o : Bool, platPerm ((realNat k (gadgetSites o)).map Prod.fst) = 1 := fun o =>
    platPerm_realNat_of_forall_ne_zero k (by
      intro s hs
      simp only [gadgetSites, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact h2
      · exact h1
      · exact h1
      · exact h1
      · exact h1)
  have h67 : ∀ o : Bool, platPerm ((realNat k
      ((routeSwaps B a b).map (fun t => ((0, t, true, 0) : Site)) ++ gadgetSites o ++
        ((routeSwaps B a b).map fun t => ((0, t, true, 0) : Site)).reverse)).map Prod.fst) =
          1 := by
    intro o
    rw [platPerm_realNat_append, platPerm_realNat_append, hg, mul_one,
      platPerm_realNat_swaps_mul_reverse]
  fin_cases kind
  all_goals first
    | exact h67 false
    | exact h67 true
    | exact platPerm_realNat_of_forall_ne_zero k fun s hs => by
        rw [List.mem_singleton.1 hs]
        exact h1

end JonesDichotomy

namespace JonesRep.Generic

open JonesDichotomy

/-- **(W-pure b)** The strands of the braid word of a network come back to their positions:
twist regions have an even number of letters, the full twist is pure, and the swaps of an
equality or a disjunction stand in a word and its reverse. -/
theorem platPerm_realNat_netSites {B : ℕ} (ops : List CodeOp) (k : Fin 4 → ℕ) :
    Braid.platPerm ((realNat k (netSites B ops)).map Prod.fst) = 1 := by
  unfold netSites
  generalize ops.reverse = l
  induction l with
  | nil => rfl
  | cons op l ih =>
    rw [List.flatMap_cons, platPerm_realNat_append, platPerm_realNat_opSites, ih, one_mul]

end JonesRep.Generic
