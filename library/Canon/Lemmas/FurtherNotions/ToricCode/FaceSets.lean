/-
Sets of faces of the torus: the number of pairs of faces that they separate.
-/
import Canon.Lemmas.FurtherNotions.ToricCode.NoisyBonds

/-!
# Pairs of faces separated by a set of faces

A set of faces of the square lattice on the torus with `L` faces in each direction separates at most
`L ^ 2 * b ^ 2 / 8` ordered pairs of faces if `b` edges bound it.  Cut into closed trails, the
boundary gives a bound by the squares of the lengths of the trails.

## Main results

* `FurtherNotions.ToricCode.eight_mul_pairs_le`: the isoperimetric bound.
* `FurtherNotions.ToricCode.pairs_le_trailSquares`: the bound by closed trails.
-/

open Finset EdgeTrail TorusChain

namespace FurtherNotions.ToricCode

variable {L : ℕ} [NeZero L]

/-- The number of ordered pairs of faces that a set of faces separates. -/
def pairs (x : Site L → ZMod 2) : ℕ := #{q : Site L × Site L | x q.1 ≠ x q.2}

/-- A sum of sets separates only what one of them separates. -/
theorem pairs_add_le (x y : Site L → ZMod 2) : pairs (x + y) ≤ pairs x + pairs y := by
  refine (card_le_card fun q hq => ?_).trans (card_union_le _ _)
  by_contra h
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at h hq
  exact hq (by rw [Pi.add_apply, Pi.add_apply, h.1, h.2])

/-- A set of `k` faces separates `2 * k * (L ^ 2 - k)` pairs. -/
theorem pairs_eq (x : Site L → ZMod 2) :
    pairs x = 2 * (#{f | x f = 1} * #{f | x f ≠ 1}) := by
  have h : ({q : Site L × Site L | x q.1 ≠ x q.2} : Finset (Site L × Site L)) =
      ({f | x f = 1} : Finset (Site L)) ×ˢ ({f | x f ≠ 1} : Finset (Site L)) ∪
        ({f | x f ≠ 1} : Finset (Site L)) ×ˢ ({f | x f = 1} : Finset (Site L)) := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_product]
    generalize x q.1 = a
    generalize x q.2 = b
    revert a b
    decide
  rw [pairs, h, card_union_of_disjoint, card_product, card_product]
  · ring
  · rw [disjoint_left]
    intro q h₁ h₂
    simp only [mem_filter, mem_univ, true_and, mem_product] at h₁ h₂
    exact h₂.1 h₁.1

/-- The faces inside and outside of a set are all faces. -/
theorem card_add_card (x : Site L → ZMod 2) : #{f | x f = 1} + #{f | x f ≠ 1} = L ^ 2 := by
  rw [card_filter_add_card_filter_not, card_univ, Fintype.card_prod, ZMod.card, sq]

/-- On a cycle a function that is not constant changes at least twice. -/
theorem two_le_card_changes {g : ZMod L → ZMod 2} (hg : ∃ i, g i ≠ g 0) :
    2 ≤ #{i | g i + g (i - 1) = 1} := by
  have h0 : ((#{i | g i + g (i - 1) = 1} : ℕ) : ZMod 2) = 0 := by
    rw [← sum_boole]
    have h1 : ∀ i, (if g i + g (i - 1) = 1 then (1 : ZMod 2) else 0) = g i + g (i - 1) := by
      intro i
      generalize g i + g (i - 1) = a
      revert a
      decide
    have hs : ∑ i, g (i - 1) = ∑ i, g i := Equiv.sum_comp (Equiv.subRight 1) g
    rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, hs, CharTwo.add_self_eq_zero]
  have h2 : #{i | g i + g (i - 1) = 1} ≠ 0 := fun h => by
    obtain ⟨i, hi⟩ := hg
    rw [card_eq_zero, filter_eq_empty_iff] at h
    refine hi (eq_zero_of_add_one g (fun c => ?_) i)
    have := h (mem_univ (c + 1))
    rw [add_sub_cancel_right] at this
    revert this
    generalize g (c + 1) = a
    generalize g c = b
    revert a b
    decide
  have h3 : 2 ∣ #{i | g i + g (i - 1) = 1} := (ZMod.natCast_eq_zero_iff _ _).1 h0
  omega

/-- Each row and each column that is not constant has two edges of the boundary. -/
theorem two_mul_card_add_le (x : Site L → ZMod 2) :
    2 * #{j | ∃ i, x (i, j) ≠ x (0, j)} + 2 * #{i | ∃ j, x (i, j) ≠ x (i, 0)} ≤
      #(support (faceBoundary x)) := by
  have h : #(support (faceBoundary x)) =
      ∑ j, #{i | x (i, j) + x (i - 1, j) = 1} + ∑ i, #{j | x (i, j) + x (i, j - 1) = 1} := by
    simp only [support, card_filter]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, sum_add_distrib]
    rw [add_comm, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
    simp [faceBoundary]
  rw [h]
  refine add_le_add ?_ ?_
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact (sum_le_sum fun j hj => two_le_card_changes (g := fun i => x (i, j))
      (mem_filter.1 hj).2).trans (sum_le_sum_of_subset (subset_univ _))
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact (sum_le_sum fun i hi => two_le_card_changes (g := fun j => x (i, j))
      (mem_filter.1 hi).2).trans (sum_le_sum_of_subset (subset_univ _))

/-- **Isoperimetric bound.**  A set of faces with `b` edges on its boundary separates at most
`L ^ 2 * b ^ 2 / 8` pairs. -/
theorem eight_mul_pairs_le (x : Site L → ZMod 2) :
    8 * pairs x ≤ L ^ 2 * #(support (faceBoundary x)) ^ 2 := by
  have hb := two_mul_card_add_le x
  set b := #(support (faceBoundary x))
  set R : Finset (ZMod L) := {j | ∃ i, x (i, j) ≠ x (0, j)} with hR
  set C : Finset (ZMod L) := {i | ∃ j, x (i, j) ≠ x (i, 0)} with hC
  have hk := card_add_card x
  have hp := pairs_eq x
  set k := #{f | x f = 1}
  set k' := #{f | x f ≠ 1}
  by_cases hfull : R.card = L ∨ C.card = L
  · have hbL : 2 * L ≤ b := by omega
    have h1 : 4 * (k * k') ≤ L ^ 2 * L ^ 2 := by
      rw [← hk]
      nlinarith [sq_nonneg ((k : ℤ) - k'), Nat.zero_le k]
    calc 8 * pairs x = 4 * (4 * (k * k')) := by rw [hp]; ring
      _ ≤ 4 * (L ^ 2 * L ^ 2) := Nat.mul_le_mul_left 4 h1
      _ = L ^ 2 * (2 * L) ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbL 2)
  · push Not at hfull
    have hex : ∀ S : Finset (ZMod L), S.card ≠ L → ∃ i, i ∉ S := fun S hS => by
      by_contra h
      push Not at h
      exact hS (by rw [eq_univ_iff_forall.2 h, card_univ, ZMod.card])
    obtain ⟨j₀, hj₀⟩ := hex R hfull.1
    obtain ⟨i₀, hi₀⟩ := hex C hfull.2
    simp only [hR, hC, mem_filter, mem_univ, true_and, not_exists, not_not] at hj₀ hi₀
    have hsub : ({f | x f ≠ x (i₀, j₀)} : Finset (Site L)) ⊆ C ×ˢ R := by
      rintro ⟨i, j⟩ hf
      rw [mem_filter] at hf
      rw [mem_product]
      constructor
      · by_contra h
        simp only [hC, mem_filter, mem_univ, true_and, not_exists, not_not] at h
        exact hf.2 (by rw [h j, ← h j₀, hj₀ i, hj₀ i₀])
      · by_contra h
        simp only [hR, mem_filter, mem_univ, true_and, not_exists, not_not] at h
        exact hf.2 (by rw [h i, ← h i₀, hi₀ j, hi₀ j₀])
    have hcard := card_le_card hsub
    rw [card_product] at hcard
    have h2 : pairs x ≤ 2 * (#{f | x f ≠ x (i₀, j₀)} * L ^ 2) := by
      rw [hp]
      refine Nat.mul_le_mul_left 2 ?_
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x (i₀, j₀)) with h | h
      · have : #{f | x f ≠ x (i₀, j₀)} = k := by
          refine congrArg card (filter_congr fun f _ => ?_)
          rw [h]
          generalize x f = a
          revert a
          decide
        rw [this]
        exact Nat.mul_le_mul_left _ (by omega)
      · rw [h, mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
    have h3 : 16 * (C.card * R.card) ≤ b ^ 2 := by
      refine le_trans ?_ (Nat.pow_le_pow_left hb 2)
      nlinarith [sq_nonneg ((C.card : ℤ) - R.card)]
    calc 8 * pairs x ≤ 8 * (2 * (#{f | x f ≠ x (i₀, j₀)} * L ^ 2)) := Nat.mul_le_mul_left 8 h2
      _ ≤ 8 * (2 * (C.card * R.card * L ^ 2)) := by gcongr
      _ = L ^ 2 * (16 * (C.card * R.card)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3

/-- Four times the separated pairs are at most half of all pairs, counted eight times. -/
theorem eight_mul_pairs_le_four_mul (x : Site L → ZMod 2) : 8 * pairs x ≤ 4 * L ^ 4 := by
  have h : 4 * (#{f | x f = 1} * #{f | x f ≠ 1}) ≤ L ^ 2 * L ^ 2 := by
    rw [← card_add_card x]
    nlinarith [sq_nonneg ((#{f | x f = 1} : ℤ) - #{f | x f ≠ 1})]
  rw [pairs_eq]
  nlinarith

/-- A closed trail of fewer than `L` edges bounds a set of faces. -/
theorem exists_faceBoundary_eq_chain {v : Site L} {l : List (Edge L)} (h : IsWalk src tgt v l v)
    (hl : l.Nodup) (hL : l.length < L) : ∃ y, faceBoundary y = chain l.toFinset := by
  have hz := isCycle_iff_boundary_eq_zero.1 (h.isCycle hl)
  refine exists_faceBoundary_eq hz fun b => ?_
  obtain ⟨c, hc⟩ : ∃ c : ZMod L, c ∉ l.toFinset.image fun e => coord b e.1 := by
    by_contra hcon
    push Not at hcon
    have h1 := card_image_le (s := l.toFinset) (f := fun e => coord b e.1)
    rw [eq_univ_iff_forall.2 hcon, card_univ, ZMod.card] at h1
    exact absurd (h1.trans (List.toFinset_card_le l)) (not_le.2 hL)
  rw [← winding_eq hz b c]
  refine sum_eq_zero fun e _ => ?_
  by_cases he : e ∈ l.toFinset
  · rw [seam, if_neg fun h' => hc (mem_image.2 ⟨e, he, h'.2⟩), mul_zero]
  · rw [chain, if_neg he, zero_mul]

open scoped Classical in
/-- The squares of the lengths of the closed trails of at least four edges inside a set of edges,
summed over their starting points. -/
noncomputable def trailSquares (S : Finset (Edge L)) : ℕ :=
  ∑ v, ∑ p ∈ trails src tgt v v with 4 ≤ p.length ∧ p.toFinset ⊆ S, p.length ^ 2

/-- More edges hold more closed trails. -/
theorem trailSquares_mono {S T : Finset (Edge L)} (h : S ⊆ T) : trailSquares S ≤ trailSquares T :=
  sum_le_sum fun _ _ => sum_le_sum_of_subset fun p hp => by
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.trans h⟩

/-- Taking out a closed trail takes out the square of its length. -/
theorem trailSquares_sdiff_add_le {S : Finset (Edge L)} {v : Site L} {l : List (Edge L)}
    (h : IsWalk src tgt v l v) (hl : l.Nodup) (hS : l.toFinset ⊆ S) (h4 : 4 ≤ l.length) :
    trailSquares (S \ l.toFinset) + l.length ^ 2 ≤ trailSquares S := by
  classical
  have hv : ∑ p ∈ trails src tgt v v with 4 ≤ p.length ∧ p.toFinset ⊆ S \ l.toFinset, p.length ^ 2 +
      l.length ^ 2 ≤ ∑ p ∈ trails src tgt v v with 4 ≤ p.length ∧ p.toFinset ⊆ S, p.length ^ 2 := by
    have hnot : l ∉ (trails src tgt v v).filter
        fun p => 4 ≤ p.length ∧ p.toFinset ⊆ S \ l.toFinset := fun hmem => by
      have h1 := (mem_filter.1 hmem).2.2
      have h2 : l ≠ [] := by
        rintro rfl
        simp at h4
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil l h2
      exact (mem_sdiff.1 (h1 (List.mem_toFinset.2 he))).2 (List.mem_toFinset.2 he)
    rw [add_comm, ← sum_insert (f := fun p : List (Edge L) => p.length ^ 2) hnot]
    refine sum_le_sum_of_subset fun p hp => ?_
    rcases mem_insert.1 hp with rfl | hp
    · exact mem_filter.2 ⟨mem_trails.2 ⟨hl, h⟩, h4, hS⟩
    · rw [mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1, hp.2.2.trans sdiff_subset⟩
  unfold trailSquares
  rw [← add_sum_erase univ _ (mem_univ v), ← add_sum_erase univ _ (mem_univ v), add_right_comm]
  refine add_le_add hv (sum_le_sum fun w _ => sum_le_sum_of_subset fun p hp => ?_)
  rw [mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.trans sdiff_subset⟩

/-- **Cutting the boundary into closed trails.**  If no closed trail inside the boundary of a set of
faces has `L` edges, the number of separated pairs is at most `L ^ 2 / 8` times the sum of the
squares of the lengths of the closed trails. -/
theorem pairs_le_trailSquares (hL : 2 ≤ L) (x : Site L → ZMod 2)
    (hx : ∀ v, ∀ l : List (Edge L), IsWalk src tgt v l v → l.Nodup →
      l.toFinset ⊆ support (faceBoundary x) → l.length < L) :
    8 * pairs x ≤ L ^ 2 * trailSquares (support (faceBoundary x)) := by
  generalize hn : #(support (faceBoundary x)) = n
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  set S := support (faceBoundary x) with hSdef
  have hcyc : IsCycle src tgt S := by
    rw [isCycle_iff_boundary_eq_zero, hSdef, chain_support]
    exact boundary_faceBoundary x
  rcases S.eq_empty_or_nonempty with h0 | hne
  · have := eight_mul_pairs_le x
    rw [← hSdef, h0, card_empty] at this
    exact (this.trans_eq (by ring)).trans (Nat.zero_le _)
  obtain ⟨v, l, hw, hl, hsub, hlne⟩ := hcyc.exists_closed_trail hne
  obtain ⟨y, hy⟩ := exists_faceBoundary_eq_chain hw hl (hx v l hw hl hsub)
  have hsupp : support (faceBoundary (x + y)) = S \ l.toFinset := by
    rw [faceBoundary_add, hy, ← chain_support (faceBoundary x), ← hSdef, ← chain_symmDiff,
      support_chain, symmDiff_def, sdiff_eq_empty_iff_subset.2 hsub]
    exact union_empty _
  have hlt : #(S \ l.toFinset) < n := by
    rw [← hn]
    exact card_lt_card (sdiff_ssubset hsub ((List.toFinset_nonempty_iff l).2 hlne))
  have h1 := ih _ hlt (x + y)
    (fun w p hp hp' hps => hx w p hp hp' (hps.trans (hsupp.trans_subset sdiff_subset)))
    (by rw [hsupp])
  rw [hsupp] at h1
  have h2 := eight_mul_pairs_le y
  rw [hy, support_chain, List.toFinset_card_of_nodup hl] at h2
  have h3 : pairs x ≤ pairs (x + y) + pairs y := by
    have := pairs_add_le (x + y) y
    rwa [add_assoc, ZModModule.add_self, add_zero] at this
  by_cases h4 : 4 ≤ l.length
  · have h5 := Nat.mul_le_mul_left (L ^ 2) (trailSquares_sdiff_add_le hw hl hsub h4)
    rw [mul_add] at h5
    omega
  · have h5 := Nat.mul_le_mul_left (L ^ 2) (trailSquares_mono (sdiff_subset (s := S)
      (t := l.toFinset)))
    have h6 : pairs y = 0 := by
      by_contra h0
      have hk := card_add_card y
      have hp := pairs_eq y
      set k := #{f | y f = 1}
      set k' := #{f | y f ≠ 1}
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) fun h => h0 (by simp [hp, h])
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (n := k') fun h => h0 (by simp [hp, h])
      have h7 : l.length ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h8 := h2.trans (Nat.mul_le_mul_left (L ^ 2) h7)
      have h9 : 2 ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hL 2
      rw [hp, ha, hb] at h8
      rw [ha, hb] at hk
      have : a + b + 1 ≤ a.succ * b.succ := by
        simp only [Nat.succ_eq_add_one]
        nlinarith [Nat.zero_le (a * b)]
      omega
    omega

end FurtherNotions.ToricCode
