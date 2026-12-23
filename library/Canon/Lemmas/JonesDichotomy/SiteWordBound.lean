import Canon.Lemmas.JonesDichotomy.Route
import Canon.Lemmas.JonesDichotomy.SiteWord

/-!
# The letters of the braid word of a network

The braid word of a list of code operators on `B` blocks, at any point of the grid, is a word
on the generators of the braid group on `4 B` strands: its letters are below `4 B - 1`.

* A twist region of an operator of the block `x < B` stands at the generator `4 x` or
  `4 x + 1`.
* An equality or a disjunction needs two blocks, so `2 ≤ B`: the swaps of its route stand at
  positions `t` with `t + 1 < B` and have letters up to `4 t + 6`, and the gadget of the first
  two blocks has letters up to `4`.

## Main statements

* `JonesRep.Generic.lt_of_mem_siteNat`: a bound for the letters of the braid word of a site.
* `JonesRep.Generic.lt_of_mem_realNat_netSites`: the letters of the braid word of a network.
-/

namespace JonesRep.Generic

open JonesDichotomy

/-- The letters of the braid word of a site are below a bound `n` when the site is a swap at a
position `t` with `4 t + 6 < n`, or a twist region at a generator below `n`, or a full twist
and `2 < n`. -/
theorem lt_of_mem_siteNat {n : ℕ} (k : Fin 4 → ℕ) (s : Site)
    (h0 : s.1 = 0 → 4 * s.2.1 + 6 < n) (h1 : s.1 = 1 → s.2.1 < n) (h2 : s.1 = 2 → 2 < n) :
    ∀ a ∈ siteNat k s, a.1 < n := by
  obtain ⟨c, t, sg, v⟩ := s
  intro a ha
  fin_cases c
  · have ht : 4 * t + 6 < n := h0 rfl
    have hi : ∀ i ∈ [3, 2, 1, 0, 4, 3, 2, 1, 5, 4, 3, 2, 6, 5, 4, 3], i ≤ 6 := by decide
    change a ∈ swapNat t at ha
    unfold swapNat at ha
    rw [List.mem_map] at ha
    obtain ⟨i, hmem, rfl⟩ := ha
    have := hi i hmem
    change 4 * t + i < n
    omega
  · have ht : t < n := h1 rfl
    change a ∈ List.replicate (2 * k v) (t, sg) at ha
    rw [List.eq_of_mem_replicate ha]
    exact ht
  · have ht : 2 < n := h2 rfl
    have hi : ∀ i ∈ [0, 0, 1, 0, 0, 1, 2, 1, 0, 0, 1, 2], i ≤ 2 := by decide
    change a ∈ (List.replicate (k v) fullTwistInvNat).flatten at ha
    rw [List.mem_flatten] at ha
    obtain ⟨l, hl, ha⟩ := ha
    rw [List.eq_of_mem_replicate hl] at ha
    unfold fullTwistInvNat at ha
    rw [List.mem_map] at ha
    obtain ⟨i, hmem, rfl⟩ := ha
    have := hi i hmem
    change i < n
    omega

/-- **The letters of the braid word of a network.** The letters of the braid word of a list of
code operators on `B` blocks, at any point of the grid, are generators of the braid group on
`4 B` strands. -/
theorem lt_of_mem_realNat_netSites {B : ℕ} (ops : List CodeOp)
    (hops : ∀ op ∈ ops, op.2.1 < B ∧ (6 ≤ op.1.val → op.2.2 < B ∧ op.2.1 ≠ op.2.2))
    (k : Fin 4 → ℕ) : ∀ a ∈ realNat k (netSites B ops), a.1 < 4 * B - 1 := by
  intro a ha
  unfold realNat netSites at ha
  rw [List.mem_flatMap] at ha
  obtain ⟨s, hs, ha⟩ := ha
  rw [List.mem_flatMap] at hs
  obtain ⟨op, hop, hs⟩ := hs
  rw [List.mem_reverse] at hop
  obtain ⟨h1, h2⟩ := hops op hop
  obtain ⟨c, x, y⟩ := op
  change x < B at h1
  change 6 ≤ c.val → y < B ∧ x ≠ y at h2
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  -- a twist region of the block `x`
  have hone : ∀ (i : ℕ) (sg : Bool) (v : Fin 4), i ≤ 1 → s = (1, 4 * x + i, sg, v) →
      (s.1 = 0 → 4 * s.2.1 + 6 < 4 * B - 1) ∧ (s.1 = 1 → s.2.1 < 4 * B - 1) ∧
        (s.1 = 2 → 2 < 4 * B - 1) := by
    rintro i sg v hi rfl
    exact ⟨fun h => absurd h h10, fun _ => show 4 * x + i < 4 * B - 1 by omega,
      fun h => absurd h h12⟩
  -- the sites of an equality or a disjunction of the blocks `x ≠ y`
  have hroute : ∀ o : Bool, y < B → x ≠ y →
      s ∈ (routeSwaps B x y).map (fun t => ((0, t, true, 0) : Site)) ++ gadgetSites o ++
        ((routeSwaps B x y).map fun t => ((0, t, true, 0) : Site)).reverse →
      (s.1 = 0 → 4 * s.2.1 + 6 < 4 * B - 1) ∧ (s.1 = 1 → s.2.1 < 4 * B - 1) ∧
        (s.1 = 2 → 2 < 4 * B - 1) := by
    intro o hy hxy hs
    have hsw : ∀ t ∈ routeSwaps B x y, 4 * t + 6 < 4 * B - 1 := fun t ht => by
      have := succ_lt_of_mem_routeSwaps h1 hy ht
      omega
    simp only [List.mem_append, List.mem_reverse, List.mem_map, or_assoc] at hs
    rcases hs with ⟨t, ht, rfl⟩ | hs | ⟨t, ht, rfl⟩
    · exact ⟨fun _ => hsw t ht, fun h => absurd h h01, fun h => absurd h h02⟩
    · simp only [gadgetSites, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact ⟨fun h => absurd h h20, fun h => absurd h h21, fun _ => by omega⟩
      · exact ⟨fun h => absurd h h10, fun _ => show 3 < 4 * B - 1 by omega,
          fun h => absurd h h12⟩
      · exact ⟨fun h => absurd h h10, fun _ => show 2 < 4 * B - 1 by omega,
          fun h => absurd h h12⟩
      · exact ⟨fun h => absurd h h10, fun _ => show 4 < 4 * B - 1 by omega,
          fun h => absurd h h12⟩
      · exact ⟨fun h => absurd h h10, fun _ => show 3 < 4 * B - 1 by omega,
          fun h => absurd h h12⟩
    · exact ⟨fun _ => hsw t ht, fun h => absurd h h01, fun h => absurd h h02⟩
  have hs' : (s.1 = 0 → 4 * s.2.1 + 6 < 4 * B - 1) ∧ (s.1 = 1 → s.2.1 < 4 * B - 1) ∧
      (s.1 = 2 → 2 < 4 * B - 1) := by
    fin_cases c
    · exact hone 1 false 0 le_rfl (List.mem_singleton.1 hs)
    · exact hone 1 true 0 le_rfl (List.mem_singleton.1 hs)
    · exact hone 0 false 0 zero_le_one (List.mem_singleton.1 hs)
    · exact hone 0 true 1 zero_le_one (List.mem_singleton.1 hs)
    · exact hone 0 true 2 zero_le_one (List.mem_singleton.1 hs)
    · exact hone 1 true 3 le_rfl (List.mem_singleton.1 hs)
    · obtain ⟨hy, hxy⟩ := h2 (by decide)
      exact hroute false hy hxy hs
    · obtain ⟨hy, hxy⟩ := h2 (by decide)
      exact hroute true hy hxy hs
  exact lt_of_mem_siteNat k s hs'.1 hs'.2.1 hs'.2.2 a ha

end JonesRep.Generic
