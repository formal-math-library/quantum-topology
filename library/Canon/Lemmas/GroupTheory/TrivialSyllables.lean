/-
Cyclic alternating products equal to one.
-/
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Nat.Periodic

/-!
# Cyclic words that are trivial

A cyclic alternating product in a free product that equals one has at least two trivial syllables.
A cyclic product `∏ x ^ k i * t ^ ±1` in the free group on `x` and `t` that equals one has at
least two pinches: places where the exponent of `x` vanishes between opposite powers of `t`. As
signs change in pairs, both turns of the sign then occur.

These are the algebraic forms of “an inessential curve has two outermost arcs” and “two waves”.

## Main results

* `Monoid.CoprodI.exists_two_syllables_eq_one`
* `FreeGroup.exists_two_pinches`
-/

open Function

namespace Monoid.CoprodI

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- A nonempty alternating product of nontrivial syllables is not one. -/
theorem listProd_ne_one {L : List (Σ i, G i)} (hL : L ≠ []) (h1 : ∀ l ∈ L, l.2 ≠ 1)
    (hch : L.IsChain fun l l' => l.1 ≠ l'.1) : (L.map fun l => of l.2).prod ≠ 1 := by
  classical
  intro h
  have e : Word.equiv.symm (⟨L, h1, hch⟩ : Word G) = Word.equiv.symm Word.empty := by
    show Word.prod _ = Word.prod _
    rw [Word.prod_empty]
    exact h
  exact hL (congrArg Word.toList (Word.equiv.symm.injective e))

/-- A cyclic alternating product equal to one has at least two trivial syllables. -/
theorem exists_two_syllables_eq_one {n : ℕ} (hn : 2 ≤ n) (s : ℕ → Σ i, G i)
    (hper : Periodic s n) (halt : ∀ k, (s k).1 ≠ (s (k + 1)).1)
    (h : ((List.range n).map fun k => of (s k).2).prod = 1) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧ (s i).2 = 1 ∧ (s j).2 = 1 := by
  by_contra! hne
  -- all syllables are nontrivial after the first one of a rotation
  obtain ⟨c, hc, hrest⟩ : ∃ c < n, ∀ k < n, k ≠ c → (s k).2 ≠ 1 := by
    by_cases hex : ∃ c < n, (s c).2 = 1
    · obtain ⟨c, hc, hc1⟩ := hex
      exact ⟨c, hc, fun k hk hkc hk1 => hne k c hk hc hkc hk1 hc1⟩
    · push Not at hex
      exact ⟨0, by omega, fun k hk _ => hex k hk⟩
  set f : ℕ → CoprodI G := fun k => of (s k).2
  have hmap : ((List.range n).map f).rotate c = (List.range n).map fun k => f ((c + k) % n) := by
    refine List.ext_getElem (by simp) fun k _ hk => ?_
    simp [List.getElem_rotate, Nat.add_comm]
  have hrot := List.prod_rotate_eq_one_of_prod_eq_one h c
  rw [hmap] at hrot
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map] at hrot
  set L : List (Σ i, G i) := (List.range m).map fun k => s (c + 1 + k)
  have hsk : ∀ k, s (k % (m + 1)) = s k := fun k => hper.map_mod_nat k
  have hfs : ∀ k, f (k % (m + 1)) = of (s k).2 := fun k =>
    congrArg (fun l : Σ i, G i => of l.2) (hsk k)
  have hL : ((List.range m).map ((fun k => f ((c + k) % (m + 1))) ∘ Nat.succ)).prod =
      (L.map fun l => of l.2).prod := by
    simp only [L, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
    simp only [comp_apply, hfs, Nat.succ_eq_add_one]
    rw [show c + (k + 1) = c + 1 + k by omega]
  have h1 : ∀ l ∈ L, l.2 ≠ 1 := by
    intro l hl
    simp only [L, List.mem_map, List.mem_range] at hl
    obtain ⟨k, hk, rfl⟩ := hl
    have := hrest ((c + 1 + k) % (m + 1)) (Nat.mod_lt _ (by omega)) (by
      intro e
      rcases lt_or_ge (c + 1 + k) (m + 1) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at e; omega
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at e; omega)
    rwa [hsk] at this
  have hch : L.IsChain fun l l' => l.1 ≠ l'.1 := by
    simp only [L]
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.getElem_map, List.getElem_range]
    rw [← Nat.add_assoc]
    exact halt _
  have hLne : L ≠ [] := by
    simp only [L, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  rw [hL] at hrot
  -- if the first syllable is trivial, the rest is reduced
  by_cases h0 : (s c).2 = 1
  · have hf : f ((c + 0) % (m + 1)) = 1 := by
      rw [Nat.add_zero, hfs, h0, map_one]
    rw [hf, one_mul] at hrot
    exact listProd_ne_one hLne h1 hch hrot
  · refine listProd_ne_one (L := s c :: L) (by simp) (fun l hl => ?_) ?_ ?_
    · rcases List.mem_cons.1 hl with rfl | hl
      exacts [h0, h1 l hl]
    · refine hch.cons_of_ne_nil hLne ?_
      simp only [L, List.head_map, List.head_range, Nat.add_zero]
      exact halt c
    · rw [List.map_cons, List.prod_cons, ← hrot, Nat.add_zero, Nat.mod_eq_of_lt hc]

end Monoid.CoprodI

namespace FreeGroup

/-- The letters of a segment `x ^ k * t ^ ±1`, with `false` for `x` and `true` for `t`. -/
private def segment (a : ℤ × Bool) : List (Bool × Bool) :=
  List.replicate a.1.natAbs (false, decide (0 ≤ a.1)) ++ [(true, a.2)]

private theorem mk_replicate_eq_zpow (k : ℤ) :
    mk (List.replicate k.natAbs (false, decide (0 ≤ k))) = (of false : FreeGroup Bool) ^ k := by
  have hmk : ∀ (m : ℕ) (b : Bool), mk (List.replicate m (false, b)) =
      (mk [(false, b)] : FreeGroup Bool) ^ m := by
    intro m b
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', ← ih, mul_mk]; rfl
  rcases le_or_gt 0 k with hk | hk
  · rw [hmk, decide_eq_true hk, show mk [(false, true)] = of false from rfl, ← zpow_natCast,
      Int.natAbs_of_nonneg hk]
  · rw [hmk, decide_eq_false (not_le.2 hk), show mk [(false, false)] = (of false)⁻¹ from rfl,
      inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    omega

private theorem mk_flatMap_segment (L : List (ℤ × Bool)) :
    mk (L.flatMap segment) =
      (L.map fun a => (of false : FreeGroup Bool) ^ a.1 * mk [(true, a.2)]).prod := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_cons, List.prod_cons, ← mul_mk, ← ih, segment, ← mul_mk,
      mk_replicate_eq_zpow]

/-- A product of segments without pinches is reduced. -/
private theorem isReduced_flatMap_segment : ∀ (L : List (ℤ × Bool)),
    (L.IsChain fun a b => b.1 = 0 → a.2 = b.2) → IsReduced (L.flatMap segment)
  | [], _ => List.isChain_nil
  | a :: L, h => by
    have hseg : IsReduced (segment a) := by
      refine List.isChain_append.2 ⟨List.isChain_replicate_of_rel _ fun _ => rfl,
        List.isChain_singleton _, fun x hx y hy e => ?_⟩
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      have hxf := List.eq_of_mem_replicate (List.mem_of_mem_getLast? hx)
      subst hy hxf
      simp at e
    rw [List.flatMap_cons]
    refine List.isChain_append.2
      ⟨hseg, isReduced_flatMap_segment L h.tail, fun x hx y hy e => ?_⟩
    simp only [segment, List.getLast?_concat, Option.mem_some_iff] at hx
    subst hx
    cases L with
    | nil => simp at hy
    | cons b L =>
      rw [List.flatMap_cons, List.head?_append] at hy
      have hy' : y ∈ (segment b).head? := by
        simpa [segment, List.head?_append] using hy
      rcases eq_or_ne b.1 0 with hb | hb
      · simp only [segment, hb, Int.natAbs_zero, List.replicate_zero, List.nil_append,
          List.head?_cons, Option.mem_some_iff] at hy'
        subst hy'
        exact (List.isChain_cons_cons.1 h).1 hb
      · have hhead := List.mem_of_mem_head? (l := List.replicate b.1.natAbs
          (false, decide (0 ≤ b.1))) (a := y) (by
          simpa [segment, List.head?_append, List.head?_replicate, hb] using hy')
        rw [List.eq_of_mem_replicate hhead] at e
        simp at e

/-- A cyclic product `∏ x ^ k i * t ^ ±1` equal to one has at least two pinches. -/
theorem exists_two_pinches {n : ℕ} (hn : 0 < n) (k : ℕ → ℤ) (ε : ℕ → Bool) (hk : Periodic k n)
    (hε : Periodic ε n)
    (h : ((List.range n).map fun i => (of false : FreeGroup Bool) ^ k i * mk [(true, ε i)]).prod
      = 1) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧ (k (i + 1) = 0 ∧ ε i ≠ ε (i + 1)) ∧
      (k (j + 1) = 0 ∧ ε j ≠ ε (j + 1)) := by
  by_contra! hne
  obtain ⟨c, hc, hrest⟩ : ∃ c < n, ∀ i < n, i ≠ c → k (i + 1) = 0 → ε i = ε (i + 1) := by
    by_cases hex : ∃ c < n, k (c + 1) = 0 ∧ ε c ≠ ε (c + 1)
    · obtain ⟨c, hc, hc1⟩ := hex
      refine ⟨c, hc, fun i hi hic hi0 => ?_⟩
      by_contra hi1
      exact hc1.2 (hne i c hi hc hic ⟨hi0, hi1⟩ hc1.1)
    · push Not at hex
      exact ⟨0, hn, fun i hi _ => hex i hi⟩
  set f : ℕ → FreeGroup Bool := fun i => (of false) ^ k i * mk [(true, ε i)]
  have hfper : ∀ i, f (i % n) = f i := fun i => by
    simp only [f, hk.map_mod_nat, hε.map_mod_nat]
  have hmap : ((List.range n).map f).rotate (c + 1) =
      ((List.range n).map fun i => (k (c + 1 + i), ε (c + 1 + i))).map
        fun a => (of false) ^ a.1 * mk [(true, a.2)] := by
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i _ hi => ?_
    simp only [List.getElem_rotate, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range, hfper, comp_apply, f]
    rw [Nat.add_comm i]
  have hrot := List.prod_rotate_eq_one_of_prod_eq_one h (c + 1)
  rw [hmap, ← mk_flatMap_segment] at hrot
  set L := (List.range n).map fun i => (k (c + 1 + i), ε (c + 1 + i))
  have hred : IsReduced (L.flatMap segment) := by
    refine isReduced_flatMap_segment L (List.isChain_iff_getElem.2 fun i hi h0 => ?_)
    simp only [L, List.length_map, List.length_range] at hi
    simp only [L, List.getElem_map, List.getElem_range] at h0 ⊢
    rw [← Nat.add_assoc] at h0 ⊢
    have := hrest ((c + 1 + i) % n) (Nat.mod_lt _ hn) (by
      intro e
      rcases lt_or_ge (c + 1 + i) n with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at e; omega
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at e; omega)
    rw [hε.map_mod_nat] at this
    have hsucc : ∀ {β : Type} {g : ℕ → β}, Periodic g n →
        g ((c + 1 + i) % n + 1) = g (c + 1 + i + 1) := fun hg => by
      rw [← hg.map_mod_nat, Nat.mod_add_mod, hg.map_mod_nat]
    rw [hsucc hk, hsucc hε] at this
    exact this h0
  have hw : (mk (L.flatMap segment)).toWord = L.flatMap segment := by
    rw [toWord_mk, hred.reduce_eq]
  rw [hrot, toWord_one] at hw
  have hmem : ((true, ε (c + 1 + 0)) : Bool × Bool) ∈ L.flatMap segment := by
    refine List.mem_flatMap.2 ⟨(k (c + 1 + 0), ε (c + 1 + 0)), ?_, by simp [segment]⟩
    exact List.mem_map.2 ⟨0, List.mem_range.2 hn, rfl⟩
  rw [← hw] at hmem
  exact List.not_mem_nil hmem

/-- The sign turns both ways on a cycle with one turn. -/
theorem exists_opposite_turns {n : ℕ} {ε : ℕ → Bool} (hn : 0 < n) (hε : Periodic ε n) {i : ℕ}
    (hi : ε i ≠ ε (i + 1)) : ∃ p q, p < n ∧ q < n ∧
      ε p = true ∧ ε (p + 1) = false ∧ ε q = false ∧ ε (q + 1) = true := by
  have key : ∀ b : Bool, ∃ p < n, ε p = b ∧ ε (p + 1) = !b := by
    intro b
    by_contra! hno
    have hstep : ∀ p, ε p = b → ε (p + 1) = b := by
      intro p hp
      have := hno (p % n) (Nat.mod_lt _ hn) (by rw [hε.map_mod_nat]; exact hp)
      rw [← hε.map_mod_nat, Nat.mod_add_mod, hε.map_mod_nat] at this
      revert this; cases ε (p + 1) <;> cases b <;> simp
    obtain ⟨p, hp⟩ : ∃ p, ε p = b := by
      rcases Bool.eq_or_eq_not (ε i) b with hb | hb
      · exact ⟨i, hb⟩
      · refine ⟨i + 1, ?_⟩
        revert hi hb; cases ε i <;> cases ε (i + 1) <;> cases b <;> simp
    have hall : ∀ m, ε (p + m) = b := by
      intro m
      induction m with
      | zero => exact hp
      | succ m ih => exact hstep _ ih
    have hconst : ∀ m, ε m = b := fun m => by
      have hle : p ≤ m + p * n := le_add_left (Nat.le_mul_of_pos_right p hn)
      have h' := hall (m + p * n - p)
      rw [Nat.add_sub_cancel' hle] at h'
      exact ((hε.nat_mul p) m).symm.trans h'
    exact hi (by rw [hconst, hconst])
  obtain ⟨p, hp, hp1, hp2⟩ := key true
  obtain ⟨q, hq, hq1, hq2⟩ := key false
  exact ⟨p, q, hp, hq, hp1, hp2, hq1, hq2⟩

end FreeGroup
