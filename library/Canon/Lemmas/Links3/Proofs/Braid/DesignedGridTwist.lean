import Canon.Braid.FundamentalBraid
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Dowlin.DesignedGrid.Word

/-!
# The half twist on the left of a designed grid

The closing arcs of the designed grid of a braid word come down in the word
`Grid.BraidGrid.twist m`, a list of natural numbers with signs.  It is a word for the fundamental
braid on `m` strands.

## Main results

* `Published3.Links.DesignedGridTwist.lt_of_mem_twist`: all letters are generators.
* `Published3.Links.DesignedGridTwist.mk_twist`: the braid of the word is the fundamental braid.
-/

open Braid Grid Grid.BraidGrid

namespace Published3.Links.DesignedGridTwist

/-- All letters of the half twist are generators of the braid group, and none is an inverse. -/
theorem lt_of_mem_twist {m : ℕ} {l : ℕ × Bool} (hl : l ∈ twist m) : l.1 < m - 1 ∧ l.2 = true := by
  simp only [twist, List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_range,
    true_and] at hl
  obtain ⟨k, a, ha, rfl⟩ := hl
  exact ⟨by simp only; omega, rfl⟩

/-- The word of the half twist with its letters read as numbers of generators is the half twist
itself: no letter is dropped. -/
theorem map_finWord_twist (m : ℕ) :
    (finWord m (twist m)).map (fun l => (l.1.val, l.2)) = twist m := by
  rw [finWord, List.map_filterMap]
  refine (List.filterMap_congr fun l hl => ?_).trans List.filterMap_some
  simp [(lt_of_mem_twist hl).1]

/-- The braid of a word without inverses is the product of its generators. -/
theorem mk_eq_prod {m : ℕ} (w : List (Fin (m - 1) × Bool)) (hw : ∀ l ∈ w, l.2 = true) :
    BraidGroup.mk m (FreeGroup.mk w) = (w.map fun l => BraidGroup.σNat m l.1.val).prod := by
  induction w with
  | nil => exact map_one _
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ← ih fun l hl => hw l (List.mem_cons_of_mem a hl),
      BraidGroup.σNat_val, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
    obtain ⟨i, b⟩ := a
    obtain rfl : b = true := hw (i, b) List.mem_cons_self
    rfl

/-- The product of the letters of the half twist, block by block. -/
theorem prod_map_twist {M : Type*} [Monoid M] (s : ℕ → M) (m : ℕ) :
    ((twist m).map fun l => s l.1).prod = Garside.halfTwistDesc s (m - 1) := by
  have hblock (k : ℕ) : (((List.range (m - 1 - k)).map fun a => (m - 1 - 1 - a, true)).map
      fun l : ℕ × Bool => s l.1).prod =
        Garside.descProd (fun i => s (i + k)) (m - 1 - k) := by
    rw [← prod_reverse_range'_eq_descProd, List.map_map]
    refine congrArg List.prod (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
    simp only [List.length_map, List.length_range] at h₁
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_reverse,
      List.getElem_range', List.length_range']
    congr 1
    omega
  have hsplit : ((twist m).map fun l => s l.1).prod =
      ((List.range m).map fun k => Garside.descProd (fun i => s (i + k)) (m - 1 - k)).prod := by
    rw [twist, List.map_flatMap, List.flatMap_def, List.prod_flatten,
      ← List.map_coe_finRange_eq_range, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun k _ => hblock k)
  rw [hsplit, halfTwistDesc_eq_prod]
  cases m with
  | zero => rfl
  | succ m =>
    rw [List.range_succ, List.map_append, List.prod_append, Nat.add_sub_cancel]
    simp [Garside.descProd]

/-- **The half twist of the designed grid** is a word for the fundamental braid. -/
theorem mk_twist (m : ℕ) :
    BraidGroup.mk m (FreeGroup.mk (finWord m (twist m))) = fundamentalBraid m := by
  have h1 : ∀ l ∈ finWord m (twist m), l.2 = true := fun l hl => by
    have h := List.mem_map_of_mem (f := fun l : Fin (m - 1) × Bool => (l.1.val, l.2)) hl
    rw [map_finWord_twist] at h
    exact (lt_of_mem_twist h).2
  have h2 : (finWord m (twist m)).map (fun l => BraidGroup.σNat m l.1.val) =
      (twist m).map fun l => BraidGroup.σNat m l.1 := by
    conv_rhs => rw [← map_finWord_twist m, List.map_map]
    rfl
  rw [mk_eq_prod _ h1, h2, prod_map_twist, ← garside_eq_halfTwistDesc]
  exact garside_eq_prod_ascending m

end Published3.Links.DesignedGridTwist
