import Canon.Lemmas.Dichromatic.FixedStates
import Canon.Lemmas.FurtherNotions.Band.CycleInversions
import Canon.Published3.Braid.ClosedBraidLongitude

/-!
# Loops of a braid word in the proofs

`Dichromatic.loopWord w k` is the product of the conjugators of a braid word along the strands of
the component through the slot `k`.  It is the official longitude of this component for the closure
of the braid that acts on the free group as `w` does, the class of the reversed word.

## Main results

* `Published3.Links.BlackboardLongitude.isStrandLongitude`: the conjugators of the strands are the
  official longitudes.
* `Published3.Links.BlackboardLongitude.loopWord_eq`: the words are the same.
-/

namespace Published3.Links.BlackboardLongitude

open Braid Published3.closedBraidLongitude

variable {n : ℕ}

/-- The braid that acts on the free group as the word does: the letters act one after the other,
the first letter first. -/
def braid (w : List (Fin (n - 1) × Bool)) : BraidGroup n :=
  BraidGroup.mk n (FreeGroup.mk w.reverse)

/-- The braid of a word with one more letter at the front. -/
theorem braid_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    braid (a :: w) = braid w * braid [a] := by
  rw [braid, braid, braid, List.reverse_cons, ← FreeGroup.mul_mk, map_mul]
  rfl

/-- The permutation of a letter. -/
theorem toPerm_braid_singleton (a : Fin (n - 1) × Bool) :
    BraidGroup.toPerm n (braid [a]) = BraidGroup.adjSwap n a.1 := by
  have h := strandPerm_eq_toPerm_inv [a]
  rw [strandPerm_cons, strandPerm_nil, one_mul] at h
  rw [braid, List.reverse_singleton, ← inv_inv (BraidGroup.toPerm n _), ← h]
  exact Equiv.swap_inv _ _

/-- The official representation of a letter. -/
theorem artinRepresentation_braid_singleton (a : Fin (n - 1) × Bool) (g : FreeGroup (Fin n)) :
    artinRepresentation n (braid [a]) g = artinLetterEquiv a g := by
  obtain ⟨i, b⟩ := a
  have hi : artinRepresentation n (BraidGroup.σ i) = artinLetterEquiv (i, true) :=
    BraidGroup.lift_σ _ _ _ i
  cases b
  · have h : braid [(i, false)] = (BraidGroup.σ i)⁻¹ := map_inv _ (FreeGroup.of i)
    rw [h, map_inv, hi]
    rfl
  · exact DFunLike.congr_fun hi g

/-- The official representation of a word. -/
theorem artinRepresentation_braid (w : List (Fin (n - 1) × Bool)) (g : FreeGroup (Fin n)) :
    artinRepresentation n (braid w) g = artinWordEquiv w g := by
  induction w generalizing g with
  | nil => exact DFunLike.congr_fun (map_one (artinRepresentation n)) g
  | cons a w ih =>
    rw [braid_cons, map_mul, MulAut.mul_apply, artinRepresentation_braid_singleton, ih,
      artinWordEquiv_cons]

/-- The conjugators of a letter are the longitudes of its strands. -/
theorem isStrandLongitude_singleton (a : Fin (n - 1) × Bool) (k : Fin n) :
    IsStrandLongitude (braid [a]) k (letterConjugator a k) := by
  refine ⟨?_, ?_⟩
  · rw [artinRepresentation_braid_singleton, toPerm_braid_singleton,
      artinLetterEquiv_of_eq_letterConjugator]
  · have hi := a.1.isLt
    let p : Fin n := ⟨a.1.val, by omega⟩
    let q : Fin n := ⟨a.1.val + 1, by omega⟩
    have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
    have hswap : BraidGroup.adjSwap n a.1 = Equiv.swap p q := rfl
    rw [toPerm_braid_singleton, hswap, letterConjugator]
    split_ifs with hb hk hk
    · obtain rfl : k = p := Fin.ext hk
      rw [Equiv.swap_apply_left, exponent, FreeGroup.lift_apply_of, Pi.mulSingle_eq_of_ne hpq]
    · exact map_one _
    · obtain rfl : k = q := Fin.ext hk
      rw [Equiv.swap_apply_right, exponent, map_inv, FreeGroup.lift_apply_of,
        Pi.mulSingle_eq_of_ne hpq.symm, inv_one]
    · exact map_one _

/-- The conjugators of a word are the longitudes of its strands. -/
theorem isStrandLongitude (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    IsStrandLongitude (braid w) k (strandConjugator w k) := by
  induction w generalizing k with
  | nil =>
    have h : (braid [] : BraidGroup n) = 1 := rfl
    simp [IsStrandLongitude, h]
  | cons a w ih =>
    have h := (isStrandLongitude_singleton a k).mul (β := braid w) (fun k => ⟨_, ih k⟩) (ih _)
    rwa [← braid_cons, artinRepresentation_braid, toPerm_braid_singleton] at h

/-- **The longitude of a component.** -/
theorem loopWord_eq (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    Dichromatic.loopWord w k = closedBraidLongitude (braid w) k := by
  have hperm : strandPerm w = BraidGroup.toPerm n (braid w) := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [strandPerm_cons, ih, braid_cons, map_mul, toPerm_braid_singleton]
  have hs : strandConjugator w = strand (braid w) := funext fun k =>
    (existsUnique_isStrandLongitude (braid w) k).unique (isStrandLongitude w k)
      (existsUnique_isStrandLongitude (braid w) k).choose_spec.1
  rw [Dichromatic.loopWord, closedBraidLongitude, ← List.range_map_iterate, List.map_map, hperm, hs,
    ← FurtherNotions.card_sameCycle]
  congr!

end Published3.Links.BlackboardLongitude
