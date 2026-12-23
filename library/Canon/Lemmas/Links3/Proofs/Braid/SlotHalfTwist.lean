/-
The word of the half twist of the first slots represents the Garside element of the first strands.
-/
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.HalfTwist

/-!
# Words of half twists and the Garside element

`FloerLinks.GrigsbyNi.Twisting.halfTwistWord m b n` is a word on `m` slots in which the first `n`
of them cross each other once, in the positive sense for `b = true` and in the negative one for
`b = false`.  It represents the official Garside element `Braid.garside`, the positive half twist of
all strands, or its inverse: on all slots for `n = m`, and on the first `n` of them, beside
`m - n` straight strands, for `n ≤ m`.

## Main results

* `Published3.Links.HalfTwistWord.mk_halfTwistWord`: the half twist of all slots.
* `Published3.Links.HalfTwistWord.mk_halfTwistWord_of_le`: the half twist of the first slots.
-/

open Braid Garside FloerLinks.GrigsbyNi.Twisting

namespace Published3.Links.HalfTwistWord

variable {m n : ℕ}

/-- In a group, the inverses of a family with the braid relations have the inverse half twist. -/
theorem inv_halfTwist {G : Type*} [Group G] {s : ℕ → G} (h : ArtinFamily s m) {k : ℕ}
    (hk : k ≤ m) : (halfTwist s k)⁻¹ = halfTwist (fun i => (s i)⁻¹) k := by
  have hd : ∀ j, (descProd s j)⁻¹ = ascProd (fun i => (s i)⁻¹) j := fun j => by
    induction j with
    | zero => exact inv_one
    | succ j ih => rw [descProd_succ, mul_inv_rev, ih, ascProd_succ]
  induction k with
  | zero => exact inv_one
  | succ k ih => rw [h.halfTwist_succ_eq_mul_descProd hk, mul_inv_rev, hd, ih (by omega),
      halfTwist_succ]

/-- The word of a run represents an ascending product of generators or of their inverses. -/
theorem mk_runWord (b : Bool) {j : ℕ} (hj : j ≤ m - 1) :
    BraidGroup.mk m (FreeGroup.mk (runWord m b j)) =
      ascProd (fun i => bif b then BraidGroup.σNat m i else (BraidGroup.σNat m i)⁻¹) j := by
  induction j with
  | zero => exact map_one _
  | succ j ih =>
    rw [runWord_succ b (show j < m - 1 by omega), ← FreeGroup.mul_mk, map_mul, ih (by omega),
      ascProd_succ, BraidGroup.σNat_of_lt (show j < m - 1 by omega)]
    congr 1
    cases b
    · exact (map_inv (BraidGroup.mk m) (FreeGroup.of _)).symm ▸ rfl
    · rfl

/-- **The half twist of all slots**: its word represents the Garside element, and with negative
crossings the inverse of the Garside element. -/
theorem mk_halfTwistWord (m : ℕ) (b : Bool) :
    BraidGroup.mk m (FreeGroup.mk (halfTwistWord m b m)) =
      bif b then garside m else (garside m)⁻¹ := by
  have key : ∀ k ≤ m - 1, BraidGroup.mk m (FreeGroup.mk (halfTwistWord m b (k + 1))) =
      halfTwist (fun i => bif b then BraidGroup.σNat m i else (BraidGroup.σNat m i)⁻¹) k := by
    intro k hk
    induction k with
    | zero => exact map_one _
    | succ k ih =>
      rw [halfTwistWord, ← FreeGroup.mul_mk, map_mul, ih (by omega), mk_runWord b hk,
        halfTwist_succ]
  have h : BraidGroup.mk m (FreeGroup.mk (halfTwistWord m b m)) =
      halfTwist (fun i => bif b then BraidGroup.σNat m i else (BraidGroup.σNat m i)⁻¹)
        (m - 1) := by
    rcases m with - | m
    · exact map_one _
    · exact key m le_rfl
  rw [h, garside_eq_halfTwist]
  cases b
  · exact (inv_halfTwist (artinFamily_σNat m) le_rfl).symm
  · rfl

/-- **The half twist of the first slots**: the word of the half twist of the first `n` of `m` slots
represents the Garside element of the first `n` strands, or its inverse, beside `m - n` straight
strands. -/
theorem mk_halfTwistWord_of_le (b : Bool) (h : n ≤ m) :
    BraidGroup.mk m (FreeGroup.mk (halfTwistWord m b n)) =
      BraidGroup.shiftHom 0 ((zero_add n).trans_le h)
        (bif b then garside n else (garside n)⁻¹) := by
  have hr : ∀ j ≤ n - 1, BraidGroup.mk m (FreeGroup.mk (runWord m b j)) =
      BraidGroup.shiftHom 0 ((zero_add n).trans_le h)
        (BraidGroup.mk n (FreeGroup.mk (runWord n b j))) := by
    intro j hj
    rw [← mk_map_shiftLetter]
    congr 2
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [runWord_succ b (show j < m - 1 by omega), runWord_succ b (show j < n - 1 by omega),
        List.map_append, ih (by omega)]
      congr 1
      simp [shiftLetter]
  have key : ∀ k ≤ n, BraidGroup.mk m (FreeGroup.mk (halfTwistWord m b k)) =
      BraidGroup.shiftHom 0 ((zero_add n).trans_le h)
        (BraidGroup.mk n (FreeGroup.mk (halfTwistWord n b k))) := by
    intro k hk
    induction k with
    | zero =>
      exact (map_one (BraidGroup.mk m)).trans
        ((congrArg _ (map_one (BraidGroup.mk n))).trans (map_one _)).symm
    | succ k ih =>
      rw [halfTwistWord, halfTwistWord, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
        map_mul, ih (by omega), hr k (by omega)]
  rw [key n le_rfl, mk_halfTwistWord]

end Published3.Links.HalfTwistWord
