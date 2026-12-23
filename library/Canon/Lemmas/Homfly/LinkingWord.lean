/-
The linking word as a rise and a descent of the first strand.
-/
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.SkeinUniqueness
import Canon.Lemmas.Homfly.LinkingCable

/-!
# The first strand goes around all the others

In the linking word the other strands go once around the first one, one after another.  The same
braid is that in which the first strand crosses all the others and comes back.

## Main definitions

* `Homfly.riseWord j`: the word by which the first strand crosses the `j` others.

## Main results

* `Homfly.mk_linkingWord`: the two braids agree.
-/

noncomputable section

namespace Homfly

open Braid BraidGroup

/-- The word by which the first strand crosses all the others. -/
def riseWord : (j : ℕ) → List (Fin (j + 1 - 1) × Bool)
  | 0 => []
  | j + 1 => (riseWord j).map liftLetter ++
      ([(Fin.last j, true)] : List (Fin (j + 1 + 1 - 1) × Bool))

/-- Pieces with one more strand. -/
theorem flatMap_map_castSucc {j : ℕ} (T : List (Option (Fin j × Bool)))
    (hT : ∀ t ∈ T, IsLinkingPiece t) :
    (T.map (Option.map (Prod.map Fin.castSucc id))).flatMap linkingPieceWord =
      (T.flatMap linkingPieceWord).map liftLetter := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append,
      ih fun u hu => hT u (List.mem_cons_of_mem _ hu)]
    congr 1
    cases t with
    | none =>
      have h : 0 < j := hT none (by simp)
      simp only [Option.map_none, linkingPieceWord, dif_pos h, dif_pos (Nat.succ_pos j)]
      rfl
    | some l => rfl

/-- The braid of a concatenation of words. -/
theorem mk_append {n : ℕ} (u w : List (Fin (n - 1) × Bool)) :
    mk n (FreeGroup.mk (u ++ w)) = mk n (FreeGroup.mk u) * mk n (FreeGroup.mk w) := by
  rw [← FreeGroup.mul_mk, map_mul]

/-- The braid relation, for two crossings in a row. -/
theorem conj_mul_self {G : Type*} [Group G] {p q c : G} (hc : Commute q c)
    (h : p * q * p = q * p * q) :
    q * (c⁻¹ * (p * p) * c * q⁻¹) = (p * c)⁻¹ * (q * q) * (p * c) := by
  have h1 : q * (p * p) * q⁻¹ = p⁻¹ * (q * q) * p := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc p⁻¹, mul_assoc p⁻¹, eq_inv_mul_iff_mul_eq]
    calc p * (q * (p * p)) = (p * q * p) * p := by simp only [mul_assoc]
      _ = (q * p * q) * p := by rw [h]
      _ = q * (p * q * p) := by simp only [mul_assoc]
      _ = q * (q * p * q) := by rw [h]
      _ = q * q * p * q := by simp only [mul_assoc]
  calc q * (c⁻¹ * (p * p) * c * q⁻¹) = (q * c⁻¹) * (p * p) * (c * q⁻¹) := by simp only [mul_assoc]
    _ = c⁻¹ * (q * (p * p) * q⁻¹) * c := by
      rw [hc.inv_right.eq, ← hc.inv_left.eq]; simp only [mul_assoc]
    _ = (p * c)⁻¹ * (q * q) * (p * c) := by rw [h1, mul_inv_rev]; simp only [mul_assoc]

/-- The last strand goes once around the first one. -/
theorem mk_encirclingPieces (k : ℕ) :
    mk (k + 2) (FreeGroup.mk ((encirclingPieces k).flatMap linkingPieceWord)) =
      (inclSucc (k + 1) (mk (k + 1) (FreeGroup.mk (riseWord k).reverse)))⁻¹ *
        (σ (n := k + 2) (Fin.last k) * σ (n := k + 2) (Fin.last k)) *
          inclSucc (k + 1) (mk (k + 1) (FreeGroup.mk (riseWord k).reverse)) := by
  induction k with
  | zero =>
    have h : mk 1 (FreeGroup.mk (riseWord 0).reverse) = 1 := rfl
    rw [h, map_one, inv_one, one_mul, mul_one]
    rfl
  | succ k ih =>
    have e : (encirclingPieces (k + 1)).flatMap linkingPieceWord =
        ([(Fin.last (k + 1), true)] : List (Fin (k + 1 + 1 + 1 - 1) × Bool)) ++
          (((encirclingPieces k).flatMap linkingPieceWord).map liftLetter ++
            ([(Fin.last (k + 1), false)] : List (Fin (k + 1 + 1 + 1 - 1) × Bool))) := by
      rw [encirclingPieces, List.flatMap_cons, List.flatMap_append,
        flatMap_map_castSucc _ (isLinkingPiece_encirclingPieces k)]
      rfl
    have e' : (riseWord (k + 1)).reverse =
        ([(Fin.last k, true)] : List (Fin (k + 1 + 1 - 1) × Bool)) ++
          (riseWord k).reverse.map liftLetter := by
      rw [riseWord, List.reverse_append, List.map_reverse]
      rfl
    rw [e, e', mk_append, mk_append, mk_append, mk_map_liftLetter, mk_map_liftLetter, ih]
    have hp : inclSucc (k + 2) (σ (n := k + 2) (Fin.last k)) =
        σ (n := k + 3) (Fin.last k).castSucc := inclSucc_σ _ _
    have := conj_mul_self (commute_σ_last_inclSucc_inclSucc (k + 1)
      (mk (k + 1) (FreeGroup.mk (riseWord k).reverse)))
      (σ_braid (n := k + 3) (i := (Fin.last k).castSucc) (j := Fin.last (k + 1)) rfl)
    rw [← hp] at this
    simp only [map_mul, map_inv] at this ⊢
    exact this

/-- **The linking word** is the braid in which the first strand crosses all the others and comes
back. -/
theorem mk_linkingWord (j : ℕ) : mk (j + 1) (FreeGroup.mk (linkingWord j)) =
    mk (j + 1) (FreeGroup.mk (riseWord j ++ (riseWord j).reverse)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [linkingWord, linkingPieces, List.flatMap_append, mk_append,
      flatMap_map_castSucc _ (isLinkingPiece_linkingPieces j), mk_map_liftLetter,
      mk_encirclingPieces, riseWord, List.reverse_append, ← List.map_reverse]
    change inclSucc (j + 1) (mk (j + 1) (FreeGroup.mk (linkingWord j))) * _ = _
    rw [ih]
    simp only [mk_append, mk_map_liftLetter, map_mul, mul_assoc, mul_inv_cancel_left]
    rfl

end Homfly
