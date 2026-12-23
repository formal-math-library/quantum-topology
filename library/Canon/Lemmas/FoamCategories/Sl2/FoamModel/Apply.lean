/-
The operators of elementary foams between other colourings.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Action

/-!
# Elementary foams between other colourings

The values of the operators of the elementary foams on the colourings of whiskered ladders, and of
closing and opening a rung labelled `2`.
-/

noncomputable section

namespace FoamCat.Sl2.Colouring

open PresentedBicategory

variable {m : ℕ} {K : Type*} [Field K] {x : Bool → K} {a b : Step m} {p q : Bool}
  {R M N : Colouring m} {u v : ℕ} {pre post : List (Colouring m)}

/-- The two variables differ, so the differences are invertible. -/
theorem diff_ne_zero (hx : x false ≠ x true) (p : Bool) : diff x p ≠ 0 := by
  cases p
  · exact sub_ne_zero.2 hx
  · exact sub_ne_zero.2 hx.symm

/-- The difference of the other pigment is opposite. -/
theorem diff_not (p : Bool) : diff x (!p) = -diff x p := by
  simp [diff]

/-- When the variables are opposite, so are those of a pigment and the other one. -/
theorem var_not (hs : x false + x true = 0) (p : Bool) : x (!p) = -x p := by
  cases p
  · exact eq_neg_of_add_eq_zero_right hs
  · exact eq_neg_of_add_eq_zero_left hs

/-- A dot on an upright between other colourings. -/
theorem labelOp_dot_piece (j : Fin m) (hpre : pre.length = u) (hpost : post.length = v) :
    labelOp (pieceOp x) u v (.dot j) (Finsupp.single (pre ++ [R] ++ post) 1) =
      dotValue x R j • Finsupp.single (pre ++ [R] ++ post) 1 := by
  rw [labelOp_single_context _ _ hpre hpost, pieceOp, map_smul, embed_single]

/-- The parameter between other colourings. -/
theorem labelOp_param (hpre : pre.length = u) (hpost : post.length = v) :
    labelOp (pieceOp x) u v (Piece.param : Piece m _ _) (Finsupp.single (pre ++ [R] ++ post) 1) =
      x false ^ 2 • Finsupp.single (pre ++ [R] ++ post) 1 := by
  rw [labelOp_single_context _ _ hpre hpost, pieceOp, map_smul, embed_single]

/-- A dot on a rung between other colourings. -/
theorem labelOp_rungDot (hp : CanMove a p R) (hM : M = move a p R) (hpre : pre.length = u)
    (hpost : post.length = v) :
    labelOp (pieceOp x) u v (.rungDot a) (Finsupp.single (pre ++ [M, R] ++ post) 1) =
      x p • Finsupp.single (pre ++ [M, R] ++ post) 1 := by
  subst hM
  rw [labelOp_single_context _ _ hpre hpost, pieceOp_rungDot hp, map_smul, embed_single]

/-- A creation between other colourings. -/
theorem labelOp_create (R : Colouring m) (hpre : pre.length = u) (hpost : post.length = v) :
    labelOp (pieceOp x) u v (.create a) (Finsupp.single (pre ++ [R] ++ post) 1) =
      ∑ p, if CanMove a.reverse p R then createCoeff x a p R •
        Finsupp.single (pre ++ [R, move a.reverse p R, R] ++ post) 1 else 0 := by
  rw [labelOp_single_context _ _ hpre hpost, pieceOp, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [apply_ite (embed K pre post), map_smul, embed_single, map_zero]

/-- An annihilation between other colourings, on a pigment that moves back. -/
theorem labelOp_annihilate (hp : CanMove a.reverse p R) (hM : M = move a.reverse p R)
    (hpre : pre.length = u) (hpost : post.length = v) :
    labelOp (pieceOp x) u v (.annihilate a) (Finsupp.single (pre ++ [R, M, R] ++ post) 1) =
      annihilateCoeff x a p R • Finsupp.single (pre ++ [R] ++ post) 1 := by
  subst hM
  rw [labelOp_single_context _ _ hpre hpost, pieceOp_annihilate hp, map_smul, embed_single]

/-- An annihilation between other colourings needs equal colourings outside. -/
theorem labelOp_annihilate_ne (h : N ≠ R) (hpre : pre.length = u) (hpost : post.length = v) :
    labelOp (pieceOp x) u v (.annihilate a) (Finsupp.single (pre ++ [N, M, R] ++ post) 1) = 0 := by
  rw [labelOp_single_context _ _ hpre hpost, pieceOp_annihilate_ne h, map_zero]

/-- Opening a rung labelled `2` between other colourings. -/
theorem labelOp_split (hq : CanMove a q R) (hq' : CanMove a (!q) R)
    (hN : N = move a (!q) (move a q R)) (hpre : pre.length = u) (hpost : post.length = v) :
    labelOp (pieceOp x) u v (.split a) (Finsupp.single (pre ++ [N, R] ++ post) 1) =
      ∑ r, splitCoeff x a r • Finsupp.single (pre ++ [N, move a r R, R] ++ post) 1 := by
  subst hN
  rw [labelOp_single_context _ _ hpre hpost, pieceOp_split hq hq', map_sum]
  simp only [map_smul, embed_single]

/-- Closing a rung labelled `2` between other colourings. -/
theorem labelOp_merge (hq : CanMove a q R) (hq' : CanMove a (!q) R) (hM : M = move a q R)
    (hN : N = move a (!q) M) (hpre : pre.length = u) (hpost : post.length = v) :
    labelOp (pieceOp x) u v (.merge a) (Finsupp.single (pre ++ [N, M, R] ++ post) 1) =
      mergeCoeff x a q • Finsupp.single (pre ++ [N, R] ++ post) 1 := by
  subst hN hM
  rw [labelOp_single_context _ _ hpre hpost, pieceOp_merge hq hq', map_smul, embed_single]

/-- An exchange between other colourings. -/
theorem labelOp_exchange (hab : a.2 ≠ b.2) (hq : CanMove b q R) (hM : M = move b q R)
    (hp : CanMove a p M) (hN : N = move a p M) (hpre : pre.length = u)
    (hpost : post.length = v) :
    labelOp (pieceOp x) u v (.exchange a b) (Finsupp.single (pre ++ [N, M, R] ++ post) 1) =
      if IndepMove a p b q then exchangeCoeff x a b p q •
        Finsupp.single (pre ++ [N, move a p R, R] ++ post) 1 else 0 := by
  subst hN hM
  rw [labelOp_single_context _ _ hpre hpost, pieceOp_exchange hab hq hp,
    apply_ite (embed K pre post), map_smul, embed_single, map_zero]

/-- Closing and then opening a rung labelled `2` between other colourings: the path and the one
with the two pigments exchanged, over the difference of the variables. -/
theorem labelOp_mergeSplit (hq : CanMove a q R) (hM : M = move a q R) (hp : CanMove a (!q) M)
    (hN : N = move a (!q) M) (hpre : pre.length = u) (hpost : post.length = v) :
    labelOp (pieceOp x) u v (.split a)
        (labelOp (pieceOp x) u v (.merge a) (Finsupp.single (pre ++ [N, M, R] ++ post) 1)) =
      (((a.1 : ℤ) : K) * (diff x q)⁻¹) • Finsupp.single (pre ++ [N, M, R] ++ post) 1 +
        (diff x q)⁻¹ • Finsupp.single (pre ++ [N, move a (!q) R, R] ++ post) 1 := by
  have hq' : CanMove a (!q) R := (canMove_move_of_ne (Bool.not_ne_self q)).1 (hM ▸ hp)
  rw [labelOp_merge hq hq' hM hN hpre hpost, map_smul,
    labelOp_split hq hq' (hN.trans (by rw [hM])) hpre hpost,
    Fintype.sum_eq_add q (!q) (Bool.not_ne_self q).symm (fun r hr => by
      cases r <;> cases q <;> simp at hr), smul_add, smul_smul, smul_smul, ← hM]
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [mergeCoeff, splitCoeff, h, diff_not, show (-1 : ℤˣ) ≠ 1 by decide]

end FoamCat.Sl2.Colouring
