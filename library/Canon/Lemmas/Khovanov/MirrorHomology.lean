/-
The Khovanov homology of mirror images over a field.
-/
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.PlanarCube
import Canon.Lemmas.Khovanov.Torsion.Mirror
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The Khovanov homology of mirror images

The complex of the mirror image is the dual of that of the diagram.  So over a field the homology
groups of opposite bidegrees have the same dimension.

## Main result

* `KhovanovB.finrank_homology_mirror`
-/

open Module

namespace KhovanovB

open Diagram

variable (F : Type) [Field F] {D : PD}

/-- The matrix of the differential on the chains of height `a` and degree `b`. -/
private noncomputable def pieceMatrix (D : PD) (a b : ℤ) :
    Matrix (EnhancedState D) (EnhancedState D) F :=
  open Classical in
  .of fun y x => if x.height = a ∧ x.qDegree = b then ((incidence D x y : ℤ) : F) else 0

private theorem rank_pieceMatrix (a b : ℤ) :
    (pieceMatrix F D a b).rank = finrank F ((bracketPiece F D a b).map (differential F D)) := by
  classical
  have key : ∀ f : EnhancedState D → F, (pieceMatrix F D a b).mulVecLin f =
      differential F D fun x => if x.height = a ∧ x.qDegree = b then f x else 0 := fun f => by
    ext y
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, differential_apply_eq_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [pieceMatrix, Matrix.of_apply]
    split_ifs <;> ring
  suffices h : LinearMap.range (pieceMatrix F D a b).mulVecLin =
      (bracketPiece F D a b).map (differential F D) by
    rw [Matrix.rank, h]
  ext g
  constructor
  · rintro ⟨f, rfl⟩
    rw [key]
    refine ⟨_, fun x hx => ?_, rfl⟩
    by_contra h
    exact hx (if_neg h)
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f, (key f).trans (congrArg _ (funext fun x => ?_))⟩
    split_ifs with h
    · rfl
    · by_contra h'
      exact h (hf x (Ne.symm h'))

/-- The differential of the mirror image has the ranks of that of the diagram. -/
private theorem finrank_map_differential_mirror (a b : ℤ) :
    finrank F ((bracketPiece F D.mirror (D.numCrossings - 1 - a) (D.numCrossings - b)).map
      (differential F D.mirror)) = finrank F ((bracketPiece F D a b).map (differential F D)) := by
  classical
  have hD := isMergeSplit_of_isPlanar D.isPlanar
  let s : EnhancedState D → F := fun x => (mirrorSign x.state : F)
  have hs : IsUnit (Matrix.diagonal s).det := by
    rw [Matrix.det_diagonal]
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun x _ h => ?_)
    have := congrArg (Int.cast : ℤ → F) (mirrorSign_mul_self x.state)
    push_cast at this
    rw [show (mirrorSign x.state : F) = 0 from h] at this
    simp at this
  rw [← rank_pieceMatrix, ← rank_pieceMatrix, ← Matrix.rank_transpose (pieceMatrix F D a b),
    ← Matrix.rank_submatrix _ (mirrorStateEquiv D) (mirrorStateEquiv D),
    ← Matrix.rank_mul_eq_right_of_isUnit_det _ (pieceMatrix F D a b).transpose hs,
    ← Matrix.rank_mul_eq_left_of_isUnit_det _ (Matrix.diagonal s * _) hs]
  congr 1
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, Matrix.transpose_apply]
  simp only [pieceMatrix, Matrix.of_apply, mirrorStateEquiv_apply, incidence_mirrorState hD,
    height_mirrorState, qDegree_mirrorState]
  by_cases h0 : incidence D x y = 0
  · simp [h0]
  · have h : y.height = x.height + 1 ∧ y.qDegree = x.qDegree := incidence_ne_zero D.isPlanar h0
    rw [h.1, h.2]
    have h' : ((D.numCrossings : ℤ) - (x.height + 1) = D.numCrossings - 1 - a ∧
        (D.numCrossings : ℤ) - x.qDegree = D.numCrossings - b) ↔ x.height = a ∧ x.qDegree = b := by
      omega
    simp only [h']
    split_ifs
    · simp only [s]
      push_cast
      ring
    · ring

/-- The diagram and its mirror image have Khovanov homology groups of the same dimension in opposite
bidegrees. -/
theorem finrank_homology_mirror (o : D.Orientation) (o' : D.mirror.Orientation) (h : o'.out = o.out)
    (i j : ℤ) :
    finrank F (homology F D.mirror o' i j) = finrank F (homology F D o (-i) (-j)) := by
  set p := (Finset.univ.filter fun c => D.sign o c = 1).card with hp
  set m := (Finset.univ.filter fun c => D.sign o c = -1).card with hm
  have hsign (c : D.Crossing) : D.mirror.sign o' c = -D.sign o c := D.mirror_sign o o' h c
  have hn : p + m = D.numCrossings := by
    rw [hp, hm, ← Finset.card_union_of_disjoint, ← Finset.filter_or, Finset.filter_true_of_mem,
      Finset.card_univ, Fintype.card_fin]
    · intro c _
      rw [PD.sign]
      split_ifs <;> simp
    · exact Finset.disjoint_filter.2 fun c _ h1 h2 => by simp [h1] at h2
  have hf (s : ℤ) : (Finset.univ.filter fun c => D.mirror.sign o' c = s).card =
      (Finset.univ.filter fun c => D.sign o c = -s).card :=
    Finset.card_equiv (Equiv.refl D.Crossing : D.mirror.Crossing ≃ D.Crossing) fun c => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Eq.congr_left (hsign c)).trans neg_eq_iff_eq_neg
  have hp' := hf 1
  have hm' := hf (-1)
  rw [neg_neg] at hm'
  have h1 := finrank_homology_eq_count_sub_finrank_map F D.isPlanar o p m rfl rfl _ rfl (-i) (-j)
    (-i + m) (-i + m - 1) (-j - p + 2 * m) rfl rfl rfl
  have h2 := finrank_homology_eq_count_sub_finrank_map F D.mirror.isPlanar o' m p hp' hm' _ rfl i j
    (i + p) (i + p - 1) (j - m + 2 * p) rfl rfl rfl
  have hc := Nat.card_congr ((mirrorStateEquiv D).subtypeEquiv
    (p := fun x => x.height = -i + m ∧ x.qDegree = -j - p + 2 * m)
    (q := fun x => x.height = i + p ∧ x.qDegree = j - m + 2 * p) fun x => by
      rw [mirrorStateEquiv_apply, height_mirrorState, qDegree_mirrorState]
      omega)
  rw [card_height_qDegree, card_height_qDegree] at hc
  have h3 := finrank_map_differential_mirror F (D := D) (-i + m) (-j - p + 2 * m)
  have h4 := finrank_map_differential_mirror F (D := D) (-i + m - 1) (-j - p + 2 * m)
  rw [show (D.numCrossings : ℤ) - 1 - (-i + m) = i + p - 1 by omega,
    show (D.numCrossings : ℤ) - (-j - p + 2 * m) = j - m + 2 * p by omega] at h3
  rw [show (D.numCrossings : ℤ) - 1 - (-i + m - 1) = i + p by omega,
    show (D.numCrossings : ℤ) - (-j - p + 2 * m) = j - m + 2 * p by omega] at h4
  omega

end KhovanovB
