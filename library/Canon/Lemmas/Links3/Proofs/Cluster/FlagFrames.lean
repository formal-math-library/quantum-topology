import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.TriangleMonomials
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.DualFrames
import Canon.Published3.Cluster.DualFrame
import Canon.Published3.Cluster.TriangleMinor

/-!
# Frames of decorated flags

The proofs about Donaldson-Thomas transformations give decorated flags by frames, the columns of
matrices.  The frame of the dual flag and the minors of three frames at the vertices of a
triangulated triangle are the official ones.

## Main results

* `Published3.Links.FlagFrames.dualFrame_eq`
* `Published3.Links.FlagFrames.triangleMinor_eq`
-/

open GarsideBaxter.DonaldsonThomas Matrix
open scoped MatrixGroups

namespace Published3.Links.FlagFrames

variable {K : Type*} [Field K] {m : ℕ}

/-- **The frame of the dual flag** is the official one. -/
theorem dualFrame_eq (g : GL (Fin m) K) : Involution.dualFrame g = Published3.dualFrame g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show (g⁻¹.valᵀ * FockGoncharov.revFrame.val * diagonal fun j : Fin m => (-1) ^ (j : ℕ) :
    Matrix (Fin m) (Fin m) K) i j = (-1) ^ (j : ℕ) * g⁻¹.val j.rev i
  rw [mul_diagonal, mul_apply, Finset.sum_eq_single j.rev, mul_comm]
  · simp [FockGoncharov.revFrame]
  · intro k _ hk
    have : j ≠ k.rev := fun h => hk (by rw [h, Fin.rev_rev])
    simp [FockGoncharov.revFrame, this]
  · simp

/-- **The minor of a vertex** of the triangle is its official vertex function, for the affine flags
that the columns of the frames give. -/
theorem triangleMinor_eq (g : Fin 3 → Matrix (Fin m) (Fin m) K) (p : Cluster.TriangleVertex m) :
    GarsideBaxter.DonaldsonThomas.triangleMinor g p =
      Published3.triangleMinor (fun i r c => g i c r) p := by
  have hsum : ∑ i, Cluster.faceWeight p i = m := by
    rw [Fin.sum_univ_three]; exact sum_faceWeight p 0
  have hle : ∀ i, Cluster.faceWeight p i ≤ m := fun i =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  rw [Published3.triangleMinor, HigherTeichmuller.wedgeMinor, dif_pos hsum]
  refine congrArg det (Matrix.ext fun j c => ?_)
  obtain ⟨x, rfl⟩ := e.surjective j
  let f : (i : Fin 3) × Fin (Cluster.faceWeight p i) → K := fun x => g x.1 c (x.2.castLE (hle x.1))
  refine Eq.trans ?_ (congrArg f (e.symm_apply_apply x)).symm
  have hv : (e x : ℕ) = (∑ t : Fin x.1, Cluster.faceWeight p (Fin.castLE x.1.2.le t)) + x.2 :=
    finSigmaFinEquiv_apply x
  have hx : f x = FockGoncharov.colVec (g x.1) x.2 c := by
    rw [FockGoncharov.colVec, dif_pos (x.2.2.trans_le (hle x.1))]; rfl
  rw [hx, FockGoncharov.rowsMatrix, of_apply, hv]
  refine congrFun ?_ c
  obtain ⟨i, r⟩ := x
  fin_cases i
  · simp [FockGoncharov.prefixCols, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · simp [FockGoncharov.prefixCols, List.getD_eq_getElem?_getD, List.getElem?_append_left,
      List.getElem?_append_right]
  · simp [FockGoncharov.prefixCols, List.getD_eq_getElem?_getD, Nat.add_assoc]

end Published3.Links.FlagFrames
