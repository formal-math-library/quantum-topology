import Canon.CobordismSingularities.Proofs.Looping.ConeEnd
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.FurtherNotions.BoundaryLoopTheories.Proofs.PathCells
import Canon.Lemmas.FurtherNotions.BoundaryLoopTheories.Target
import Canon.Lemmas.FurtherNotions.BoundaryLoopTheories.TurnedTheories

/-!
# The end of the half-interval and the standard point

The end of the half-interval is a framed point, over other intervals than the standard one and with
a permuted frame.  So the value of a framed theory at it is, up to homotopy, the value at the
standard point of the theory turned back by the matrix of this frame.

## Main definitions and results

* `FurtherNotions.BoundaryLoopTheories.endMatrix`: the frame as a matrix.
* `FurtherNotions.BoundaryLoopTheories.mk_evalFramed_framedEnd`: the values.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord CobordismSingularities
open CobordismProgram CobordismProgram.Retract

noncomputable section

namespace FurtherNotions.BoundaryLoopTheories

variable {n : ℕ} (k d : ℕ) (e : k + (d + 1) = n) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The frame of the end of the half-interval, as an orthogonal matrix. -/
def endMatrix : Matrix.orthogonalGroup (Fin (d + 1)) ℝ :=
  ⟨(EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.toMatrix (halfIntervalFrame d),
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toMatrix_orthonormalBasis_mem_orthogonal _⟩

/-- The matrix turns vectors as the frame does. -/
theorem orthogonalLinearEquiv_endMatrix (v : EuclideanSpace ℝ (Fin (d + 1))) :
    orthogonalLinearEquiv (endMatrix d) v = Looping.coneEndTurn d v := by
  show _ = (halfIntervalFrame d).repr.symm v
  rw [← OrthonormalBasis.sum_repr_symm]
  refine PiLp.ext fun i => ?_
  rw [orthogonalLinearEquiv_apply]
  simp [endMatrix, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, mul_comm]

/-- The intervals of the end of the half-interval are those of the end of the cone. -/
theorem reindex_linkIntervals (i : Fin (d + 1)) :
    (linkIntervals (d + 1) 0 i).reindex ((show zeroIndex (d + 1) ⟶ morphismIndex (d + 1) 0 from
      fun _ => SimplexCategory.const _ _ 0) i).toOrderHom = Looping.coneEndIntervals d 0 i := by
  induction i using Fin.cases with
  | zero => exact IntSimplex.ext rfl rfl
  | succ i => exact IntSimplex.ext rfl rfl

/-- The end of the half-interval is the end of the cone. -/
theorem framedEnd_eq : framedEnd d = Looping.coneEnd d := by
  refine Subtype.ext (Prod.ext (funext (reindex_linkIntervals d))
    (funext fun β => Set.ext fun z => ?_))
  refine Iff.trans ?_ (StrSimplex.mem_graphInf_box _ _ _ z).symm
  have h0 : bodyEmb 0 0 = 0 := Function.extend_zero _
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
    refine ⟨(congrArg (bodyEmb 0) h1).trans h0, ?_, (congrArg (bodyEmb 0) h3).trans h0, h4⟩
    rw [← funext (reindex_linkIntervals d)]
    exact hz
  · rintro ⟨h1, h2, h3, h4⟩
    rw [← funext (reindex_linkIntervals d)] at h2
    refine ⟨⟨z, (StrSimplex.mem_graphInf_box _ _ _ z).2
      ⟨h1, HigherBord.boxFamily_reindex_subset _ _ h2, h3, h4⟩, ?_⟩, h2⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
    · exact (congrArg (bodyEmb 0) h1).trans (h0.trans h1.symm)
    · exact (congrArg (bodyEmb 0) h3).trans (h0.trans h3.symm)

/-- The turned standard point. -/
theorem rotate_endMatrix_point :
    StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) (endMatrix d))
        (PBordFrGamma.point (d + 1)) =
      ((turnMap (Looping.coneEndTurn d)).app
        (CobordismLow.Local.Index.mk 1 (zeroIndex (d + 1)))).app (op ⦋0⦌)
          (PBordFrGamma.point (d + 1)) := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine (PBordFrGamma.mem_rotate_point_graph (d + 1) (endMatrix d) z).trans
    (Iff.trans ?_ (mem_turn_point_graph (d + 1) (Looping.coneEndTurn d) z).symm)
  rw [← orthogonalLinearEquiv_endMatrix]
  exact Iff.rfl

/-- **The value at the end of the half-interval** is the value at the standard point of the theory
turned back, up to homotopy. -/
theorem mk_evalFramed_framedEnd :
    HomotopyClass.mk (evalFramed k d e C (framedEnd d)) =
      HomotopyClass.mk (turnTheories k d e C (endMatrix d)⁻¹ ≫ evalLoopPoint k d e C) := by
  have h := mk_precomp_cubeProductCell_eq (k := k) (G := orthogonalSing d) e
    (Functor.uncurry.obj (framedBlockMod d)) (Looping.coneEndPath d) (Functor.uncurry.obj C)
  rw [← SimplexCategory.δ_one_eq_const, ← SimplexCategory.δ_zero_eq_const] at h
  refine (congrArg (fun p => HomotopyClass.mk (evalFramed k d e C p)) ((framedEnd_eq d).trans
    Looping.coneEndPath_start.symm)).trans (h.trans ?_)
  refine (congrArg (fun p => HomotopyClass.mk (evalFramed k d e C p))
    (Looping.coneEndPath_finish.trans ?_)).trans
      (congrArg HomotopyClass.mk (turnTheories_comp_evalFramed k d e C _ _).symm)
  rw [inv_inv]
  exact (rotate_endMatrix_point d).symm

end FurtherNotions.BoundaryLoopTheories
