import Canon.Lemmas.Analysis.NahmPole.WeightedEstimate
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Adjoint
import Canon.Published3.Analysis.FirstOrderOperator

/-!
# First-order systems at a Nahm pole

The systems in the estimates for the Nahm pole boundary condition have the identity as their symbol
in the normal direction.  They are first-order operators with coefficients, those with a pole are
operators with a regular singularity, and the adjoint system is the negative of the formal adjoint.

## Main results

* `Published3.Links.poleSystem_eq_edgeOperator`
* `Published3.Links.systemOp_eq_firstOrderOperator`
* `Published3.Links.adjointSystem_eq_formalAdjoint`
-/

open KapustinWitten KapustinWitten.KnotEstimate

namespace Published3.Links

/-- **The system with a pole** is an operator with a regular singularity at the boundary, in which
the identity is the coefficient along the normal vector `e`. -/
theorem poleSystem_eq_edgeOperator {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] (t : E →L[ℝ] ℝ) (e : E) (v : ι → E)
    (A : F →L[ℝ] F) (a : ι → E → F →L[ℝ] F) (u : E → F) (x : E) :
    NahmPole.poleSystem t e v A a u x = edgeOperator t (fun i : Option ι => i.elim e v)
      (fun i : Option ι => i.elim (fun _ => .id ℝ F) a) (fun _ => A) u x := by
  simp [NahmPole.poleSystem, edgeOperator, firstOrderOperator, Fintype.sum_option]
  abel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- A system of the estimates along a knot is a first-order operator in the four coordinates. -/
theorem systemOp_eq_firstOrderOperator (u : Coord → F) (z : Coord) :
    S.op u z = firstOrderOperator (fun i => Pi.single i 1)
      (fun i _ => (Fin.snoc S.symbol (.id ℝ F) : Fin 4 → F →L[ℝ] F) i)
        (fun w => S.zero (Fin.tail w)) u z := by
  rw [firstOrderOperator, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact congrArg (· + S.zero (Fin.tail z) (u z)) (add_comm _ _)

/-- **The adjoint system** is the negative of the formal adjoint, where the normal coordinate is
positive. -/
theorem adjointSystem_eq_formalAdjoint [CompleteSpace F] (u : Coord → F) {z : Coord}
    (hz : 0 < z 3) :
    S.adjointSystem.op u z = -formalAdjoint (fun i => Pi.single i 1)
      (fun i _ => (Fin.snoc S.symbol (.id ℝ F) : Fin 4 → F →L[ℝ] F) i)
        (fun w => S.zero (Fin.tail w)) u z := by
  have hinv : ∀ j p, S.symbol j (S.symbol j p) = -p := fun j p => by
    have h := S.clifford j j p
    rw [if_pos rfl, ← two_smul ℝ, neg_smul, ← smul_neg] at h
    exact smul_right_injective F two_ne_zero h
  have hadj : ∀ j, (S.symbol j).adjoint = -S.symbol j := fun j =>
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun p q => by simp [S.skew]).symm
  have hd : ∀ j, fderiv ℝ (fun w => (S.symbol j).adjoint (u w)) z =
      -(S.symbol j ∘L fderiv ℝ u z) := fun j => by
    let e : F ≃L[ℝ] F := .equivOfInverse (-S.symbol j) (S.symbol j) (fun p => by simp [hinv])
      fun p => by simp [hinv]
    rw [hadj]
    exact (e.comp_fderiv (f := u) (x := z)).trans (by ext; simp [e])
  have h0 : (S.zero (Fin.tail z)).adjoint = S.zero (Fin.tail z) :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 (S.symm _ (tail_mem_upperThree hz))).symm
  have hi : (ContinuousLinearMap.id ℝ F).adjoint = .id ℝ F :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun _ _ => rfl).symm
  rw [← neg_eq_iff_eq_neg, ← S.opAdj_eq_neg, System.opAdj, formalAdjoint, h0]
  refine Eq.trans ?_ (congrArg (S.zero (Fin.tail z) (u z) - ·)
    (Fin.sum_univ_castSucc (n := 3) _)).symm
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hd, hi]
  change _ = _ - (∑ j, -S.symbol j (fderiv ℝ u z (Pi.single j.castSucc 1)) +
    fderiv ℝ u z (Pi.single 3 1))
  rw [Finset.sum_neg_distrib]
  abel

end Published3.Links
