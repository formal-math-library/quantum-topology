import Canon.CobordismSingularities.Structured.Proofs.Looping.LoopTheories
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.FurtherNotions.BoundaryLoopTheories.CarriedAction
import Canon.Lemmas.FurtherNotions.BoundaryLoopTheories.Proofs.StandardPoint
import Canon.Lemmas.FurtherNotions.BoundaryLoopTheories.Restriction

/-!
# The orthogonal groups on the objects and 1-morphisms of a looping

Let `C` be symmetric monoidal and complete with duals, and `k + (d + 1) = n`.  The group `O(d + 1)`
acts on the objects of the `k`-fold looping of `C`, as on framed theories, along their evaluation at
the point.  In the same way `O(d)` acts on the 1-morphisms out of the unit, as on the theories with
free boundary, along their evaluation at the half-interval.  Both evaluations are weak homotopy
equivalences, so these actions are unique up to homotopy, and the target of 1-morphisms is
equivariant.  So the theories with free boundary are the space of 1-morphisms out of the unit with
its action of `O(d)`.

## Main definitions and results

* `FurtherNotions.BoundaryLoopTheories.frameInclusion`: the matrices fixing the first vector.
* `FurtherNotions.BoundaryLoopTheories.exists_arrowAction`: the action on the 1-morphisms.
* `FurtherNotions.BoundaryLoopTheories.mk_arrowAction_comp_loopTarget`: the target is equivariant.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord CobordismSingularities

noncomputable section

namespace FurtherNotions.BoundaryLoopTheories

variable {n : ℕ} (k d : ℕ) (e : k + (d + 1) = n) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The inclusion of `O(d)` in `O(d + 1)` as the matrices that fix the first vector, the inward one
of the half-interval. -/
def frameInclusion :
    C(Matrix.orthogonalGroup (Fin d) ℝ, Matrix.orthogonalGroup (Fin (d + 1)) ℝ) :=
  (conjugation d (endMatrix d)⁻¹).comp (blockInclusion d)

variable {d} in
/-- The included matrix fixes the first coordinate and acts on the others. -/
theorem orthogonalLinearEquiv_frameInclusion (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    orthogonalLinearEquiv (frameInclusion d g) w 0 = w 0 ∧
      ∀ q : Fin d, orthogonalLinearEquiv (frameInclusion d g) w q.succ =
        orthogonalLinearEquiv g (WithLp.toLp 2 fun p : Fin d => w p.succ) q := by
  have h : Looping.coneEndTurn d (orthogonalLinearEquiv (frameInclusion d g) w) =
      orthogonalLinearEquiv (blockInclusion d g) (Looping.coneEndTurn d w) := by
    rw [← orthogonalLinearEquiv_endMatrix, ← orthogonalLinearEquiv_endMatrix,
      ← orthogonalLinearEquiv_mul, ← orthogonalLinearEquiv_mul]
    refine congrArg (fun P => orthogonalLinearEquiv P w) ?_
    show endMatrix d * ((endMatrix d)⁻¹ * blockInclusion d g * (endMatrix d)⁻¹⁻¹) = _
    group
  obtain ⟨hc, hl⟩ := orthogonalLinearEquiv_blockInclusion g (Looping.coneEndTurn d w)
  constructor
  · refine (Looping.coneEndTurn_last _).symm.trans ((congrArg (fun v => v (Fin.last d)) h).trans
      (hl.trans (Looping.coneEndTurn_last _)))
  · intro q
    refine (Looping.coneEndTurn_castSucc _ q).symm.trans ((congrArg (fun v => v q.castSucc) h).trans
      ((hc q).trans ?_))
    exact congrArg (fun v => orthogonalLinearEquiv g (WithLp.toLp 2 v) q)
      (funext fun p => Looping.coneEndTurn_castSucc _ p)

/-- The spaces of coherent maps to a symmetric monoidal complete target are Kan complexes. -/
theorem kanComplex_coherentNat (hC : IsSymmetricMonoidalComplete C)
    (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    SSet.KanComplex (coherentNat F (Functor.uncurry.obj C)) :=
  coherentNat.kanComplex_of_kanComplex
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC).kan

/-- **The target of 1-morphisms is equivariant**: for the actions carried along the values at the
half-interval and at the standard point. -/
theorem mk_arrowAction_comp_loopTarget (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    {a : orthogonalSing d ⊗ loopUnitArrows ⟨k, by omega⟩ C ⟶ loopUnitArrows ⟨k, by omega⟩ C}
    (ha : IsCarried (boundaryAction k d e C) (evalLoopHalfInterval k d e C) a)
    {b : orthogonalSing (d + 1) ⊗ loopObjects ⟨k, by omega⟩ C ⟶ loopObjects ⟨k, by omega⟩ C}
    (hb : IsCarried (framedAction k d e C) (evalLoopPoint k d e C) b) :
    HomotopyClass.mk (a ≫ loopTarget ⟨k, by omega⟩ C) =
      HomotopyClass.mk ((extSing.map (frameInclusion d) ⊗ₘ loopTarget ⟨k, by omega⟩ C) ≫ b) := by
  have : SSet.KanComplex (loopObjects ⟨k, by omega⟩ C) := kanComplex_coherentNat hC _
  refine ha.comp hb (Looping.isWeakEquivalence_evalLoopHalfInterval k d e hC hD)
    (extSing.map (frameInclusion d))
    (r := loopTheoriesRestriction k d e C ≫ turnTheories k d e C (endMatrix d)⁻¹) ?_ ?_
  · rw [← Category.assoc, boundaryAction_comp_loopTheoriesRestriction, Category.assoc,
      framedAction_comp_turnTheories, ← Category.assoc, tensorHom_comp_tensorHom]
    rfl
  · rw [evalLoopHalfInterval_comp_loopTarget, Category.assoc]
    exact HomotopyClass.mk_comp_congr_right _ (mk_evalFramed_framedEnd k d e C)

/-- **The 1-morphisms out of the unit with their action of `O(d)`.**  For `C` symmetric monoidal and
complete with duals, the value at the half-interval is a weak homotopy equivalence from the theories
with free boundary to the 1-morphisms out of the unit of the looping.  For one action of `O(d)` on
these 1-morphisms it is equivariant, both up to homotopy, and this action is unique. -/
theorem exists_arrowAction (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    HigherCat.IsWeakEquivalence (evalLoopHalfInterval k d e C) ∧
      ∃ a, IsHomotopyAction a ∧
        IsCarried (boundaryAction k d e C) (evalLoopHalfInterval k d e C) a ∧
        ∀ a', IsCarried (boundaryAction k d e C) (evalLoopHalfInterval k d e C) a' →
          HomotopyClass.mk a' = HomotopyClass.mk a := by
  have : SSet.KanComplex (loopUnitArrows ⟨k, by omega⟩ C) := kanComplex_coherentNat hC _
  have h := Looping.isWeakEquivalence_evalLoopHalfInterval k d e hC hD
  obtain ⟨a, ha, hu⟩ := exists_isCarried (boundaryAction k d e C) h
  exact ⟨h, a, ha.isHomotopyAction h, ha, hu⟩

end FurtherNotions.BoundaryLoopTheories
