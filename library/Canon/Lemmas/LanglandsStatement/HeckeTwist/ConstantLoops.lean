import Canon.Lemmas.DerivedGeometry.DGModule.ConstantNegation
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.UnitHomology

/-!
# Sheaves negated by constant loops

A constant loop of dg points acts on the value of a sheaf by the identity.  So if it negates the
sheaf then the value is zero, as `2` is invertible.  This does not happen for a sheaf with an
inverse for the tensor product at a point whose algebra has non-zero functions.

## Main results

* `DerivedGeometry.Prestack.not_isNegatedBy_σ`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A module on which the identity is negation has one endomorphism in the homotopy category. -/
theorem subsingleton_end_of_isNegationEdge_σ {v : (DGAlgebra k) _⦋0⦌}
    {x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌}
    (h : Prestack.IsNegationEdge v x.1.1 ((moduleFamily k).σ 0 x.1.1)) :
    Subsingleton (hoObj x ⟶ hoObj x) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject x
  exact subsingleton_end_of_homId_eq_zero (homId_eq_zero_of_isNegationEdge h)

/-- An algebra with non-zero functions has more than one endomorphism as a module. -/
theorem not_subsingleton_end_unit (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    [Nontrivial R.1.zeroHomology] :
    ¬ Subsingleton (hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) ⟶
      hoObj (moduleObject R (SemifreeModule.unit R.1.obj))) := fun _ =>
  not_unit_homologyVanishes R.1 (homologyVanishes_of_homId_eq_zero
    (hoClass_bijective.1 (Subsingleton.elim _ _)) 0)

/-- The identity of an invertible module over an algebra with non-zero functions is not
negation. -/
theorem not_isNegationEdge_σ {v : (DGAlgebra k) _⦋0⦌} [Nontrivial (algebraOf v).1.zeroHomology]
    {x y : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌} {t : (Mod v : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorOf (modProj v) ![x.1, y.1] t) (h₀ : IsTensorOf (modProj v) ![] t) :
    ¬ Prestack.IsNegationEdge v x.1.1 ((moduleFamily k).σ 0 x.1.1) := fun hx => by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  have : Nontrivial R.1.zeroHomology := ‹_›
  have := subsingleton_end_of_isNegationEdge_σ hx
  exact not_subsingleton_end_unit R (Operators.subsingleton_end_of_isTensorOf
    (C := ⟨Mod (algebraVertex R), modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩)
    (o := moduleObject R (SemifreeModule.unit R.1.obj)) h h₀
    (Prestack.ZeroOnPoint.isTensorOf_empty_of_isUnitVertex (isUnitVertex_unitObject R)))

namespace Prestack

variable {Y : Prestack k} {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- A constant loop negates a sheaf when the identity of its value is negation. -/
theorem isNegatedBy_σ_iff : IsNegatedBy Y F ((dgPoints Y : SSet.{u + 1}).σ 0 y) ↔
    IsNegationEdge ((dgPoints.algebra Y).app _ y) ((underlyingEvaluation Y y).app _ F).1.1
      ((moduleFamily k).σ 0 ((underlyingEvaluation Y y).app _ F).1.1) := by
  have hy : (dgPoints Y : SSet.{u + 1}).δ 1 ((dgPoints Y : SSet.{u + 1}).σ 0 y) = y :=
    SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) y
  have hF : (sectionMap Y F).app _ y = ((underlyingEvaluation Y y).app _ F).1.1 :=
    (evaluation_eq_section Y y F.1).symm
  dsimp only [IsNegatedBy]
  rw [hy, SSet.σ_naturality_apply, hF]

/-- **A constant loop does not negate an invertible sheaf** at a point whose algebra has non-zero
functions. -/
theorem not_isNegatedBy_σ {F' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {t : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌} (ht : IsTensorOf (qcohProj Y) ![F.1, F'.1] t)
    (ht₀ : IsTensorOf (qcohProj Y) ![] t)
    [h₀ : Nontrivial (algebraOf ((dgPoints.algebra Y).app _ y)).1.zeroHomology] :
    ¬ IsNegatedBy Y F ((dgPoints Y : SSet.{u + 1}).σ 0 y) := fun h => by
  have := quasicategory_dgAlgebra k
  have hF := isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) Y y
  refine not_isNegationEdge_σ (y := (underlyingEvaluation Y y).app _ F')
    (t := (evaluation Y y).app _ t) ?_ ?_ (isNegatedBy_σ_iff.1 h)
  · refine (congrArg (fun x => IsTensorOf (modProj _) x _) ?_).mp (ht.map hF)
    funext i
    fin_cases i <;> rfl
  · exact (congrArg (fun x => IsTensorOf (modProj _) x _) (funext fun i => i.elim0)).mp
      (ht₀.map hF)

end Prestack

end DerivedGeometry

end
