import Canon.DerivedGeometry.PerfectStack
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeDualPair
import Canon.Lemmas.DerivedGeometry.PerfectStacks.DualisableSheaves
import Canon.Lemmas.DerivedGeometry.PerfectStacks.PerfectDualisable
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.InitialPoint
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Equivalence
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesGenerated
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Affine prestacks are perfect stacks

The quasi-coherent sheaves on an affine prestack are the modules over its algebra, so they are
compactly generated.  The compact sheaves are the dualisable ones, which are the sheaves with
perfect values.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, Section 3.1.

## Main results

* `FurtherNotions.isDualisable_of_isRetractOfFinite`: perfect modules are dualisable.
* `FurtherNotions.isPerfectStack_of_isStronglyInitial`: prestacks with an initial point.
* `FurtherNotions.isPerfectStack_spec`: affine prestacks.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat Simplicial DerivedGeometry
open DerivedGeometry.Prestack
open scoped Cardinal

namespace FurtherNotions

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A retract up to homotopy of a finite semifree module is dualisable. -/
theorem isDualisable_of_isRetractOfFinite {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {Q : SemifreeModule R.1.obj} (hQ : Q.IsRetractOfFinite) :
    IsDualisable (modProj (algebraVertex R)) (moduleObject R Q) := by
  obtain ⟨P, hP, i, hi, r, hr, hir⟩ := hQ
  have hc := (PerfectModules.compactlyGenerated_modTensorCategory R).2
  have := quasicategory_moduleCategory R
  refine (hc _).1 (isCardinalCompact_of_retract (D := moduleCategory R) (b := moduleObject R P)
    { i := Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) ⟨i, hi⟩).toTruncated
      r := Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) ⟨r, hr⟩).toTruncated
      retract := ?_ } ((hc _).2 (isDualisable_of_finite P)))
  refine (homMk_chainMapEdge_comp _ _).trans ?_
  refine Eq.trans (homMk_chainMapEdge_eq_iff.2 (Eq.symm ?_)) homMk_chainMapEdge_id
  exact QuotientAddGroup.eq_iff_sub_mem.2 hir

/-- **A prestack with an initial point is perfect.** -/
theorem isPerfectStack_of_isStronglyInitial {Y : Prestack k} {x : Y.points _⦋0⦌}
    (hx : IsStronglyInitial x) : IsPerfectStack Y := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨y, hy⟩ : ∃ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y := by
    obtain ⟨hP, hQ, G, hFG, hGF⟩ := SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst Y
    have hG : InfinityCat.IsEquivalence G := ⟨hQ, hP, _, hGF.symm, hFG.symm⟩
    exact ⟨_, hG.isStronglyInitial_app hx⟩
  have hc : InfinityCat.IsCompactlyGenerated.{u} (QCoh Y : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (qcohProj Y) x := by
    have hv : ∀ v : (DGAlgebra k) _⦋0⦌, ∃ h : IsSymmetricMonoidal (modProj v),
        InfinityCat.IsCompactlyGenerated.{u} (underlying (modProj v) : SSet.{u + 1}) ∧
          ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (modProj v) x := fun v => by
      obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
      exact ⟨isSymmetricMonoidal_modProj R, PerfectModules.compactlyGenerated_modTensorCategory R⟩
    obtain ⟨hS, h⟩ := hv ((dgPoints.algebra Y).app _ y)
    exact (DerivedGeometry.FurtherTheory.compactlyGenerated_iff_of_isEquivalence
      (C := ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩) (D := ⟨_, modProj _, hS⟩)
      (isEquivalence_evaluation_of_isStronglyInitial hq.1 Y hy)
      (isSymMonFunctor_evaluation hq Y y).1).2 h
  exact ⟨FurtherTheorems.PerfectStacks.hasAffineDiagonal_of_isStronglyInitial hx, hc.1, hc.2,
    fun x => ⟨isPerfectObject_of_isDualisable Y,
      isDualisable_of_isPerfectObject Y fun _ _ h => isDualisable_of_isRetractOfFinite h⟩⟩

/-- **Affine prestacks are perfect stacks.** -/
theorem isPerfectStack_spec (A : (animatedAlgebras k) _⦋0⦌) : IsPerfectStack (Spec A) :=
  isPerfectStack_of_isStronglyInitial (AffineOpenPoints.isStronglyInitial_identityPoint A)

end FurtherNotions
