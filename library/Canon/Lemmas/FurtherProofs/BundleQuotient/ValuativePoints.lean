/-
Points of a quotient with values in a valuation ring.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Points
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Points of a quotient with values in a valuation ring

If the scheme glued from the quotients of charts is universally closed, every point of it with
values in the fractions of a valuation ring comes from a point with values in the ring.  This lies
in one chart, as the spectrum of the ring has only one closed point.

## Main results

* `AlgebraicGeometry.QuotientCharts.Quotient.exists_algHom_of_valuationRing`: the points of a chart.
-/

noncomputable section

universe u v w

open CategoryTheory

namespace AlgebraicGeometry.QuotientCharts.Quotient

variable {k : Type u} [Field k] {L : Type u} [CommRing L] [HopfAlgebra k L] {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u} {A : QuotientCharts L π ι}
  (Q : A.Quotient) {O K : Type u} [CommRing O] [Algebra k O]

/-- A family of points in the image of the quotient of a chart. -/
theorem exists_comp_chart_of_range_subset {i : ι} {p : (Spec (.of O)).asOver (Spec (.of k)) ⟶ Q.pt}
    (h : Set.range p.left ⊆ Set.range (Q.chartMap i)) :
    ∃ c : A.invariants i →ₐ[k] O, algHomEquivSpec c ≫ Q.chart i = p := by
  let c : Spec (.of O) ⟶ Spec (.of (A.invariants i)) := IsOpenImmersion.lift (Q.chartMap i) p.left h
  have hc : c ≫ Q.chartMap i = p.left := IsOpenImmersion.lift_fac _ _ _
  have hw : c ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A.invariants i))) =
      Spec.map (CommRingCat.ofHom (algebraMap k O)) := by
    rw [← Q.chartMap_hom, ← Category.assoc, hc]
    exact Over.w p
  let c' : (Spec (.of O)).asOver (Spec (.of k)) ⟶
      (Spec (.of (A.invariants i))).asOver (Spec (.of k)) := Over.homMk c hw
  exact ⟨algHomEquivSpec.symm c', by
    rw [Equiv.apply_symm_apply]
    exact Over.OverMorphism.ext hc⟩

/-- **The valuative criterion for the quotient**: a point with values in the fractions of a
valuation ring comes from the valuation ring, in one of the charts. -/
theorem exists_algHom_of_valuationRing [UniversallyClosed Q.pt.hom] [IsDomain O] [ValuationRing O]
    [Field K] [Algebra k K] [Algebra O K] [IsScalarTower k O K] [IsFractionRing O K] {z : Y}
    (e : π.obj z ≅ (Spec (.of K)).asOver (Spec (.of k))) :
    ∃ (i : ι) (φ : A.invariants i →ₐ[k] O), Q.q.app z = e.hom ≫
      algHomEquivSpec ((IsScalarTower.toAlgHom k O K).comp φ) ≫ Q.chart i := by
  let p : (Spec (.of K)).asOver (Spec (.of k)) ⟶ Q.pt := e.inv ≫ Q.q.app z
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k O)) =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have h2 : CommSq p.left (Spec.map (CommRingCat.ofHom (algebraMap O K))) Q.pt.hom
      (Spec.map (CommRingCat.ofHom (algebraMap k O))) := ⟨(Over.w p).trans h1.symm⟩
  have h3 : (ValuativeCriterion.Existence ⊓ @QuasiCompact) Q.pt.hom := by
    rwa [← UniversallyClosed.eq_valuativeCriterion]
  obtain ⟨l, hl, hl'⟩ := (h3.1 { R := O, K := K, commSq := h2, .. }).exists_lift
  let p' : (Spec (.of O)).asOver (Spec (.of k)) ⟶ Q.pt := Over.homMk l hl'
  obtain ⟨i, hi⟩ := Q.exists_mem_range (l (IsLocalRing.closedPoint O))
  obtain ⟨φ, hφ⟩ := Q.exists_comp_chart_of_range_subset (i := i) (p := p') (by
    rintro _ ⟨s, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint s).map l.continuous).mem_open
      (Q.chartMap i).isOpenEmbedding.isOpen_range hi)
  refine ⟨i, φ, ?_⟩
  rw [algHomEquivSpec_comp, Category.assoc, hφ, ← Iso.inv_comp_eq]
  exact Over.OverMorphism.ext hl.symm

end AlgebraicGeometry.QuotientCharts.Quotient
