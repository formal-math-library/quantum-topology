import Canon.DerivedGeometry.DiagramModules
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.FurtherTheory.DerivedGeometry.Sheaves.LaxSection

/-!
# Families of modules over a diagram that do not respect base change

Over the diagram of all points of the point over `ℚ` there is a family of single modules that base
change does not carry into each other.  It is no object of the limit of module categories.

## Main results

* `FurtherNotions.exists_presentedPoint`
* `FurtherNotions.exists_family_not_diagramModules`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry

namespace FurtherNotions

/-- Every simplex of dg points presents its point, with an identity arrow. -/
theorem exists_presentedPoint {k : Type u} [CommRing k] (Y : Prestack k) [Quasicategory Y.points]
    {d : SimplexCategoryᵒᵖ} (w : (Prestack.dgPoints Y : SSet.{u + 1}).obj d) :
    ∃ x, (Prestack.diagramPointsMap Y (equivalentPoints.map (𝟙 Y.points))).app d x = w := by
  obtain ⟨E, hE₀, hE₁, hE⟩ := areNaturallyEquivalent_refl (𝟙 Y.points)
  let c := invertibleArrows.ofCylinder E hE
  have hc₀ : c ≫ invertibleArrows.ev Y.points 0 = 𝟙 _ :=
    (invertibleArrows.ofCylinder_ev_zero E hE).trans hE₀
  have hc₁ : c ≫ invertibleArrows.ev Y.points 1 = 𝟙 _ :=
    (invertibleArrows.ofCylinder_ev_one E hE).trans hE₁
  have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ d) w.1.1
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ d) w.1.1
  exact ⟨⟨(⟨(w.1.1, c.app d w.1.1), h₀.symm⟩, w.1.2), (congrArg (Y.proj.app d) h₁).trans w.2⟩,
    Subtype.ext (Prod.ext h₁ rfl)⟩

/-- A family of modules over the algebras of the dg points that is not coCartesian on the algebras
of a presented edge gives a family over the diagram that is no object of the limit. -/
theorem exists_family_of_not_isCoCartesianEdge {k : Type u} [CommRing k] [Algebra ℚ k]
    (Y : Prestack k) {K : SSet.{u + 1}} (a : K ⟶ Y.points) {s : DGAlgebra k ⟶ moduleFamily k}
    (hs : s ≫ moduleFamilyToAlgebra k = 𝟙 _)
    (hs' : s ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1))
    (x : (diagramPoints (equivalentPoints.map a ≫ Y.proj) : SSet.{u + 1}) _⦋1⦌)
    (hx : ¬ IsCoCartesianEdge (moduleFamilyProj k) (s.app _ x.1.2)) :
    ∃ f : (diagramPoints (equivalentPoints.map a ≫ Y.proj) : SSet.{u + 1}) ⟶ moduleFamily k,
      f ≫ moduleFamilyToAlgebra k = diagramPoints.algebra _ ∧
        f ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) ∧
        ∀ F : (Prestack.diagramModules Y a) _⦋0⦌, (homVertexEquiv _ _).symm F.1.1.1 ≠ f := by
  refine ⟨diagramPoints.algebra _ ≫ s,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans (Category.comp_id _)),
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs').trans (SSet.comp_const _ _)),
    fun F hF => hx ?_⟩
  have h : IsCoCartesianEdge (moduleFamilyProj k) (((homVertexEquiv _ _).symm F.1.1.1).app _ x) :=
    (vertex_mem_fullSubcomplex_iff _).1 F.1.2.2 x
  rwa [hF] at h

/-- **Not every family of modules over a diagram** is an object of the limit. -/
theorem exists_family_not_diagramModules :
    ∃ f : (diagramPoints (equivalentPoints.map (𝟙 (Prestack.point ℚ).points) ≫
        (Prestack.point ℚ).proj) : SSet.{1}) ⟶ moduleFamily ℚ,
      f ≫ moduleFamilyToAlgebra ℚ = diagramPoints.algebra _ ∧
        f ≫ moduleFamilyToNFin ℚ = SSet.const (NFin.pt.{1} 1) ∧
        ∀ F : (Prestack.diagramModules (Prestack.point ℚ) (𝟙 _)) _⦋0⦌,
          (homVertexEquiv _ _).symm F.1.1.1 ≠ f := by
  obtain ⟨s, hs, hs', e, he⟩ := FurtherTheory.exists_section_not_isCoCartesianEdge
  have : Quasicategory (Prestack.point ℚ).points := animatedAlgebras.quasicategory ℚ
  obtain ⟨x, hx⟩ := exists_presentedPoint (Prestack.point ℚ) (d := op ⦋1⦌)
    ⟨((toAnimated ℚ).app _ e, e), rfl⟩
  refine exists_family_of_not_isCoCartesianEdge (Prestack.point ℚ) (𝟙 _) hs hs' x fun h => he ?_
  rwa [show x.1.2 = e from congrArg (fun w => w.1.2) hx] at h

end FurtherNotions
