/-
A graph in a bordism drawn in the chart of a graph along the dual of a triangulation.
-/
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnit
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.GraphReading
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.NearFoam

/-!
# Graphs drawn near the lines and points dual to a triangulation

Every graph in a bordism with ends at barycentres is, up to an equivalence of the bordism, drawn in
the chart of a given graph along the dual of a triangulation, in any part of the chart that holds
this graph and reaches its ends.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_foamReading`.
-/

open BordismB CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR MonoidalCategory
  RibbonGraphB Set
open scoped ContDiff Manifold Topology

noncomputable section

universe v u v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {C₀ : Type u'} [Category.{v'} C₀] [MonoidalCategory C₀] [RightRigidCategory C₀]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {M : Set (MarkedPoint C₀ S.surface)} {hM : M.Finite} {hMi : InjOn MarkedPoint.pt M}
  {M' : Set (MarkedPoint C₀ S'.surface)} {hM' : M'.Finite} {hMi' : InjOn MarkedPoint.pt M'}
  {V : Set (ℝ × ℝ × ℝ)}

/-- **A graph drawn along the dual of a triangulation.** -/
theorem exists_foamReading
    {R₀ : CobordismGraph (S := (⟨S.toExtendedSurface, M, hM, hMi⟩ : DecoratedSurface C₀))
      (S' := ⟨S'.toExtendedSurface, M', hM', hMi'⟩) W}
    {line : Fin R₀.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
    {point : Fin R₀.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
    (h : IsAlongDual (R := ⟨S.toExtendedSurface, M, hM, hMi⟩)
      (R' := ⟨S'.toExtendedSurface, M', hM', hMi'⟩) t R₀ line point) (hV : IsOpen V) (hVR : V ⊆ R₀.nhd) (hVc : V ⊆ openCube)
    (hR : R₀.diagram.support ∩ openCube ⊆ V)
    (hend : ∀ top, ∀ a ∈ (if top then R₀.top else R₀.bottom).pts, ∃ Q ε, IsOpen Q ∧ a.1 ∈ Q ∧
      0 < ε ∧ ∀ q ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1, |t - level top| < ε → (q.1, q.2, t) ∈ V)
    (hS : ∀ p ∈ S.marks, ∃ p₀ ∈ M, ∃ Y, p = ⟨p₀.pt, p₀.positive, p₀.vec, p₀.vec_ne_zero, Y⟩)
    (hS' : ∀ p ∈ S'.marks, ∃ p₀ ∈ M', ∃ Y,
      p = ⟨p₀.pt, p₀.positive, p₀.vec, p₀.vec_ne_zero, Y⟩)
    (hin : ∀ p ∈ S.marks, ∃ s, p.pt = triangleLine (T := τ.toTriangulation) s 0)
    (hout : ∀ p ∈ S'.marks, ∃ s, p.pt = triangleLine (T := τ'.toTriangulation) s 0)
    (T : CobordismGraph (S := S) (S' := S') W) :
    ∃ T' : CobordismGraph (S := S) (S' := S') W,
      (∀ n, (⟨W, T, n⟩ : DecoratedCobordism S S').IsDiffeomorphic ⟨W, T', n⟩) ∧
      T'.nhd = R₀.nhd ∧ (∀ h h₀, T'.chart h = R₀.chart h₀) ∧
      T'.diagram.support ∩ openCube ⊆ V ∧
      ∀ top : Bool, ∀ b ∈ (if top then T'.top else T'.bottom).pts,
        ∃ a ∈ (if top then R₀.top else R₀.bottom).pts, ∃ Y, b = (a.1, a.2.1, Y, a.2.2.2) := by
  obtain ⟨U, hU, hRU, hread⟩ := exists_graphReading R₀ hV hVR hVc hR hend hS hS'
  obtain ⟨t', ht'⟩ := exists_dual_near (S := ⟨S.toExtendedSurface, M, hM, hMi⟩)
    (S' := ⟨S'.toExtendedSurface, M', hM', hMi'⟩) line point h hU hRU
  obtain ⟨ψ, hψ, hT⟩ := exists_bordismEquiv_near t' T hin hout hU ht'
  obtain ⟨T', hd, h'⟩ := hread _ hT
  exact ⟨T', fun n => (DecoratedCobordism.isDiffeomorphic_map ⟨W, T, n⟩ ψ hψ).trans (hd n), h'⟩

end FurtherTheorems.GeneralisedOrbifolds

end
