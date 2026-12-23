/-
Lemmas only: selected groups depend on the circles as point sets.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.SamePaths

/-!
# Selected generators and reparametrised circles

The data, systems and counts of a based diagram see each circle only as a point set, so two
diagrams on one surface with the same circles have the same generators, and a closed set is a
partner of the set of the same points.

## Main results

* `FarFloer.Sutured.hasSelectedPartners_of_range_eq`: the same circles.
* `FarFloer.Sutured.isClassClosed_of_range_eq`: the same closed sets.
-/

open Set Function HeegaardFloer FloerAnalysis
open FarFloer.Based FarFloer.Based.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured

/-- **The same circles.**  Closed sets of the same points are partners on diagrams whose circles
have the same images. -/
theorem hasSelectedPartners_of_range_eq {D : BasedDiagram} {a c c' : Fin D.d → Circle → D.Surface}
    {ha : IsDiagramFamily D a} {hc : IsDiagramFamily D c} {hc' : IsDiagramFamily D c'}
    {hx : CurveFamily.Crosses a c} {hx' : CurveFamily.Crosses a c'}
    (h : range ∘ c' = range ∘ c) (hadm : (withCircles ha hc hx).IsAdmissible)
    {S : Set (withCircles ha hc hx).Generator} {S' : Set (withCircles ha hc' hx').Generator}
    (hS : IsClassClosed S) (hsame : ∀ x x', x.1 = x'.1 → (x ∈ S ↔ x' ∈ S')) :
    HasSelectedPartners (withCircles ha hc hx) (withCircles ha hc' hx') S S' := by
  suffices key : ∀ (u : Fin D.d → Set D.Surface), range ∘ c = u →
      ∀ (A : AnalyticData (withCircles ha hc hx)) (m : Set D.Surface)
        (V : Set (SymmetricProductSpace D.Surface D.d))
        (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
          fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p)
        (_ : IsNearlySymmetric.Data SymmetricProductSpace.mk (range ∘ a) u m V g)
        (_ : MeetsEveryRegion (range ∘ a) u m)
        (_ : Disjoint (closure V) (torus (range ∘ a) ∪ torus u)) (_ : ∀ i, D.w i ∈ m)
        (hex : ∃ J, IsNearlySymmetric (range ∘ a) u m V g J)
        (o' : CoherentOrientation {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J}
          (torus (range ∘ a)) (torus u))
        (R : Set ↥(torus (range ∘ a) ∩ torus u)),
        (∀ (x : (withCircles ha hc hx).Generator) (x' : ↥(torus (range ∘ a) ∩ torus u)),
          x.1 = x'.1 → (x ∈ S ↔ x' ∈ R)) →
        ∃ o : Systems A, HeegaardFloer.HoldsForGenericPath hex fun J' =>
          A.HoldsForGenericPath fun J => Nonempty (o'.signedHomology J'
            (fun x y φ => (∀ μ, IsMaslovIndex (range ∘ a) u φ μ ↔ μ = 1) ∧
              ∀ i n, IsClassMultiplicity (range ∘ a) u (D.w i) φ n ↔ n = 0) R ≃+
            hatGroupOn o J S) from
    fun A A' o' => key _ h.symm A A'.marked A'.nearDiagonal A'.metric A'.isData A'.meetsEveryRegion
      A'.disjoint_closure A'.w_mem A'.exists_isNearlySymmetric o' S' hsame
  rintro u rfl A m V g hd hm hcl hw hex o' R hR
  obtain rfl : R = S := ext fun x => (hR x x rfl).symm
  exact hasSelectedPartners_self hadm hS A ⟨⟨m, V, g, hd, hm⟩, hcl, hw⟩ o'

/-- The closed sets of diagrams with the same circle images are the same sets of points. -/
theorem isClassClosed_of_range_eq {D : BasedDiagram} {a c c' : Fin D.d → Circle → D.Surface}
    {ha : IsDiagramFamily D a} {hc : IsDiagramFamily D c} {hc' : IsDiagramFamily D c'}
    {hx : CurveFamily.Crosses a c} {hx' : CurveFamily.Crosses a c'} (h : range ∘ c' = range ∘ c)
    {S : Set (withCircles ha hc hx).Generator} {S' : Set (withCircles ha hc' hx').Generator}
    (hS : IsClassClosed S) (hsame : ∀ x x', x.1 = x'.1 → (x ∈ S ↔ x' ∈ S')) :
    IsClassClosed S' := by
  suffices key : ∀ (u : Fin D.d → Set D.Surface), range ∘ c = u →
      ∀ R : Set ↥(torus (range ∘ a) ∩ torus u),
        (∀ (x : (withCircles ha hc hx).Generator) (x' : ↥(torus (range ∘ a) ∩ torus u)),
          x.1 = x'.1 → (x ∈ S ↔ x' ∈ R)) →
        ∀ (x y : ↥(torus (range ∘ a) ∩ torus u))
          (φ : WhitneyClass (torus (range ∘ a)) (torus u) x.1 y.1),
          (∀ μ, IsMaslovIndex (range ∘ a) u φ μ ↔ μ = 1) ∧
            (∀ i n, IsClassMultiplicity (range ∘ a) u (D.w i) φ n ↔ n = 0) →
          (x ∈ R ↔ y ∈ R) from key _ h.symm S' hsame
  rintro u rfl R hR x y φ hφ
  exact ((hR x x rfl).symm.trans (hS x y φ hφ)).trans (hR y y rfl)

end FarFloer.Sutured

end
