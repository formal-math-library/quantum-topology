/-
Systems with the signs of capped systems.
-/
import Canon.Lemmas.FloerTheory.SuturedFamily.LinkedCapping
import Canon.Lemmas.FloerTheory.SuturedFamily.Proofs.MixedSystems
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.SystemPullback

/-!
# Systems with capped signs

A system of a balanced diagram has capped signs if around some large compact set a capping and
data on it have a coherent system whose signs of the images are the signs of the counted discs.
Surface decomposition transfers such systems between diagrams and counts with them, as the signs
of a system without this property may differ between generators of one structure.

## Main definitions

* `FarFloer.Sutured.HasCappedSigns`: the property.

## Main results

* `FarFloer.Sutured.exists_hasCappedSigns`: every capped system gives one with its group.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

open Based in
/-- The signs of the counted discs are those of a system of a capping around a compact set outside
which tuples are near the diagonal and regions are outer, for data that contain the pushed paths
and whose generic paths give generic paths of the diagram. -/
def HasCappedSigns (D : BalancedDiagram γ) [Nonempty D.Surface]
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations) : Prop :=
  ∀ h : 0 < D.size, ∃ (K : Set D.Surface) (C : D.Capping K)
    (A : AnalyticData (cappedDiagram C h)) (oC : Systems A),
    IsCompact K ∧ (∀ z : D.SymProduct, (∃ a ∈ points z, a ∉ K) → z ∈ T.nearDiagonal) ∧
    (∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ D.outerRegions) ∧
    RealisesDomains D K ∧ (∀ J : T.Path, A.IsPath (C.pushPath J.1)) ∧
    (∀ (P : T.Path → Prop) (R : _ → Prop), A.HoldsForGenericPath R →
      (∀ (J : T.Path) J', EqOn J' (C.pushPath J.1) (Icc 0 1) → R J' → P J) →
      T.HoldsForGenericPath P) ∧
    Signs.HasWeightedSigns C h or oC fun _ _ _ => 1

open Based in
/-- **From a capped system.**  A system of a capping gives a system with capped signs and with its
hat group at paths with finitely many counted orbits. -/
theorem exists_hasCappedSigns {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface}
    (C : D.Capping K) {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (h : 0 < D.size)
    (hK : IsCompact K)
    (hV : ∀ z : D.SymProduct, (∃ a ∈ points z, a ∉ K) → z ∈ T.nearDiagonal)
    (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ D.outerRegions)
    (hreal : RealisesDomains D K) {A : AnalyticData (cappedDiagram C h)}
    (hA : ∀ J : T.Path, A.IsPath (C.pushPath J.1))
    (hgen : ∀ (P : T.Path → Prop) (R : _ → Prop), A.HoldsForGenericPath R →
      (∀ (J : T.Path) J', EqOn J' (C.pushPath J.1) (Icc 0 1) → R J' → P J) →
      T.HoldsForGenericPath P)
    (oC : Systems A) :
    ∃ or : T.Orientations, HasCappedSigns D T or ∧
      Signs.HasWeightedSigns C h or oC (fun _ _ _ => 1) ∧
      ∀ (J : T.Path) J₁, EqOn J₁ (C.pushPath J.1) (Icc 0 1) → A.IsPath J₁ →
        (∀ x y, Finite (Signs.HatOrbit (D := cappedDiagram C h) J₁ x y)) →
        Nonempty (T.homology J or univ ≃+ hatGroup oC J₁) := by
  obtain ⟨or, hw⟩ := exists_system_weighted C hK h hV hout hreal (fun J => hA J) oC
  exact ⟨or, fun _ => ⟨K, C, A, oC, hK, hV, hout, hreal, hA, hgen, hw⟩, hw,
    fun J _ he hJ₁ hfin =>
      nonempty_homology_equiv_hatGroup_of_weighted hK hV hout hw J (hA J) he hJ₁ hfin⟩

end FarFloer.Sutured

end
