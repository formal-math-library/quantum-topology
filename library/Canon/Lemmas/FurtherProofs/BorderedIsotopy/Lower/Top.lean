/-
The twisted curves for the twist that does nothing.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.OrbitSpace
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.DomainWinding
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Lower.Curves

/-!
# Curves without a twist

For the twist that does nothing the twisted curves are the curves of the diagram, and their
tautological maps are the same.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.isCurve_top_iff`: the curves.
* `BorderedFloer.Isotopy.TwistedDiagram.tautMaps_top`: their tautological maps.
-/

open scoped Manifold
open Set HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy.TwistedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {V : Set H.Surface}

/-- The twisted curves for the twist that does nothing are the curves of the diagram. -/
theorem isCurve_top_iff {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    H.top.IsCurve J x y ρs Pm Pp E u v ↔
      H.toAnalyticBorderedDiagram.IsEmbeddedCurve J x y ρs Pm Pp E u v :=
  have h : H.top.IsLowerMap Pm Pp u v u := ⟨fun _ _ => rfl, fun _ _ => .rfl⟩
  h.isCurve_iff hJ rfl rfl

/-- Their tautological maps are the same. -/
theorem tautMaps_top {n : H.Surface → ℤ}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    tautMaps H.top J x y n ρs = Strips.tautMaps H.toAnalyticBorderedDiagram J x y n ρs := by
  ext w
  constructor
  · rintro ⟨hn, X, _, _, Pm, Pp, E, u, v, hc, hw⟩
    replace hc := (isCurve_top_iff hJ).1 hc
    have hs := Strips.isSimpleCurve_of_isCurve hc
    have := hc.source.1
    have := hc.source.2
    obtain ⟨m, ⟨hm, B, hB, hmB⟩, -⟩ := CurveLocalDegree.exists_isDomain hJ hs
    have he : ∀ a ∉ H.alphaSet ∪ H.betaSet, n a = m a := fun a ha =>
      (hn a ha).unique (Strips.Adjunction.hasWindingAt_domain hs hw hJ ⟨hm, B, hB, hmB⟩ ha)
    refine ⟨X, _, _, Pm, Pp, E, u, v, hc, ⟨fun a ha b hb => ?_, B, hB, fun a ha => ?_⟩, hw⟩
    · rw [he a ha, he b (connectedComponentIn_subset _ _ hb), hm a ha b hb]
    · rw [he a fun h => ha (.inl h), hmB a ha]
  · rintro ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, hw⟩
    exact ⟨fun a ha => Strips.Adjunction.hasWindingAt_domain (Strips.isSimpleCurve_of_isCurve hc)
      hw hJ hn ha, X, _, _, Pm, Pp, E, u, v, (isCurve_top_iff hJ).2 hc, hw⟩

end BorderedFloer.Isotopy.TwistedDiagram
