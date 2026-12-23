/-
The handlebodies of 0-framed Hopf links inside `S² × S²`.
-/
import Canon.Knot.Standard
import Canon.Lasagna.Cable
import Canon.Lemmas.Kirby.TwoHandlebodyTransfer
import Canon.Lemmas.Knot.BingBorromean
import Canon.Lemmas.Lasagna.SphereSquare.Handlebody.Complement
import Canon.Lemmas.Manifold3.SlamDunk.Basic

/-!
# The handlebody of a 0-framed Hopf link

One manifold with boundary, embedded in `S² × S²` as the complement of an open ball, is the
2-handlebody of every 0-framed tube of every Hopf link, orientations and order of the components
left aside.

## Main results

* `Lasagna.SphereSquare.Handlebody.exists_handlebody`.
-/

open scoped Manifold ContDiff
open Metric Kirby

noncomputable section

namespace Lasagna.SphereSquare.Handlebody

/-- **The handlebody of a 0-framed Hopf link is `S² × S²` less an open ball.** -/
theorem exists_handlebody :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W)
      (ι : W → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (φ : Ball SphereSquare.productOrientation),
      ContMDiff (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ ι ∧ Function.Injective ι ∧
      (∀ x, o.PreservesAt SphereSquare.productOrientation ι x) ∧
      Set.range ι = (φ.toFun '' Metric.ball 0 1)ᶜ ∧
      ∀ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
        L.UnorientedEquivalent Knot.hopfLink.toSphere → ∀ T : Knot.Tube L, T.IsZeroFramed →
        ∃ g η, IsHandleMaps o T g η := by
  have ht := t2Space_roundedGluing modelTube
  have hc := compactSpace_handlebody
  obtain ⟨o, ho, hdata⟩ := exists_orientation_embedding
  obtain ⟨φ, hφ⟩ := exists_ball_range
  refine ⟨(roundedGluing modelTube).Space, inferInstance, ht, hc, inferInstance, inferInstance, o,
    embedding, φ, contMDiff_embedding, injective_embedding, ho, hφ, fun L hL T hT => ?_⟩
  obtain ⟨σ, ε, hiso⟩ := (hL.trans
    (Knot.BingBorromean.isotopic_toSphere_hopfLink.equivalent.unorientedEquivalent.trans
      (Knot.Link.unorientedEquivalent_reorient Kirby.complexHopf _).symm)).symm
  obtain ⟨ψ, g, η, h⟩ := hdata.exists_of_isotopicB T σ ε hiso fun k => by
    rw [(T.isZeroFramed_iff_sphereLinkingNumber_corePair).1 hT k, sphereLinkingNumber_modelTube]
  exact ⟨g, η, ψ, h⟩

end Lasagna.SphereSquare.Handlebody

end
