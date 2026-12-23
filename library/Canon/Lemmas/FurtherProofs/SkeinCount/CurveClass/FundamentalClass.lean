/-
The class of a curve is the image of the fundamental class.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass

/-!
# The class of a curve by the fundamental class

A compact Riemann surface `S` with boundary has a fundamental class `[S]` in `H₂(S, ∂S; ℤ)`. We show
that a map `u` of `(S, ∂S)` to a pair `(X, L)` has the class `u_*[S]`.

## Main result

* `SkeinCount.existsUnique_fundamentalClass`
-/

open AlgebraicTopology Set
open scoped Manifold

noncomputable section

namespace SkeinCount

/-- **The class of a curve `u` is `u_*[S]`**: exactly one class `[S]` in `H₂(S, ∂S; ℤ)` is that of
all fundamental cycles of `S`, and the map that `u` induces in relative homology carries it to the
class of `u`. -/
theorem existsUnique_fundamentalClass (S : Type) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] :
    ∃! F : relativeHomology ℤ (univ : Set S) ((𝓡∂ 2).boundary S) (subset_univ _) 2,
      (∀ z, Manifold.IsFundamentalCycle (BorderedRiemannSurface.orientation S) z →
        F = relChainClass _ 2 z) ∧
      ∀ {X : Type} [TopologicalSpace X] {L : Set X} (u : C(S, X))
        (hL : MapsTo u ((𝓡∂ 2).boundary S) L) (A),
          HasClass L u A ↔ A = (relativeHomology.map ℤ u (subset_univ _) (subset_univ L)
            (mapsTo_univ u univ) hL 2).hom F := by
  obtain ⟨F, hF, hF'⟩ := existsUnique_hasClass (u := (id : S → S)) continuous_id
    (mapsTo_id ((𝓡∂ 2).boundary S))
  have h : ∀ z, Manifold.IsFundamentalCycle (BorderedRiemannSurface.orientation S) z →
      F = relChainClass _ 2 z := fun z hz =>
    (hF' _ (hasClass_iff.2 ⟨continuous_id, mapsTo_id _, z, hz,
      congrArg _ (Finsupp.mapDomain_id (v := z)).symm⟩)).symm
  refine ⟨F, ⟨h, fun {X} _ {L} u hL A => ?_⟩, fun F' h' => ?_⟩
  · have hA := hF.map u hL
    exact ⟨fun h => (existsUnique_hasClass u.continuous hL).unique h hA, fun h => h ▸ hA⟩
  · obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_surface
      (BorderedRiemannSurface.orientation S)
    exact (h'.1 z hz).trans (h z hz).symm

end SkeinCount
