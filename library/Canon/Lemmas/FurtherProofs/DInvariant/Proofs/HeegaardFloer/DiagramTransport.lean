import Canon.HeegaardFloer.OrientationClass
import Canon.Lemmas.HeegaardFloer.DiagramPushforward
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.ChernPairingPushforward

/-!
# Transport of a diagram with a `Spin^c` structure

The diagram carried along an orientation preserving diffeomorphism has the same paths, complexes
and systems of orientations; it is admissible for the carried structure exactly when the diagram
is for the structure, and differences of systems of orientations are carried by the induced
isomorphism of first cohomology.  So a statement on the diagrams of two diffeomorphic manifolds
reduces to one on the diagrams of one manifold.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.isAdmissibleFor_pushforwardDiagram`: admissibility.
* `FurtherProofs.DInvariant.FloerAnalysis.hasOrientationDifference_pushforwardDiagram_iff`: the
  differences. -/

open scoped Manifold ContDiff Polynomial

open Set HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}
  {f : Flavour}

omit [T2Space Y] [CompactSpace Y] [T2Space Y'] [CompactSpace Y'] in
/-- Structures given by fields which the differential carries are carried. -/
theorem isCarriedBy_mk (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') {u : ∀ q : Y, TangentSpace (𝓡 3) q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    {u' : ∀ q : Y', TangentSpace (𝓡 3) q}
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u')
    (huu' : ∀ q, u' (Φ q) = mfderiv (𝓡 3) (𝓡 3) Φ q (u q))
    (hs : SmoothEulerStructure.mk u hu = s) (hs' : SmoothEulerStructure.mk u' hu' = s') :
    IsCarriedBy Φ s s' :=
  ⟨u, hu, u', hu', hs, hs', huu'⟩

/-- The carried diagram is admissible for the carried structure. -/
theorem isAdmissibleFor_pushforwardDiagram {D : AnalyticDiagram o} (h : D.IsAdmissibleFor f s)
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hs : IsCarriedBy Φ s s') :
    (pushforwardDiagram D Φ hΦ).IsAdmissibleFor f s' :=
  ⟨fun hl => (h.1 hl).image Φ hΦ hs, fun hl => (h.2 hl).image Φ hΦ hs⟩

omit [CompactSpace Y] [CompactSpace Y'] in
/-- The difference of two systems of orientations is carried by the isomorphism of first
cohomology. -/
theorem hasOrientationDifference_pushforwardDiagram {D : AnalyticDiagram o}
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) {or or₂ : D.Orientations}
    {G : Set D.Generator} {δ : C(Y, Circle) →* ℤˣ}
    (h : AnalyticDiagram.HasOrientationDifference or or₂ G δ) :
    AnalyticDiagram.HasOrientationDifference (D := pushforwardDiagram D Φ hΦ) or or₂ G
      (δ.comp (ContinuousMap.compMonoidHom' ⟨Φ, Φ.continuous⟩)) := by
  intro x hx φ P θ hc hm hd J hJ r hr b hb
  refine h x hx φ (P ∘ Φ) (θ.comp ⟨Φ, Φ.continuous⟩) hc hm ?_ J hJ r hr b hb
  have h' := hd.image Φ.symm
  have e : ∀ y, Φ.symm.symm y = Φ y := fun _ => rfl
  simpa [pushforwardDiagram, image_image, Function.comp_def, e] using h'

omit [CompactSpace Y] [CompactSpace Y'] in
/-- A difference of the carried diagram is that of the diagram, carried back. -/
theorem hasOrientationDifference_of_pushforwardDiagram {D : AnalyticDiagram o}
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) {or or₂ : D.Orientations}
    {G : Set D.Generator} {δ' : C(Y', Circle) →* ℤˣ}
    (h : AnalyticDiagram.HasOrientationDifference (D := pushforwardDiagram D Φ hΦ) or or₂ G δ') :
    AnalyticDiagram.HasOrientationDifference or or₂ G
      (δ'.comp (ContinuousMap.compMonoidHom' ⟨Φ.symm, Φ.symm.continuous⟩)) := by
  intro x hx φ P θ hc hm hd J hJ r hr b hb
  refine h x hx φ (P ∘ Φ.symm) (θ.comp ⟨Φ.symm, Φ.symm.continuous⟩) hc (fun p hp => ?_) ?_ J hJ r
    hr b hb
  · show HasClassMultiplicity _ _ _ p φ (P (Φ.symm (Φ (D.inclusion p))))
    rw [Φ.symm_apply_apply]
    exact hm p hp
  · exact hd.image Φ

omit [CompactSpace Y] [CompactSpace Y'] in
/-- A homomorphism is the difference on the carried diagram exactly when its pull-back is the
difference on the diagram. -/
theorem hasOrientationDifference_pushforwardDiagram_iff {D : AnalyticDiagram o}
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) {or or₂ : D.Orientations}
    {G : Set D.Generator} {δ : C(Y, Circle) →* ℤˣ} :
    AnalyticDiagram.HasOrientationDifference (D := pushforwardDiagram D Φ hΦ) or or₂ G
      (δ.comp (ContinuousMap.compMonoidHom' ⟨Φ, Φ.continuous⟩)) ↔
    AnalyticDiagram.HasOrientationDifference or or₂ G δ := by
  refine ⟨fun h => ?_, hasOrientationDifference_pushforwardDiagram Φ hΦ⟩
  have h' := hasOrientationDifference_of_pushforwardDiagram Φ hΦ h
  convert h' using 1
  ext θ
  simp [MonoidHom.comp_apply, ContinuousMap.comp_assoc]
  congr
  ext y
  simp

end FurtherProofs.DInvariant.FloerAnalysis

end
