/-
Admissibility and differences of orientations of diagrams carried along diffeomorphisms.
-/
import Canon.HeegaardFloer.Invariance
import Canon.HeegaardFloer.OrientationClass
import Canon.Lemmas.HeegaardFloer.ChernPairingPushforward
import Canon.Lemmas.HeegaardFloer.DiagramPushforward

/-!
# Transport of a diagram with a `Spin^c` structure

The diagram carried along an orientation preserving diffeomorphism has the same paths, complexes
and systems of orientations; it is admissible for the carried structure exactly when the diagram
is for the structure, and differences of systems of orientations are carried by the induced
isomorphism of first cohomology.  So a statement on the diagrams of two diffeomorphic manifolds
reduces to one on the diagrams of one manifold.

## Main results

* `FloerAnalysis.isAdmissibleFor_pushforwardDiagram`: admissibility.
* `FloerAnalysis.hasOrientationDifference_pushforwardDiagram_iff`: the differences.
* `FloerAnalysis.exists_transport`: a diagram of the second manifold with all of these.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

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

/-- **Transport.**  For an orientation preserving diffeomorphism and a structure carried by it,
every diagram of the first manifold gives one of the second with the same genus and complexes and
systems of orientations, admissible for the carried structure in every flavour in which the
diagram is for the structure, whose generators of the structure and generic paths are the same. -/
theorem exists_transport (D : AnalyticDiagram o) (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
    (hΦ : o.Preserves o' Φ) (hs : IsCarriedBy Φ s s') :
    ∃ D' : AnalyticDiagram o', D'.genus = D.genus ∧
      (∀ f, D.IsAdmissibleFor f s → D'.IsAdmissibleFor f s') ∧
      ∃ (toStructurePath : D.StructurePath ≃ D'.StructurePath)
        (tr : D.Orientations ≃ D'.Orientations),
        (∀ P : D'.StructurePath → Prop, D'.HoldsForGenericPath P ↔
          D.HoldsForGenericPath fun J => P (toStructurePath J)) ∧
        (∀ or or₂ δ, AnalyticDiagram.HasOrientationDifference (tr or) (tr or₂)
            (D'.spinGenerators s') (δ.comp (ContinuousMap.compMonoidHom' ⟨Φ, Φ.continuous⟩)) ↔
          AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ) ∧
        (∀ or or₂, D'.AreEquivalent (tr or) (tr or₂) (D'.spinGenerators s') ↔
          D.AreEquivalent or or₂ (D.spinGenerators s)) ∧
        ∀ f J, Nonempty (D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
            D'.homology (toStructurePath J) f (D'.spinGenerators s')) ∧
          ∀ or, Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
            D'.integralHomology (tr or) (toStructurePath J) f (D'.spinGenerators s')) := by
  refine ⟨pushforwardDiagram D Φ hΦ, rfl,
    fun f h => isAdmissibleFor_pushforwardDiagram h Φ hΦ hs, Equiv.refl _, Equiv.refl _, ?_⟩
  rw [spinGenerators_pushforwardDiagram D Φ hΦ hs]
  exact ⟨fun P => Iff.rfl, fun or or₂ δ => hasOrientationDifference_pushforwardDiagram_iff Φ hΦ,
    fun or or₂ => Iff.rfl, fun f J => ⟨⟨LinearEquiv.refl _ _⟩, fun or => ⟨LinearEquiv.refl _ _⟩⟩⟩

end FloerAnalysis

end
