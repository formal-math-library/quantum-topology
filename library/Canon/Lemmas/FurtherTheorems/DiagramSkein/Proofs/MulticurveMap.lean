/-
The map from the skein module of framed links to that of diagrams, on links drawn by multicurves.
-/
import Canon.Lemmas.MixedLemmas.Skein.Proofs.MarkedBasis
import Canon.Skein.DiagramSkein.Proofs

/-!
# Framed links and diagrams: the map on multicurves

The skein module of framed links of a marked surface and its module of link diagrams both have the
classes of multicurves as a basis, the former those of the multicurves which are diagrams of links.
So there is an injective linear map from the first module to the second which takes the class of
every link drawn by a multicurve to the class of this multicurve.

## Main results

* `MixedLemmas.Skein.exists_linearMap_of_isMulticurve`: the map.
-/

open scoped Manifold ContDiff
open _root_.Skein

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- **From framed links to diagrams.**  There is an injective linear map from the skein module of
framed links of a marked surface to its module of link diagrams which takes the class of every link
drawn by a multicurve to the class of the multicurve.  If the boundary components with marked points
are compact, it is bijective. -/
theorem exists_linearMap_of_isMulticurve (S : MarkedSurface F B) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ f : MarkedSkeinModule S.orientation B R A →ₗ[R] DiagramSkeinModule R A B,
      Function.Injective f ∧
      ((∀ x ∈ B, IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x)) → Function.Surjective f) ∧
      ∀ (L : MarkedLink (𝓡∂ 2) B) (D : SurfaceDiagram B), D.IsMulticurve →
        IsDrawnBy S.orientation L D →
        f (MarkedSkeinModule.mk S.orientation R A L) = DiagramSkeinModule.mk R A D := by
  obtain ⟨b, hb⟩ := exists_basis_markedSkeinModule S R A
  obtain ⟨b', hb'⟩ := multicurveClass_basis_diagramSkeinModule_proved S R A
  have hf : ∀ x, b.constr R (fun c => b' c.1) x =
      Finsupp.linearCombination R (fun c => b' c.1) (b.repr x) := fun x => by
    rw [b.constr_apply, Finsupp.linearCombination_apply]
  refine ⟨b.constr R fun c => b' c.1, fun x y h => ?_, fun hc => ?_, fun L D hD hL => ?_⟩
  · rw [hf, hf] at h
    exact b.repr.injective ((b'.linearIndependent.comp _ Subtype.val_injective) h)
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← b'.span_eq, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact ⟨b ⟨c, FurtherNotions.MarkedLinks.exists_isDrawnBy S hc c⟩, b.constr_basis R _ _⟩
  · have hDc : D ∈ MulticurveClass.of D hD := ⟨hD, SurfaceDiagram.IsotopicB.refl _⟩
    rw [(hb ⟨_, D, hDc, L, hL⟩ D hDc _).1 ⟨D, L, rfl, hD, hL, rfl⟩, b.constr_basis, hb' _ D hDc]

end MixedLemmas.Skein
