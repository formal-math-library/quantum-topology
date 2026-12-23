/-
Diagrams and joined components of links, carried along diffeomorphisms.
-/
import Canon.Lemmas.FloerAnalysis.Grid.GridLinkDiagram
import Canon.Lemmas.HeegaardFloer.DiagramPushforward
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.FurtherNotions.KnotFloer.Knotification

/-!
# Links and diffeomorphisms

A diffeomorphism that preserves the orientation carries framed spheres to framed spheres and
diagrams of a knot to diagrams of its image, with the same surface, curves and basepoints.  So a
link that comes from `L` by joining two components comes from the image of `L` too.

## Main definitions

* `FurtherNotions.KnotFloer.carriedSphere`: the image of a framed sphere.

## Main results

* `FurtherNotions.KnotFloer.JoinsComponents.mapDiffeo`: joining components of an image.
* `FurtherNotions.KnotFloer.isKnotDiagram_image`: a diagram of the image of a knot.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer

noncomputable section

namespace FurtherNotions.KnotFloer

section Joins

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {Y₁ : Type*} [TopologicalSpace Y₁] [T2Space Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁]
  [IsManifold (𝓡 3) ∞ Y₁] {o₁ : Manifold.Orientation (𝓡 3) Y₁} (φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y₁)
  (hφ : o.Preserves o₁ φ)

/-- The image of a framed zero-sphere. -/
def carriedSphere (S : Manifold.FramedSphere.Embedding o 0 3) :
    Manifold.FramedSphere.Embedding o₁ 0 3 where
  toFun := φ ∘ S.toFun
  injective' := φ.injective.comp S.injective'
  exists_extension' := by
    obtain ⟨F, hF, hS, ho⟩ := S.exists_extension'
    exact ⟨φ ∘ F, φ.contMDiff.comp hF, fun p => congrArg φ (hS p), fun p => ((hφ _).neg_neg).comp
      (ho p) (φ.mdifferentiable (by simp) _) (hF.mdifferentiable (by simp) _)⟩

include hφ

/-- **A link with two components joined** is one for the image of the first link too. -/
theorem JoinsComponents.mapDiffeo {Y' : Type*} [TopologicalSpace Y'] [T2Space Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} {l : ℕ} {L : Knot.Link (𝓡 3) Y (l + 1)}
    {L' : Knot.Link (𝓡 3) Y' l} (h : JoinsComponents o L o' L') :
    JoinsComponents o₁ (L.mapDiffeo φ) o' L' := by
  obtain ⟨S, i, B, ⟨a, ha, hS⟩, hB, hi, hinj, hio, him, hL, hL'⟩ := h
  have hmem : ∀ y, φ y ∈ (L.mapDiffeo φ).carrier ↔ y ∈ L.carrier := fun y => by
    rw [Knot.Link.carrier_mapDiffeo]
    exact φ.injective.mem_set_image
  refine ⟨carriedSphere φ hφ S, φ ∘ i, B, ⟨a, ha, fun u => ⟨fun w => (hmem _).trans ((hS u).1 w),
    ?_⟩⟩, ?_, fun y => ?_, φ.injective.comp_injOn hinj, fun y hy => ?_, ?_, ?_, fun c s hs => ?_⟩
  · obtain ⟨s, hs, ht⟩ := (hS u).2
    exact ⟨s, congrArg φ hs, ht.mono fun t ⟨w, hw, h⟩ => ⟨w, congrArg φ hw, h⟩⟩
  · obtain ⟨g, h1, h2, h3, h4, h5⟩ := hB
    exact ⟨g, h1, h2, h3, h4, fun u v w θ hθ hw => congrArg φ (h5 u v w θ hθ hw)⟩
  · exact (hi y).comp _ _ (φ.isLocalDiffeomorph _)
  · exact (hφ _).comp (hio y hy) (φ.mdifferentiable (by simp) _)
      ((hi ⟨y, hy⟩).mdifferentiableAt (by simp))
  · rw [image_comp, him, image_compl_eq (f := φ) φ.bijective]
    exact congrArg _ (range_comp _ _).symm
  · rw [hL]
    exact congrArg (fun A => closure (A \ B)) (Set.ext fun y => (hmem _).symm)
  · obtain ⟨a, f, hf, h⟩ := hL' c s hs
    exact ⟨a, f, hf, h.mono fun t ht => congrArg φ ht⟩

end Joins

section Diagrams

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {Y₁ : Type} [TopologicalSpace Y₁] [T2Space Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁]
  [IsManifold (𝓡 3) ∞ Y₁] {o₁ : Manifold.Orientation (𝓡 3) Y₁} (φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y₁)
  (hφ : o.Preserves o₁ φ) {D : AnalyticDiagram o}

/-- The image of an admissible diagram is admissible. -/
theorem isAdmissible_pushforwardDiagram (h : D.IsAdmissible) :
    (FloerAnalysis.pushforwardDiagram D φ hφ).IsAdmissible := by
  have h' := Manifold3.IsAdmissibleDiagram.image φ.toHomeomorph.isEmbedding h
  rw [image_singleton, image_inter φ.toHomeomorph.injective] at h'
  exact h'

/-- **A diagram of a knot** is carried to one of its image. -/
theorem isKnotDiagram_image {K : Knot.Link (𝓡 3) Y 1} {z : D.Surface}
    (h : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) :
    Manifold3.IsKnotDiagram D.genus 1 (φ '' D.lowerBody) (φ '' D.upperBody)
      (fun i => (φ ∘ D.inclusion) ∘ D.lower i) (fun i => (φ ∘ D.inclusion) ∘ D.upper i)
      (fun _ => φ (D.inclusion D.basepoint)) (fun _ => φ (D.inclusion z)) (K.mapDiffeo φ) := by
  have hL : Manifold3.IsLinkDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K :=
    ⟨h.isPointed, fun i => (h.crosses i).elim fun s h => h.elim fun t h => ⟨0, 0, s, t, h⟩,
      h.disjoint_basepoints, h.carrier_inter, h.lower_arcs, h.upper_arcs⟩
  exact FloerAnalysis.Grid.isKnotDiagram_of_isLinkDiagram
    (hL.map_homeomorph φ.toHomeomorph fun _ _ => rfl)

end Diagrams

end FurtherNotions.KnotFloer
