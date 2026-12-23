import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Chain
import Canon.Lemmas.Links3.Proofs.FloerAnalysis.ComplexDiagram

/-!
# Doubly pointed diagrams of a knot

The diagrams of Floer theory live on abstract closed Riemann surfaces.  Such a diagram with a second
family of basepoints is a diagram of a knot exactly when its surface is a Heegaard surface on which
its circles and basepoints form an official Heegaard diagram of the knot; that the circles are
smooth there and cross with signs is no further condition.

## Main results

* `Published3.Links.isKnotDiagramOf_iff`: any number of basepoints, any oriented 3-manifold.
* `Published3.Links.isDoublyPointedDiagramOf_iff`: doubly pointed diagrams of knots in the sphere.
-/

open HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Diagrams of a knot.**  An abstract diagram is a diagram of the knot `K` exactly when a complex
structure on a Heegaard surface makes it an official Heegaard diagram of `K`. -/
theorem isKnotDiagramOf_iff {D : PointedDiagram} {o : Manifold.Orientation (𝓡 3) M}
    {z : Fin D.k → D.Surface} {K : Knot.Link (𝓡 3) M 1} :
    D.IsKnotDiagramOf o z K ↔ ∃ (H₁ H₂ : Set M) (ι : D.Surface → M),
      IsSurfaceComplexStructure o D.genus H₁ H₂ ι ∧
        Manifold3.IsKnotDiagram D.genus D.k H₁ H₂
          (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
          (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ z) K := by
  refine ⟨fun ⟨H₁, H₂, ι, h, hK⟩ => ⟨H₁, H₂, ι, h.complexStructure, hK⟩,
    fun ⟨H₁, H₂, ι, h, hK⟩ => ⟨H₁, H₂, ι, ?_, hK⟩⟩
  exact isComplexHeegaardDiagram_of_crosses h hK.isPointed.1
    (fun _ => D.lower_isSmoothEmbedding _) (fun _ => D.upper_isSmoothEmbedding _)
    fun _ _ => D.transverse _ _

/-- **Doubly pointed diagrams of a knot** in the three-sphere. -/
theorem isDoublyPointedDiagramOf_iff {P : DoublyPointed}
    {K : Knot.Link (𝓡 3) ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    MinusLaws.IsDoublyPointedDiagramOf P K ↔
      ∃ (H₁ H₂ : Set ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (ι : P.D.Surface → _),
        IsSurfaceComplexStructure (Manifold.sphereOrientation 3) P.D.genus H₁ H₂ ι ∧
          Manifold3.IsKnotDiagram P.D.genus P.D.k H₁ H₂
            (fun i => ι ∘ P.D.lower (Fin.cast P.D.genus_add_k_sub_one i))
            (fun i => ι ∘ P.D.upper (Fin.cast P.D.genus_add_k_sub_one i)) (ι ∘ P.D.w)
            (fun _ => ι P.z) K :=
  isKnotDiagramOf_iff

end Published3.Links
