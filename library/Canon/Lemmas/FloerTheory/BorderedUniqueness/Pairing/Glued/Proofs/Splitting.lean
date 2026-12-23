/-
The glued surface as a Heegaard surface of a topological space glued from two pieces.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.GluedSplitting

/-!
# The splitting of a space glued from two bordered manifolds

Two represented bordered manifolds are embedded in a space, cover it and meet exactly in their
boundaries, identified through conjugation.  The embedded glued surface is then a pointed
Heegaard diagram of the space; no smooth structure of the space enters, so that the space may be
any glued one, as in the pairing theorem for immersed curves.

## Main results

* `FloerTheory.BorderedUniqueness.exists_embeddedSplitting`: the diagram.
-/

noncomputable section

open scoped Manifold Real
open Set Metric Function Topology BorderedFloer BorderedFloer.PointedMatchedCircle
  BorderedFloer.Gluing

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {W : PointedMatchedCircle k} {H₁ : AnalyticBorderedDiagram W.reverse}
  {H₂ : AnalyticBorderedDiagram W} {Y Y' M : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) Y]
  [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) Y'] [TopologicalSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : W.reverse.Surface → Y}
  {o' : Manifold.Orientation (𝓡∂ 3) Y'} {φ' : W.Surface → Y'} {j : Y → M} {j' : Y' → M}

/-- **The glued surface splits a space glued from two represented manifolds**: embedded there, it
carries a pointed Heegaard diagram of the space. -/
theorem exists_embeddedSplitting (hj₁ : IsEmbedding j) (hj₂ : IsEmbedding j')
    (hun : range j ∪ range j' = univ)
    (heq : ∀ a b, j a = j' b ↔ ∃ x, a = φ (Surface.conj W x) ∧ b = φ' x)
    (h₁ : H₁.Represents o φ) (h₂ : H₂.Represents o' φ') (hd : 0 < H₁.genus + H₂.genus) :
    ∃ (θ : (gluedDiagram H₁ H₂ hd).Surface → M) (U V : Set M),
      IsEmbedding θ ∧ range θ = U ∩ V ∧
      Manifold3.IsPointedHeegaardDiagram (gluedDiagram H₁ H₂ hd).genus (gluedDiagram H₁ H₂ hd).k
        U V
        (fun i => θ ∘ (gluedDiagram H₁ H₂ hd).lower
          (Fin.cast (gluedDiagram H₁ H₂ hd).genus_add_k_sub_one i))
        (fun i => θ ∘ (gluedDiagram H₁ H₂ hd).upper
          (Fin.cast (gluedDiagram H₁ H₂ hd).genus_add_k_sub_one i))
        (θ ∘ (gluedDiagram H₁ H₂ hd).w) := by
  obtain ⟨κ, ed, hκs, hκi, hκf, hκc⟩ := exists_outsideSeamDisc W
  have hκ : IsOutsideDisc W κ ed := ⟨hκs, hκi, hκf, hκc⟩
  obtain ⟨μ, hμs, hμi, hμf⟩ := exists_markedSeamDisc W
  have hμ : IsMarkedDisc W μ := ⟨hμs, hμi, hμf⟩
  obtain ⟨e₁, A, B, t₁, hc₁⟩ := exists_isCutPiece h₁ hκ.conj hμ.conj
  obtain ⟨e₂, A', B', t₂, hc₂⟩ := exists_isCutPiece h₂ hκ hμ
  obtain ⟨θ, hθ, hint, hD⟩ := hc₁.exists_gluedEmbedding hc₂ hκ hμ hj₁ hj₂ hun heq
  exact ⟨θ, _, _, hθ.isEmbedding, hint, hD⟩

end FloerTheory.BorderedUniqueness

end
