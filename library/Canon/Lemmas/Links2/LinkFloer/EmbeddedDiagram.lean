/-
Heegaard diagrams of links on an abstract surface that is embedded in a three-manifold.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.Links2.LinkFloer.OfManifold

/-!
# Embedded Heegaard diagrams of links

The surface of a Heegaard diagram of a link is embedded in a three-manifold, as a Heegaard surface
on which the diagram is compatible with an oriented link. Then the components of the diagram are
those of the link.

## Main results

* `Published2.LinkFloer.LinkDiagram.exists_component_equiv_of_embedding`.
-/

open Set HeegaardFloer

open scoped Manifold ContDiff

namespace Published2.LinkFloer.LinkDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The components of a diagram whose surface is embedded in a three-manifold are those of the link
with which the diagram is compatible there: the component of a basepoint corresponds to the
component of the link that runs through it. -/
theorem exists_component_equiv_of_embedding (D : LinkDiagram) {o : Manifold.Orientation (𝓡 3) M}
    {l : ℕ} {L : Knot.Link (𝓡 3) M l} {H₁ H₂ : Set M} {ι : D.Surface → M}
    (h : IsComplexHeegaardDiagram o D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hL : Manifold3.IsLinkDiagram D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ D.z) L) :
    ∃ e : D.Component ≃ Fin l, (∀ i, ι (D.w i) ∈ range (L (e (D.componentOfW i)))) ∧
      ∀ j, ι (D.z j) ∈ range (L (e (D.componentOfZ j))) := by
  obtain ⟨⟨genus, k, d, hd, hpos, S, hS, a, b, w, ha, hb, ha', hb', ht, hw, hw', hl, hu⟩,
    z, hinj, hlz, huz⟩ := D
  obtain rfl : d = genus + k - 1 := by omega
  exact exists_component_equiv (a := a) (b := b) (w' := w) (z' := z) h hpos
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) hL

end Published2.LinkFloer.LinkDiagram
