/-
The numbered diagrams of a link of the proofs and the official Heegaard diagrams of a link.
-/
import Canon.Lemmas.FloerAnalysis.LINK.DiagramUnnumbered
import Canon.Lemmas.Links2.LinkFloer.OfManifold
import Canon.Lemmas.Links2.Proofs.LinkFloer.Diagram
import Canon.Published2.LinkFloer.DiagramOf

/-!
# Numbered diagrams of a link are the official diagrams of the link

The proofs say of a diagram with numbered pairs of points that it is a diagram of an oriented link
in a three-manifold, the pair `i` lying on a given component.  Then its further points are a second
family of basepoints, and it is an official diagram of the link with the same labels.

## Main results

* `Published2.Links.LinkFloerDiagramOf.isDiagramOfLink_ofLinkDiagram`: an official diagram is one of
  the link if and only if it is one in the sense of the proofs, in any numbering.
* `Published2.Links.LinkFloerDiagramOf.isDiagramOfLink_iff`: the two notions agree.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Link
open scoped Manifold ContDiff
open Published2.LinkFloer (LinkDiagram)

namespace Published2.Links.LinkFloerDiagramOf

open LinkFloerDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {k r : ℕ} {L : Knot.Link (𝓡 3) M r}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pairs of basepoints of a diagram of a link may be taken in another order. -/
theorem isLinkDiagram_reindex {g : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M}
    {w z : Fin k → M} (h : Manifold3.IsLinkDiagram g k H₁ H₂ α β w z L) (σ : Fin k ≃ Fin k) :
    Manifold3.IsLinkDiagram g k H₁ H₂ α β (w ∘ σ) (z ∘ σ) L where
  isPointed := ⟨isPointedHeegaardDiagram_reindex h.isPointed.1 σ,
    isPointedHeegaardDiagram_reindex h.isPointed.2 σ⟩
  crosses i := h.crosses (σ i)
  disjoint_basepoints := by
    rw [σ.surjective.range_comp, σ.surjective.range_comp]
    exact h.disjoint_basepoints
  carrier_inter := by
    rw [σ.surjective.range_comp, σ.surjective.range_comp]
    exact h.carrier_inter
  lower_arcs := h.lower_arcs
  upper_arcs := h.upper_arcs

/-- **Official diagrams of a link in the proofs.**  An official Heegaard diagram with a numbering
`σ` of its basepoints is a diagram of a link in the sense of the proofs if and only if it is an
official diagram of the link. -/
theorem isDiagramOfLink_ofLinkDiagram (D : LinkDiagram) (σ : Fin k ≃ Fin D.k)
    (c : Fin D.k → Fin r) :
    (ofLinkDiagram D σ).IsDiagramOfLink o L (c ∘ σ) ↔ D.IsLinkDiagramOf o L c := by
  obtain rfl : k = D.k := by simpa using Fintype.card_congr σ
  constructor
  · rintro ⟨H₁, H₂, ι, h, hL, hwz⟩
    have hw : (ι ∘ D.w ∘ σ) ∘ σ.symm = ι ∘ D.w :=
      funext fun i => congrArg (ι ∘ D.w) (σ.apply_symm_apply i)
    have hz : (ι ∘ D.z ∘ σ) ∘ σ.symm = ι ∘ D.z :=
      funext fun i => congrArg (ι ∘ D.z) (σ.apply_symm_apply i)
    refine ⟨H₁, H₂, ι, { h with isPointed := ?_ }, ?_, fun i => ?_⟩
    · exact hw ▸ isPointedHeegaardDiagram_reindex h.isPointed σ.symm
    · exact hw ▸ hz ▸ isLinkDiagram_reindex hL σ.symm
    · simpa [ofLinkDiagram] using hwz (σ.symm i)
  · rintro ⟨H₁, H₂, ι, h, hL, hwz⟩
    exact ⟨H₁, H₂, ι, { h with isPointed := isPointedHeegaardDiagram_reindex h.isPointed σ },
      isLinkDiagram_reindex hL σ, fun i => hwz (σ i)⟩

/-- The further points of a diagram of a link are a second family of basepoints. -/
theorem hasSecondFamily {P : LinkPointed k} {comp : Fin k → Fin r}
    (h : P.IsDiagramOfLink o L comp) : HasSecondFamily P := by
  have hk := P.k_eq
  obtain ⟨H₁, H₂, ι, h, hL, -⟩ := h
  obtain ⟨⟨genus, k', d, hd, hpos, S, hS, a, b, w, ha, hb, ha', hb', ht, hw, hw', hl, hu⟩,
    v, z, hv, hr⟩ := P
  obtain rfl : k' = k := hk
  obtain rfl : d = genus + k' - 1 := by omega
  let E : LinkDiagram := LinkDiagram.ofComplex h hpos (a := a) (b := b) (w' := v) (z' := z)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) hL
  exact ⟨E.basepoint_injective, E.lower_component_z, E.upper_component_z⟩

/-- **The diagrams of a link of the proofs are the official ones.**  A numbered diagram is a diagram
of the link `L` with the pair `i` on the component `comp i` if and only if its further points are a
second family of basepoints and the official diagram that it gives is a diagram of `L` with the same
labels. -/
theorem isDiagramOfLink_iff (P : LinkPointed k) (comp : Fin k → Fin r) :
    P.IsDiagramOfLink o L comp ↔ ∃ h : HasSecondFamily P,
      (toLinkDiagram P h).IsLinkDiagramOf o L (comp ∘ (numbering P).symm) := by
  have key (h : HasSecondFamily P) : P.IsDiagramOfLink o L comp ↔
      (toLinkDiagram P h).IsLinkDiagramOf o L (comp ∘ (numbering P).symm) := by
    have e : ofLinkDiagram (toLinkDiagram P h) (numbering P) = P :=
      congrArg Subtype.val ((LinkFloerDiagram.equiv k).symm_apply_apply ⟨P, h⟩)
    refine Iff.trans ?_ (isDiagramOfLink_ofLinkDiagram (toLinkDiagram P h) (numbering P) _)
    rw [e]
    exact iff_of_eq (congrArg (P.IsDiagramOfLink o L)
      (funext fun i => congrArg comp ((numbering P).symm_apply_apply i).symm))
  exact ⟨fun h => ⟨hasSecondFamily h, (key _).1 h⟩, fun ⟨h, h'⟩ => (key h).2 h'⟩

end Published2.Links.LinkFloerDiagramOf
