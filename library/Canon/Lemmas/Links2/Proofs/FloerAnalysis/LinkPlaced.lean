import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedWithPairs
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Successor

/-!
# Placed diagrams of links and the official Heegaard diagrams of links

The proofs about link Floer homology move a diagram of a link about in the three-manifold, and ask
of the moving diagram only that it is placed for the link,
`FloerAnalysis.Link.LinkPointed.IsPlacedFor`: the circles bound discs off the link and the arcs of
the link have shadows in the surface, both up to homotopy.  The official notion
`Manifold3.IsLinkDiagram` asks for embedded discs.

* Every official diagram of a link is placed for it, once the further points are paired along the
  lower arcs.
* A placed diagram is official exactly if its circles form an official pointed diagram with both
  kinds of basepoints and the arcs of the link bound embedded half discs.

## Main results

* `Published2.Links.FloerAnalysis.exists_isPlacedFor_of_isLinkDiagram`
* `Published2.Links.FloerAnalysis.isLinkDiagram_iff_of_isPlacedFor`
-/

open Set Filter Topology HeegaardFloer
open scoped Manifold ContDiff

namespace Published2.Links.FloerAnalysis

open _root_.FloerAnalysis _root_.FloerAnalysis.Link

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {L : Knot.Link (𝓡 3) M.carrier r}
  {P : LinkPointed k} {comp : Fin k → Fin r}

/-- **Official diagrams of links are placed.**  Let a numbered diagram `P` on the Heegaard surface
of a splitting of a connected three-manifold be an official diagram of the link `L`, the basepoints
with the number `i` lying on the component `comp i`.  Then for some permutation of the points `z`
inside the components it is placed for `L` at the interior of the lower handlebody. -/
theorem exists_isPlacedFor_of_isLinkDiagram [ConnectedSpace M.carrier] {H₁ H₂ : Set M.carrier}
    {ι : P.D.Surface → M.carrier}
    (hD : IsComplexHeegaardDiagram (Manifold.Orientation.ofOther M.orientation)
      P.D.genus k H₁ H₂ (fun i => ι ∘ P.D.lower (Fin.cast P.genus_add_sub_one i))
      (fun i => ι ∘ P.D.upper (Fin.cast P.genus_add_sub_one i)) (ι ∘ P.w) ι)
    (hL : Manifold3.IsLinkDiagram P.D.genus k H₁ H₂
      (fun i => ι ∘ P.D.lower (Fin.cast P.genus_add_sub_one i))
      (fun i => ι ∘ P.D.upper (Fin.cast P.genus_add_sub_one i)) (ι ∘ P.w) (ι ∘ P.z) L)
    (hwz : ∀ i, ι (P.w i) ∈ range (L (comp i)) ∧ ι (P.z i) ∈ range (L (comp i))) :
    ∃ τ : Equiv.Perm (Fin k), (∀ i, comp (τ i) = comp i) ∧
      (P.withZ (P.z ∘ τ)).IsPlacedFor L comp (interior H₁) ι :=
  LinkPointed.exists_perm_isPlacedFor hD hL hwz

/-- **The placed diagrams that are official.**  Let a diagram be placed for the link `L` at the side
`U`, and let `α` and `β` be families of circles, such as its own.  With its basepoints they form an
official diagram of `L`, the closure of `U` being the lower and the complement of `U` the upper
handlebody, exactly if they form an official pointed Heegaard diagram with either kind of basepoints
and the arcs of the link on either side bound disjoint embedded half discs off the circles of that
side. -/
theorem isLinkDiagram_iff_of_isPlacedFor {U : Set M.carrier} {e : P.D.Surface → M.carrier}
    (h : P.IsPlacedFor L comp U e) {α β : Fin (P.D.genus + k - 1) → Circle → M.carrier} :
    Manifold3.IsLinkDiagram P.D.genus k (closure U) Uᶜ α β (e ∘ P.w) (e ∘ P.z) L ↔
      (Manifold3.IsPointedHeegaardDiagram P.D.genus k (closure U) Uᶜ α β (e ∘ P.w) ∧
        Manifold3.IsPointedHeegaardDiagram P.D.genus k (closure U) Uᶜ α β (e ∘ P.z)) ∧
      (∃ D : Fin k → Metric.closedBall (0 : ℂ) 1 → M.carrier,
        (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ closure U \ Manifold3.circleSet α) ∧
        (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
        (∀ i (x : Metric.closedBall (0 : ℂ) 1), D i x ∈ Uᶜ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
        (∀ i (x : Metric.closedBall (0 : ℂ) 1),
          D i x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
        L.carrier ∩ closure U ⊆ ⋃ i, range (D i)) ∧
      ∃ D : Fin k → Metric.closedBall (0 : ℂ) 1 → M.carrier,
        (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ Uᶜ \ Manifold3.circleSet β) ∧
        (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
        (∀ i (x : Metric.closedBall (0 : ℂ) 1),
          D i x ∈ closure U ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
        (∀ i (x : Metric.closedBall (0 : ℂ) 1),
          D i x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
        L.carrier ∩ Uᶜ ⊆ ⋃ i, range (D i) := by
  refine ⟨fun hL => ⟨hL.isPointed, hL.lower_arcs, hL.upper_arcs⟩,
    fun ⟨hp, hl, hu⟩ => ⟨hp, fun i => ?_, ?_, ?_, hl, hu⟩⟩
  · obtain ⟨s, hs, hs'⟩ := h.crossesOut i
    obtain ⟨t, ht, ht'⟩ := h.crossesIn i
    obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hs'.and ht')
    refine ⟨comp i, comp i, s, t, ε, hε, by simpa using hs, by simpa using ht, fun u hu => ?_⟩
    have := hsub hu
    simp only [Knot.Link.toCircle_exp, mem_ofPred_eq] at this
    exact ⟨fun h' => h' this.1.2, this.1.1, this.2.2, fun h' => h' this.2.1⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact h.w_ne_z i j (h.isEmbedding.injective hj).symm
  · have hf : closure U ∩ Uᶜ = frontier U := by
      rw [(BP.isOpen_of_isSide h.isSide).frontier_eq, sdiff_eq]
    rw [hf, h.inter_eq, image_union, ← range_comp, ← range_comp]

end Published2.Links.FloerAnalysis
