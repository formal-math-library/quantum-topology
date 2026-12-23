/-
Pointed Heegaard diagrams with any number of circles from two cut balls.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SplittingOfCuts
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.ProductCutBall

/-!
# Diagrams from cut balls

A closed surface of genus `g` is embedded, and two bodies that meet in it and cover the space are
cut into balls along `g` lower and `g` upper circles.  With a basepoint off the circles they form
a pointed Heegaard diagram; the sphere without circles is included.

## Main results

* `FurtherProofs.ContactClass.isPointedHeegaardDiagram_of_cuts`.
-/

open Set Metric Function Topology BorderedFloer.Gluing Manifold3

noncomputable section

namespace FurtherProofs.ContactClass

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] {S : Type*} [TopologicalSpace S]
  [CompactSpace S] {g : ℕ} {θ : S → M}

/-- One side of the surface: a handlebody in which the circles bound discs, and in which every
component of the surface off the circles holds the basepoint. -/
private theorem exists_side (hS : Surface.IsOfType S g 0 0) (hθ : IsEmbedding θ)
    {γ : Fin g → Circle → S} (hγ : ∀ i, IsEmbedding (γ i)) {A B : Set M} (hAB : A ∩ B = range θ)
    {G : E3 → M} {d : Fin g × Bool → E2 → E3}
    (h : IsBallCut A (range θ) (fun i => range (θ ∘ γ i)) G d) {w : S} (hw : w ∉ circleSet γ) :
    (∃ e : A ≃ₜ Manifold3.handlebody g, ∀ x : A,
      (x : M) ∈ B ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)) ∧
    (∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ A ∧
      (∀ z, F z ∈ B ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = (θ ∘ γ i) u) ∧
    ∀ x ∈ range θ \ circleSet (fun i => θ ∘ γ i), ∃! _i : Fin 1,
      θ w ∈ connectedComponentIn (range θ \ circleSet fun i => θ ∘ γ i) x := by
  have hmem : ∀ {x}, x ∈ A → (x ∈ B ↔ x ∈ range θ) := fun hx => by
    rw [← hAB]
    exact ⟨fun hB => ⟨hx, hB⟩, fun h' => h'.2⟩
  have hk := FarFloer.LensSpace.isConnected_sdiff_curves h
  refine ⟨?_, fun i => ?_, fun x hx => ⟨0, ?_, fun _ _ => Subsingleton.elim _ _⟩⟩
  · obtain ⟨Φ, hΦ⟩ := h.exists_homeomorph_handlebody (Equiv.refl _)
      (isCompact_range hθ.continuous).isClosed (hS.of_homeomorph hθ.toHomeomorph)
      (fun i => ⟨fun u => ⟨θ (γ i u), mem_range_self _⟩,
        IsEmbedding.subtypeVal.of_comp_iff.1 (hθ.comp (hγ i)), by
          ext ⟨x, hx⟩
          simp [Subtype.ext_iff]⟩)
      (fun i j hij => FarFloer.LensSpace.disjoint_curves_of_isBallCut h hij) hk
    exact ⟨Φ, fun x => (hmem x.2).trans (hΦ x)⟩
  · obtain ⟨F, hF, hFA, hFr, hFc⟩ := h.exists_disc_of_circle (i := i) (hθ.comp (hγ i)) rfl
    exact ⟨F, hF, hFA, fun z => (hmem (hFA (mem_range_self z))).trans (hFr z), hFc⟩
  · refine hk.isPreconnected.subset_connectedComponentIn hx Subset.rfl
      ⟨mem_range_self w, fun h => ?_⟩
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
    exact hw (mem_iUnion.2 ⟨i, u, hθ.injective hu⟩)

/-- **A pointed Heegaard diagram from two cut balls.** -/
theorem isPointedHeegaardDiagram_of_cuts (hS : Surface.IsOfType S g 0 0) (hθ : IsEmbedding θ)
    {H₁ H₂ : Set M} (hr : range θ = H₁ ∩ H₂) (hun : H₁ ∪ H₂ = univ) {a b : Fin g → Circle → S}
    (ha : ∀ i, IsEmbedding (a i)) (hb : ∀ i, IsEmbedding (b i)) {G₁ G₂ : E3 → M}
    {d₁ d₂ : Fin g × Bool → E2 → E3}
    (h₁ : IsBallCut H₁ (range θ) (fun i => range (θ ∘ a i)) G₁ d₁)
    (h₂ : IsBallCut H₂ (range θ) (fun i => range (θ ∘ b i)) G₂ d₂)
    (hab : ∀ p ∈ circleSet a ∩ circleSet b,
      ∃ c, IsCrossingChart univ (circleSet a) (circleSet b) p c) {w : S}
    (hw : w ∉ circleSet a ∪ circleSet b) :
    IsPointedHeegaardDiagram g 1 H₁ H₂ (fun i : Fin g => θ ∘ a i) (fun i : Fin g => θ ∘ b i)
      fun _ => θ w := by
  obtain ⟨he₁, hd₁, hc₁⟩ := exists_side hS hθ ha hr.symm h₁ fun h => hw (Or.inl h)
  obtain ⟨he₂, hd₂, hc₂⟩ := exists_side hS hθ hb ((inter_comm H₂ H₁).trans hr.symm) h₂
    fun h => hw (Or.inr h)
  have hcs : ∀ γ : Fin g → Circle → S, circleSet (fun i => θ ∘ γ i) = θ '' circleSet γ :=
    fun γ => by simp only [circleSet, image_iUnion, range_comp]
  rw [hr] at hc₁ hc₂
  exact
  { isHeegaardSplitting := ⟨hun, he₁, he₂⟩
    lower_isEmbedding := fun i => hθ.comp (ha i)
    upper_isEmbedding := fun i => hθ.comp (hb i)
    lower_subset := fun i => hr ▸ range_comp_subset_range _ _
    upper_subset := fun i => hr ▸ range_comp_subset_range _ _
    lower_disjoint := fun i j hij => FarFloer.LensSpace.disjoint_curves_of_isBallCut h₁ hij
    upper_disjoint := fun i j hij => FarFloer.LensSpace.disjoint_curves_of_isBallCut h₂ hij
    lower_bounds := hd₁
    upper_bounds := hd₂
    transverse := fun p hp => by
      rw [hcs, hcs, ← image_inter hθ.injective] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨c, hc⟩ := hab q hq
      rw [hcs, hcs, ← hr, ← image_univ]
      exact ⟨_, hc.imageChart hθ⟩
    basepoint_pos := one_pos
    basepoint_injective := injective_of_subsingleton _
    basepoint_mem := fun _ => ⟨hr ▸ mem_range_self _, by
      rw [hcs, hcs, ← image_union, hθ.injective.mem_set_image]
      exact hw⟩
    lower_component := hc₁
    upper_component := hc₂ }

end FurtherProofs.ContactClass
