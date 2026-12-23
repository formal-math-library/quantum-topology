import Canon.Bridge.Proofs.Heegaard.Moves
import Canon.Bridge.Proofs.Heegaard.PantsMap

/-!
# Handleslides

On an embedded Heegaard surface the handleslides of systems of curves are the handleslides of
pointed Heegaard diagrams. The pair of pants is a subset of the surface in one notion and a map of
the standard pair of pants in the other.

## Main results

* `Published3.Links.Heegaard.isCircleSlide_iff`: the two notions agree for one family of circles.
* `Published3.Links.Heegaard.isHandleslide_iff`: the two notions agree for diagrams.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Heegaard

open Canon.Floer.Heegaard

/-- The boundary of the standard pair of pants consists of its three circles. -/
theorem mem_manifoldBoundary_discWithHoles (z : Manifold3.discWithHoles 2) :
    z ∈ Canon.manifoldBoundary 2 (Manifold3.discWithHoles 2) ↔
      (‖(z : ℂ)‖ = 3 ∨ ‖(z : ℂ)‖ = 1 / 4) ∨ ‖(z : ℂ) - 1‖ = 1 / 4 := by
  rw [← Subtype.val_injective.mem_set_image, Canon.image_manifoldBoundary_eq_frontier
    (n := 2) Complex.finrank_real_complex (Manifold3.isClosed_discWithHoles 2),
    Manifold3.frontier_discWithHoles]
  constructor
  · rintro ⟨-, h | ⟨k, hk, h⟩⟩
    · exact Or.inl (Or.inl (h.trans (by norm_num)))
    · interval_cases k
      · exact Or.inl (Or.inr (by simpa using h))
      · exact Or.inr (by simpa using h)
  · rintro ((h | h) | h)
    · exact ⟨z.2, Or.inl (Eq.trans h (by norm_num))⟩
    · exact ⟨z.2, Or.inr ⟨0, by norm_num, by simpa using h⟩⟩
    · exact ⟨z.2, Or.inr ⟨1, by norm_num, by simpa using h⟩⟩

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {ι : X → M}

/-- A map of the standard pair of pants to the image of an embedding comes from a subset that is a
disc with two holes. -/
theorem exists_pants (hι : IsEmbedding ι) {Q : C(Manifold3.discWithHoles 2, M)} (hQ : IsEmbedding Q)
    (hr : range Q ⊆ range ι) {a b c : Set X}
    (h : ({Q '' {z | ‖(z : ℂ)‖ = 3}, Q '' {z | ‖(z : ℂ)‖ = 1 / 4},
      Q '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}} : Set (Set M)) = {ι '' a, ι '' b, ι '' c}) :
    ∃ P : Set X, ι '' P = range Q ∧ Nonempty (P ≃ₜ Canon.discWithHoles 2) ∧
      Subtype.val '' Canon.manifoldBoundary 2 P = a ∪ b ∪ c := by
  have hP : ι '' (ι ⁻¹' range Q) = range Q := image_preimage_eq_of_subset hr
  obtain ⟨F, hF⟩ := Bridge.exists_planeHomeomorph_discWithHoles 2
  let ψ : Manifold3.discWithHoles 2 ≃ₜ (ι ⁻¹' range Q : Set X) :=
    hQ.toHomeomorph.trans ((Homeomorph.setCongr hP.symm).trans (hι.homeomorphImage _).symm)
  have hψ : ∀ z, ι (ψ z) = Q z := fun z =>
    congrArg Subtype.val ((hι.homeomorphImage (ι ⁻¹' range Q)).apply_symm_apply _)
  refine ⟨ι ⁻¹' range Q, hP, ⟨ψ.symm.trans (F.subtype fun z => (hF z).symm)⟩,
    hι.injective.image_injective ?_⟩
  have hsum := congrArg sUnion h
  simp only [sUnion_insert, sUnion_singleton, ← image_union, ← union_assoc] at hsum
  rw [← hsum, ← Canon.image_manifoldBoundary (n := 2) ψ, image_image, image_image]
  exact (image_congr fun z _ => hψ z).trans
    (congrArg (image Q) (Set.ext mem_manifoldBoundary_discWithHoles))

variable {m k : ℕ} {w : Fin k → X} {c c' : Fin m → Set X} {γ γ' : Fin m → Circle → M}

/-- The image of a connected set under an embedding is connected only if the set is. -/
theorem isConnected_of_image (hι : IsEmbedding ι) {s : Set X} (h : IsConnected (ι '' s)) :
    IsConnected s :=
  ⟨h.nonempty.of_image, hι.isInducing.isPreconnected_image.1 h.isPreconnected⟩

/-- **Handleslides of one family.** A family of curves slides to another exactly when the images of
their circles under an embedding of the surface do. -/
theorem isCircleSlide_iff (hι : IsEmbedding ι) (hγ : ∀ i, Continuous (γ i))
    (hγ' : ∀ i, Continuous (γ' i)) (hc : ∀ i, range (γ i) = ι '' c i)
    (hc' : ∀ i, range (γ' i) = ι '' c' i) :
    CurveSystem.IsCircleSlide w c c' ↔
      Manifold3.IsCircleHandleslide (range ι) (ι '' range w) γ γ' := by
  have hconn : ∀ {a : Circle → M} {s : Set X}, Continuous a → range a = ι '' s → IsConnected s :=
    fun ha h => isConnected_of_image hι (h ▸ isConnected_range ha)
  constructor
  · rintro ⟨i, j, hij, hsame, P, ⟨φ⟩, hbd, hPw, hPl, hi, hj, hj'⟩
    obtain ⟨Q, hQ, hQr, h⟩ := Bridge.exists_pantsMap hι φ hbd hi hj hj'
    refine ⟨i, j, hij, fun l hl => by rw [hc', hc, hsame l hl], Q, hQ, ?_, fun l hli hlj => ?_, ?_⟩
    · rw [hQr, ← image_univ, ← image_sdiff hι.injective]
      exact image_mono fun x hx => ⟨trivial, disjoint_left.1 hPw hx⟩
    · rw [hQr, hc]
      exact disjoint_image_of_injective hι.injective (hPl l hli hlj)
    · rw [h, hc, hc, hc']
  · rintro ⟨i, j, hij, hsame, Q, hQ, hQr, hQl, h⟩
    rw [hc, hc, hc'] at h
    obtain ⟨P, hP, hφ, hbd⟩ := exists_pants hι hQ (hQr.trans sdiff_subset) h
    refine ⟨i, j, hij, fun l hl => hι.injective.image_injective ?_, P, hφ, hbd, ?_,
      fun l hli hlj => ?_, hconn (hγ i) (hc i), hconn (hγ j) (hc j), hconn (hγ' j) (hc' j)⟩
    · show ι '' c' l = ι '' c l
      rw [← hc', ← hc, hsame l hl]
    · refine disjoint_left.2 fun x hx hx' => ?_
      exact (hQr (hP ▸ mem_image_of_mem ι hx)).2 (mem_image_of_mem ι hx')
    · refine disjoint_left.2 fun x hx hx' => ?_
      exact disjoint_left.1 (hQl l hli hlj) (hP ▸ mem_image_of_mem ι hx)
        (hc l ▸ mem_image_of_mem ι hx')

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- **Handleslides of diagrams.** Let the surface of the diagram `H` be a Heegaard surface whose two
sides contain discs bounded by its circles, so that the circles form a pointed Heegaard diagram of
the splitting. Then the handleslides of `H` are the handleslides of this diagram: the new circles
bound discs again. -/
theorem isHandleslide_iff [T2Space M] {H H' : PointedHeegaardDiagram} {ι : H.surface → M}
    {H₁ H₂ : Set M} (hι : IsEmbedding ι) (hr : range ι = H₁ ∩ H₂)
    {α β : Fin (H.genus + H.numBasepoints - 1) → Circle → M}
    (hα : ∀ i, range (α i) = ι '' H.curves.alpha i) (hβ : ∀ i, range (β i) = ι '' H.curves.beta i)
    (hD : Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β
      (ι ∘ H.curves.base))
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    (hc : H.IsCurveChange c H') :
    H.curves.IsHandleslide c ↔ c.base = H.curves.base ∧
      ∃ α' β', (∀ i, range (α' i) = ι '' c.alpha i) ∧ (∀ i, range (β' i) = ι '' c.beta i) ∧
        Manifold3.IsHandleslide H.genus H.numBasepoints H₁ H₂ (ι ∘ H.curves.base)
          (α, β) (α', β') := by
  have hinj : ∀ {a b : Fin (H.genus + H.numBasepoints - 1) → Set H.surface},
      (∀ i, ι '' a i = ι '' b i) → a = b := fun h =>
    funext fun i => hι.injective.image_injective (h i)
  have hS : ∀ {a a' : Fin (H.genus + H.numBasepoints - 1) → Set H.surface} {γ γ'},
      (∀ i, IsEmbedding (γ i)) → (∀ i, IsEmbedding (γ' i)) → (∀ i, range (γ i) = ι '' a i) →
      (∀ i, range (γ' i) = ι '' a' i) → (CurveSystem.IsCircleSlide H.curves.base a a' ↔
        Manifold3.IsCircleHandleslide (H₁ ∩ H₂) (range (ι ∘ H.curves.base)) γ γ') :=
    fun h1 h2 h3 h4 => by
      rw [isCircleSlide_iff hι (fun i => (h1 i).continuous) (fun i => (h2 i).continuous) h3 h4, hr,
        range_comp]
  constructor
  · rintro ⟨hw, h⟩
    obtain ⟨hcα, hcβ, hαd, hβd, ht, hbase, hwα, hwβ, -⟩ := hc
    choose f hf hfr using hcα
    choose e he her using hcβ
    have hα' : ∀ i, range (ι ∘ f i) = ι '' c.alpha i := fun i => by rw [range_comp, hfr]
    have hβ' : ∀ i, range (ι ∘ e i) = ι '' c.beta i := fun i => by rw [range_comp, her]
    have hmem : ∀ x, ι x ∈ H₁ ∩ H₂ := fun x => hr ▸ mem_range_self x
    have hlow : ∀ i, Bridge.BoundsSingularDisc H₁ (ι '' c.alpha i) := by
      have hH : ∀ i, Bridge.BoundsSingularDisc H₁ (ι '' H.curves.alpha i) := fun i =>
        hα i ▸ Bridge.boundsSingularDisc_of_attaching (hD.lower_isEmbedding i) (hD.lower_bounds i)
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · exact .of_circleSlide hι (fun x => (hmem x).1) h hH
      · exact h ▸ hH
    have hup : ∀ i, Bridge.BoundsSingularDisc H₂ (ι '' c.beta i) := by
      have hH : ∀ i, Bridge.BoundsSingularDisc H₂ (ι '' H.curves.beta i) := fun i =>
        hβ i ▸ Bridge.boundsSingularDisc_of_attaching (hD.upper_isEmbedding i) (hD.upper_bounds i)
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h ▸ hH
      · exact .of_circleSlide hι (fun x => (hmem x).2) h hH
    have hfe : ∀ i, IsEmbedding (ι ∘ f i) := fun i => hι.comp (hf i).isEmbedding
    have hee : ∀ i, IsEmbedding (ι ∘ e i) := fun i => hι.comp (he i).isEmbedding
    have hD' := CurveSystem.isPointedHeegaardDiagram_image hD.isHeegaardSplitting hι hr ht hαd hβd
      hD.basepoint_pos hbase hwα hwβ hα' hβ' hfe hee
      (fun i => by
        obtain ⟨F, hF, hFT, hFe⟩ := hlow i _ (hfe i) (hα' i)
        exact Bridge.exists_attachingDisc hD.isHeegaardSplitting (hfe i)
          (by rw [hα' i, ← hr]; exact image_subset_range _ _) hF (range_subset_iff.2 hFT) hFe)
      fun i => by
        obtain ⟨F, hF, hFT, hFe⟩ := hup i _ (hee i) (hβ' i)
        exact Bridge.exists_attachingDisc hD.isHeegaardSplitting.symm (hee i)
          (by rw [inter_comm, hβ' i, ← hr]; exact image_subset_range _ _) hF
          (range_subset_iff.2 hFT) hFe
    rw [hw] at hD'
    refine ⟨hw, fun i => ι ∘ f i, fun i => ι ∘ e i, hα', hβ', hD, hD', h.imp ?_ ?_⟩
    · exact fun h => ⟨fun l => by rw [hβ, hβ', h.2], (hS hD.lower_isEmbedding hfe hα hα').1 h.1⟩
    · exact fun h => ⟨fun l => by rw [hα, hα', h.2], (hS hD.upper_isEmbedding hee hβ hβ').1 h.1⟩
  · rintro ⟨hw, α', β', hα', hβ', -, hD', h⟩
    refine ⟨hw, h.imp ?_ ?_⟩
    · exact fun h => ⟨(hS hD.lower_isEmbedding hD'.lower_isEmbedding hα hα').2 h.2,
        hinj fun i => by rw [← hβ, ← hβ', h.1]⟩
    · exact fun h => ⟨(hS hD.upper_isEmbedding hD'.upper_isEmbedding hβ hβ').2 h.2,
        hinj fun i => by rw [← hα, ← hα', h.1]⟩

end Published3.Links.Heegaard
