/-
Homeomorphisms that match two copies of a band.
-/
import Canon.Lemmas.FurtherTheory.CutPieces.ThinAnnulus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.BandHomeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceDomain

/-!
# Matching bands

A surface with boundary lies in a closed oriented surface in two ways, and a circle in it separates
the closed surface neither in the one way nor in the other.  Then a homeomorphism of the closed
surface carries a band round the circle from its second place to its first.

## Main result

* `InstantonKnot.exists_matchingBand`
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {g h n : ℕ} {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

/-- A surface with boundary is mapped to a closed surface openly off its boundary. -/
theorem isOpenEmbedding_comp_of_disjoint (hS : Surface.IsOfType S g 0 0)
    (hT : Surface.IsOfType T h n 0) {j : T → S} (hj : IsEmbedding j) {X : Type*}
    [TopologicalSpace X] {β : X → T} (hβ : IsOpenEmbedding β)
    (hd : Disjoint (range β) (TopManifold.boundary 2 T)) : IsOpenEmbedding (j ∘ β) := by
  refine .of_continuous_injective_isOpenMap (hj.continuous.comp hβ.continuous)
    (hj.injective.comp hβ.injective) fun W hW => ?_
  obtain ⟨V, hV, h1⟩ := hj.isOpen_iff.1 (hβ.isOpenMap W hW)
  have h2 := (frontier_range_of_isEmbedding hS hT hj).1
  have h3 : j ∘ β '' W = V ∩ interior (range j) := by
    rw [image_comp, ← h1, h2]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hx, x, fun h4 => ?_, rfl⟩
      obtain ⟨w, -, rfl⟩ := h1.subset hx
      exact disjoint_left.1 hd (mem_range_self w) h4
    · rintro ⟨hy, x, -, rfl⟩
      exact ⟨x, hy, rfl⟩
  rw [h3]
  exact hV.inter isOpen_interior

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S} {j j' : T → S} {e : Fin n → C(Circle, T)}
  {κ κ' : Fin n → Circle × ℝ → S}

/-- **Matching bands.** -/
theorem exists_matchingBand (hS : Surface.IsOfType S g 0 0) (hT : Surface.IsOfType T h n 0)
    (hn : 0 < n) (hb : TopManifold.boundary 2 T = ⋃ i, range (e i)) (hr : HasRims o j e κ)
    (hr' : HasRims o j' e κ') (hj : IsEmbedding j) (hj' : IsEmbedding j') {c : Circle → T}
    (hc : IsEmbedding c) (hcb : Disjoint (range c) (TopManifold.boundary 2 T))
    (h1 : IsConnected (range (j ∘ c))ᶜ) (h2 : IsConnected (range (j' ∘ c))ᶜ) :
    ∃ (b : Circle × ℝ → S) (φ : S ≃ₜ S), IsOpenEmbedding b ∧
      range b ⊆ j '' (TopManifold.boundary 2 T)ᶜ ∧ IsConnected (range fun z => b (z, 0))ᶜ ∧
        o.HomeomorphPreserves o φ ∧ ∀ y, j y ∈ range b → φ (j' y) = j y := by
  have hi := (frontier_range_of_isEmbedding hS hT hj).1
  obtain ⟨b₀, hb₀, hb₀c⟩ := exists_band_of_isEmbedding hS (hj.comp hc)
  obtain ⟨b₁, hb₁, hb₁r, hb₁0⟩ := FurtherTheory.CutPieces.exists_thin_annulus hb₀
    (W := interior (range j)) isOpen_interior fun z => by
      rw [hb₀c, hi]
      exact ⟨c z, fun h3 => disjoint_left.1 hcb (mem_range_self z) h3, rfl⟩
  -- the band in the surface with boundary
  have hex : ∀ p, ∃ y, y ∉ TopManifold.boundary 2 T ∧ j y = b₁ p := fun p =>
    (hi ▸ hb₁r) (mem_range_self p)
  choose β hβ hβj using hex
  have hβe : j ∘ β = b₁ := funext hβj
  have hβc : Continuous β := hj.continuous_iff.2 (hβe ▸ hb₁.continuous)
  have hβo : IsOpenEmbedding β := by
    refine .of_continuous_injective_isOpenMap hβc (.of_comp (hβe ▸ hb₁.injective)) fun W hW => ?_
    convert (hb₁.isOpenMap W hW).preimage hj.continuous using 1
    rw [← hβe, image_comp, preimage_image_eq _ hj.injective]
  have hβd : Disjoint (range β) (TopManifold.boundary 2 T) :=
    disjoint_left.2 fun _ ⟨p, hp⟩ => hp ▸ hβ p
  have hβ0 : ∀ z, β (z, 0) = c z := fun z => hj.injective (by rw [hβj, hb₁0, hb₀c]; rfl)
  -- the two bands have one sign
  obtain ⟨U, hU, hxU, hUi⟩ := exists_injOn_band hb₁ 0
  obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign
    (f := fun x => b₁ (Circle.exp (x 0), x 1)) le_rfl o hU
    (hb₁.continuous.comp (by fun_prop)).continuousOn hUi hxU
  have hs' := hr.hasLocalSign_comp hT hn hb hr' hU hxU
    (b := fun x => β (Circle.exp (x 0), x 1)) (hβc.comp (by fun_prop)).continuousOn
    (fun x hx y hy hxy => hUi hx hy ((hβj _).symm.trans ((congrArg j hxy).trans (hβj _))))
    (not_not.1 fun h3 => hβ _ (hT.topManifold_boundary_eq_setOf_not_isPlanarAt.superset h3))
    (s := s) (by simpa only [comp_def, hβj] using hs)
  obtain ⟨φ, hφ, hφb⟩ := exists_homeomorph_of_bands hS
    (isOpenEmbedding_comp_of_disjoint hS hT hj' hβo hβd) hb₁
    (by simpa only [comp_def, hβ0] using h2) (by simpa only [hb₁0, hb₀c] using h1) hs' hs
  obtain ⟨b, hb', hbr, hb0⟩ := FurtherTheory.CutPieces.exists_thin_annulus hb₁
    (W := b₁ '' (univ ×ˢ Ioo (-1) 1)) (hb₁.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
    fun z => ⟨(z, 0), by simp, rfl⟩
  refine ⟨b, φ, hb', fun y hy => ?_, by simpa only [hb0, hb₁0, hb₀c] using h1, hφ, fun y hy => ?_⟩
  · obtain ⟨p, -, rfl⟩ := hbr hy
    exact ⟨β p, hβ p, hβj p⟩
  · obtain ⟨p, hp, hpy⟩ := hbr hy
    obtain rfl : β p = y := hj.injective ((hβj p).trans hpy)
    exact (hφb p.1 p.2 (Ioo_subset_Icc_self hp.2)).trans hpy

end FurtherProofs.InstantonKnot
