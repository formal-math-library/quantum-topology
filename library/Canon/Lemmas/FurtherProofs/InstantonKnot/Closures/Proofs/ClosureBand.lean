/-
The auxiliary surface of a closure in its surface, at the top and at the bottom.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureRims
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.MatchingBand

/-!
# The two faces of a closure

The auxiliary surface of a closure lies in the surface of the closure in two ways, as the top and as
the bottom of the product piece.  If it has a curve which separates neither face, a homeomorphism of
the surface carries a band of the bottom to its copy at the top.

## Main definition

* `InstantonKnot.HasFaces C u j j' κ κ'`: the two faces and the collars of their boundary circles,
  read in a collar of the surface.

## Main results

* `InstantonKnot.exists_hasFaces`
* `InstantonKnot.HasFaces.exists_band`
-/

open Set Topology Function
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M Y : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {S : Type} [TopologicalSpace S]

/-- The top `j` and the bottom `j'` of the product piece of a closure, and the collars of their
boundary circles, in the middle of the collar `u` of the surface. -/
structure HasFaces (C : γ.Closure oY) (u : S × ℝ → Y) (j j' : C.T → S)
    (κ κ' : Fin γ.numAnnuli → Circle × ℝ → S) : Prop where
  isEmbedding_top : IsEmbedding j
  isEmbedding_bottom : IsEmbedding j'
  apply_top : ∀ y, u (j y, 0) = C.inclT (⟨1, by norm_num⟩, y)
  apply_bottom : ∀ y, u (j' y, 0) = C.inclT (⟨-1, by norm_num⟩, y)
  apply_collar_top : ∀ i z, ∀ t ≥ 0, u (κ i (z, t), 0) = C.inclM (γ.collar i (z, 1 + t))
  apply_collar_bottom : ∀ i z, ∀ t ≥ 0, u (κ' i (z, t), 0) = C.inclM (γ.collar i (z, -1 - t))

omit [TopologicalSpace S] in
/-- The middle of the collar is the surface. -/
theorem IsDual.range_eq_surface {C : γ.Closure oY} {u : S × ℝ → Y} (hd : IsDual C.dual u) :
    range (fun p => u (p, 0)) = C.surface := by
  ext y
  rw [← hd.eq_one_iff, C.dual_eq_one, SuturedManifold.Closure.surface]

/-- The faces exist. -/
theorem exists_hasFaces [T2Space S] (C : γ.Closure oY) {u : S × ℝ → Y} (hu : IsOpenEmbedding u)
    (hd : IsDual C.dual u) : ∃ j j' κ κ', HasFaces C u j j' κ κ' := by
  have : CompactSpace C.T := C.isOfType.compactSpace
  have h0 : IsEmbedding fun p : S => u (p, 0) :=
    hu.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  have h1 : ∀ y, C.inclT (⟨1, by norm_num⟩, y) ∈ range fun p => u (p, 0) := fun y =>
    hd.range_eq_surface.superset (.inr ⟨_, rfl, rfl⟩)
  have h2 : ∀ y, C.inclT (⟨-1, by norm_num⟩, y) ∈ range fun p => u (p, 0) := fun y =>
    hd.range_eq_surface.superset (C.top_eq_bottom.superset (.inr ⟨_, rfl, rfl⟩))
  have h3 : ∀ i (p : Circle × ℝ), C.inclM (γ.collar i (p.1, 1 + max p.2 0)) ∈
      range fun p => u (p, 0) := fun i p => hd.range_eq_surface.superset <|
    .inl ⟨_, (γ.mem_rPlus_iff i _).2 (by simp), rfl⟩
  have h4 : ∀ i (p : Circle × ℝ), C.inclM (γ.collar i (p.1, -1 - max p.2 0)) ∈
      range fun p => u (p, 0) := fun i p => hd.range_eq_surface.superset <|
    C.top_eq_bottom.superset <| .inl ⟨_, (γ.mem_rMinus_iff i _).2 (by simp), rfl⟩
  choose j hj using h1
  choose j' hj' using h2
  choose κ hκ using h3
  choose κ' hκ' using h4
  -- a face is embedded
  have key : ∀ {t : Icc (-1 : ℝ) 1} {j : C.T → S}, (∀ y, u (j y, 0) = C.inclT (t, y)) →
      Injective (fun y => C.inclT (t, y)) → IsEmbedding j := fun {t j} hj hi => by
    refine (Continuous.isClosedEmbedding (h0.continuous_iff.2 ?_) (.of_comp (f := fun p => u (p, 0))
      ?_)).isEmbedding
    · exact (C.inclT.continuous.comp (.prodMk_right t)).congr fun y => (hj y).symm
    · exact fun y y' h => hi ((hj y).symm.trans (h.trans (hj y')))
  refine ⟨j, j', κ, κ', key hj fun y y' h => ?_, key hj' fun y y' h => ?_, hj, hj',
    fun i z t ht => ?_, fun i z t ht => ?_⟩
  · exact (Prod.mk.inj (C.injOn_inclT_plus (by norm_num) (by norm_num) h)).2
  · exact (Prod.mk.inj (C.injOn_inclT_minus (by norm_num) (by norm_num) h)).2
  · exact (hκ i (z, t)).trans (by rw [max_eq_left ht])
  · exact (hκ' i (z, t)).trans (by rw [max_eq_left ht])

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {oS : Manifold.Orientation (𝓡 2) S} {C : γ.Closure oY} {u : S × ℝ → Y} {j j' : C.T → S}
  {κ κ' : Fin γ.numAnnuli → Circle × ℝ → S}

/-- **The bottom can be carried to the top** over a band round a curve which separates neither. -/
theorem HasFaces.exists_band [T2Space Y] {g : ℕ} (h : HasFaces C u j j' κ κ')
    (hS : Surface.IsOfType S g 0 0) (hT : γ.tori = ∅) (hn : 0 < γ.numAnnuli)
    (hu : IsOpenEmbedding u) (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (ho : (oS.prod Manifold.lineOrientation).Preserves oY u) (hd : IsDual C.dual u)
    (hC : C.HasNonseparatingCurve) :
    ∃ (b : Circle × ℝ → S) (φ : S ≃ₜ S), IsOpenEmbedding b ∧
      range b ⊆ j '' (TopManifold.boundary 2 C.T)ᶜ ∧ IsConnected (range fun z => b (z, 0))ᶜ ∧
        oS.HomeomorphPreserves oS φ ∧ ∀ y, j y ∈ range b → φ (j' y) = j y := by
  have : CompactSpace S := hS.compactSpace
  have : ConnectedSpace S := hS.connectedSpace
  obtain ⟨c, hc, hcb, h1, h2⟩ := hC
  have h0 : IsEmbedding fun p : S => u (p, 0) :=
    hu.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  -- the complement of the curve in one of the faces
  have key : ∀ {t : Icc (-1 : ℝ) 1} {j : C.T → S}, (∀ y, u (j y, 0) = C.inclT (t, y)) →
      IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = t ∧ p.2 ∈ range c}) →
        IsConnected (range (j ∘ c))ᶜ := fun {t j} hj h3 => by
    have h4 : (fun p => u (p, 0)) '' (range (j ∘ c))ᶜ =
        C.surface \ C.inclT '' {p | (p.1 : ℝ) = t ∧ p.2 ∈ range c} := by
      rw [← hd.range_eq_surface, image_compl_eq_range_sdiff_image h0.injective]
      congr 1
      ext y
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨(t, c z), ⟨rfl, mem_range_self z⟩, (hj _).symm⟩
      · rintro ⟨⟨t', _⟩, ⟨ht, z, rfl⟩, rfl⟩
        obtain rfl : t' = t := Subtype.ext ht
        exact ⟨_, ⟨z, rfl⟩, hj _⟩
    rw [← h4] at h3
    exact ⟨h3.nonempty.of_image, h0.isInducing.isPreconnected_image.1 h3.isPreconnected⟩
  exact exists_matchingBand hS C.isOfType hn C.boundary_eq
    (hasRims_top C hu hs ho hd h.apply_top h.apply_collar_top)
    (hasRims_bottom hT C hu hs ho hd h.apply_bottom h.apply_collar_bottom) h.isEmbedding_top
    h.isEmbedding_bottom hc hcb (key h.apply_top h1) (key h.apply_bottom h2)

end FurtherProofs.InstantonKnot
