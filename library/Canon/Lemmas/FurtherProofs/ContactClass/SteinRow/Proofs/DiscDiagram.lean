/-
Circles that bound discs inside make a diagram with the lower circles of a frame.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CoreDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.FrameTunnels

/-!
# Diagrams from discs

On the surface of a tube with tunnels, circles that bound singular discs outside and circles that
bound singular discs inside are a diagram of the manifold.  So are the lower circles of a frame with
any circles that bound discs inside.

## Main results

* `FurtherProofs.ContactClass.isSmoothDiagram_of_discs`: the diagram.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.isComplexHeegaardDiagram_of_discs`: for a frame.
-/

open Set Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Diag
open FloerAnalysis.Surgery
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- **The diagram of circles that bound discs**: on the surface of a tube with tunnels, disjoint
circles that do not separate and bound singular discs outside, and such circles for the inside. -/
theorem isSmoothDiagram_of_discs {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y]
    [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
    {T : Knot.Tube K} {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
    {α β : Fin (t + 1) → Circle → S} (h : SurfaceCollar oY T φ oX C)
    (ho : T.PreservesOrientation oY) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hαs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i))
    (hβs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (β i))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hβd : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hαc : IsPreconnected (circleSet α)ᶜ) (hβc : IsPreconnected (circleSet β)ᶜ)
    (hαD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' range (α i)))
    (hβD : ∀ i, Bridge.BoundsSingularDisc (tunnelBody T φ) ((level C ∘ Φ) '' range (β i)))
    (hcross : CurveFamily.Crosses α β) {p : S} (hp : p ∉ circleSet α ∪ circleSet β) :
    IsSmoothDiagram oY (t + 1) 1 oX C (tunnelExterior T φ) (tunnelBody T φ)
      (fun i => Φ ∘ α i) (fun j => Φ ∘ β j) ![Φ p] := by
  have hι : Topology.IsEmbedding (level C) :=
    (Continuous.isClosedEmbedding (contMDiff_level h.isLocalDiffeomorph).continuous
      fun _ _ e => congrArg Prod.fst (h.injective e)).isEmbedding
  have himage : ∀ c : Circle → S, level C '' range (Φ ∘ c) = (level C ∘ Φ) '' range c := fun c => by
    rw [← range_comp, ← range_comp]
    rfl
  have hΦs : ∀ c : Circle → S, Φ.symm ∘ (Φ ∘ c) = c := fun c =>
    funext fun _ => Φ.symm_apply_apply _
  have hdis : ∀ {c : Fin (t + 1) → Circle → S},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range (Φ ∘ c i)) (range (Φ ∘ c j)) := fun hc i j hij => by
    simp only [range_comp]
    exact (disjoint_image_iff (f := ⇑Φ) Φ.injective).2 (hc hij)
  have hconn : ∀ {c : Fin (t + 1) → Circle → S}, IsPreconnected (circleSet c)ᶜ → p ∉ circleSet c →
      IsConnected (⋃ i, range (Φ ∘ c i))ᶜ := fun hc hpc => by
    simp only [range_comp, ← image_iUnion, ← image_compl_eq (f := ⇑Φ) Φ.bijective]
    exact IsConnected.image ⟨⟨p, hpc⟩, hc⟩ _ Φ.continuous.continuousOn
  have hd := h.isSmoothDiagram (Filling.meridian ho) hφ hH
    (a := fun i => Φ ∘ α i) (b := fun j => Φ ∘ β j)
    (fun i => isSmoothEmbedding_symm_comp Φ (hαs i))
    (fun i => isSmoothEmbedding_symm_comp Φ (hβs i)) (hdis hαd) (hdis hβd)
    (hconn hαc fun h => hp (.inl h)) (hconn hβc fun h => hp (.inr h))
    (fun i => by rw [himage]; exact hαD i) (fun j => ?_)
    (fun i j s u e => exists_axesChart_of_velocity Φ (isSmoothEmbedding_symm_comp Φ (hαs i))
      (isSmoothEmbedding_symm_comp Φ (hβs j)) e (by
        rw [hΦs, hΦs]
        exact hcross i j s u (Φ.injective e))) (w := Φ p) ?_
  · rwa [show (Filling.meridian ho).extend ∘ C = C from funext fun z =>
      Filling.extend_meridian ho (h.mem_complement z), Filling.lowerBody_meridian,
      Filling.upperBody_meridian ho hφ] at hd
  · obtain ⟨D, hD, hDT, hDu⟩ := hβD j _
      (hι.comp (isSmoothEmbedding_symm_comp Φ (hβs j)).isEmbedding)
      ((range_comp _ _).trans (himage _))
    refine ⟨D, hD, ?_, fun z u hz => ?_⟩
    · rw [Filling.upperBody_meridian ho hφ]
      exact range_subset_iff.2 hDT
    · exact (hDu z u hz).trans (Filling.extend_meridian ho (h.mem_complement (_, 0))).symm
  · simp only [range_comp, ← image_iUnion, ← image_union]
    rintro ⟨x, hx, ex⟩
    exact hp (Φ.injective ex ▸ hx)

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {V : Fin (B.number + 1) → Circle → B.Surface}

/-- **The diagram of circles that bound discs** in the tube with tunnels and the lower circles. -/
theorem BookFrame.IsFrame.isComplexHeegaardDiagram_of_discs (hF : B.IsFrame F)
    (hV : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (V i))
    (hd : Pairwise (Disjoint on (range ∘ V))) (hc : IsPreconnected (circleSet V)ᶜ)
    (hD : ∀ i, Bridge.BoundsSingularDisc (tunnelBody (backTube B.tube) B.tunnel)
      (B.inclusion '' range (V i)))
    (hx : CurveFamily.Crosses F.lower V) {p : B.Surface}
    (hp : p ∉ circleSet F.lower ∪ circleSet V) :
    IsComplexHeegaardDiagram (-X.orientation) (B.number + 1) 1
      (tunnelExterior (backTube B.tube) B.tunnel) (tunnelBody (backTube B.tube) B.tunnel)
      (fun i => B.inclusion ∘ F.lower i) (fun i => B.inclusion ∘ V i)
      (fun _ => B.inclusion p) B.inclusion := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  have hb : Diag.level B.collar ∘ ![B.toLevel p] = fun _ => B.inclusion p :=
    funext fun m => by rw [Subsingleton.elim m 0]; rfl
  exact hb ▸ (isSmoothDiagram_of_discs B.isCollar B.preservesOrientation_backTube B.isTunnelCharts
    B.isSmoothHandlebody F.lower_isSmoothEmbedding hV F.lower_disjoint hd F.lower_isPreconnected hc
    hT.lower_disc hD hx hp).isComplexHeegaardDiagram B.complexOrientation_eq B.preserves

end FurtherProofs.ContactClass

end
