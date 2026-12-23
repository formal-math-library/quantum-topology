/-
The surface, the frame and the three diagrams of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.MOV.DiscTransfer
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.FillingDiagram

/-!
# The diagrams of the surgery triangle

For a knot in a closed connected oriented three-manifold with a framed tube there is a frame of
the surgery triangle, generic for the auxiliary family and with fingers of the lower circles,
such that for small widths the three
pairs of the quadruple with the lower circles are diagrams of the surgeries with coefficients
`0` and `1` and of the manifold.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open HeegaardFloer (velocity)
open HeegaardFloer.CurveFamily (Crosses)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery
open FloerAnalysis.Isotopy (IsBand)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {p q r s : ℤ}

omit [CompactSpace X] [T2Space X] [RiemannSurface S] [T2Space M] in
/-- The surface sits continuously in a filling, in the upper piece. -/
theorem SurfaceCollar.continuous_extend (h : SurfaceCollar oY T φ oX C)
    (FF : Filling oY T p q r s M oM) (hφ : IsTunnelCharts T.closedTube φ) :
    Continuous (FF.extend ∘ (level C ∘ Φ)) ∧
      ∀ x, (FF.extend ∘ (level C ∘ Φ)) x ∈ FF.upperBody φ := by
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_,
    fun x => (h.mem_upperBody_iff FF hφ (Φ x) 0).2 le_rfl⟩
  exact ContinuousAt.comp (g := FF.extend) (f := level C ∘ Φ) (x := x)
    (FF.isLocalDiffeomorphAt_extend (h.mem_complement (Φ x, 0))).contMDiffAt.continuousAt
    ((contMDiff_level h.isLocalDiffeomorph).continuous.comp Φ.continuous).continuousAt

/-- **Diagrams from crossing systems.**  Lower circles with discs of the exterior and a system
that crosses them, does not separate and bounds discs of the upper piece of a filling give a
diagram of that filling with a complex structure, the surface included by the collar. -/
theorem SurfaceCollar.isComplexDiagram [Nonempty S] (h : SurfaceCollar oY T φ oX C)
    (FF : Filling oY T p q r s M oM) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) {α β : Fin (t + 1) → Circle → S}
    (hα : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α k))
    (hβ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (β k))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hβd : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hαc : IsPreconnected (⋃ k, range (α k))ᶜ) (hβc : IsPreconnected (⋃ k, range (β k))ᶜ)
    (hαD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' range (α k)))
    (hβD : ∀ k, ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ FF.upperBody φ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = (FF.extend ∘ (level C ∘ Φ)) (β k u))
    (hcr : Crosses α β) {w : S} (hw : w ∉ (⋃ k, range (α k)) ∪ ⋃ k, range (β k)) :
    HeegaardFloer.IsComplexHeegaardDiagram oM (t + 1) 1 (FF.lowerBody φ) (FF.upperBody φ)
      (fun i => (FF.extend ∘ (level C ∘ Φ)) ∘ α i) (fun i => (FF.extend ∘ (level C ∘ Φ)) ∘ β i)
      ((FF.extend ∘ (level C ∘ Φ)) ∘ fun _ : Fin 1 => w) (FF.extend ∘ (level C ∘ Φ)) := by
  have hsymm : ∀ c : Circle → S, Φ.symm ∘ (Φ ∘ c) = c := fun c =>
    funext fun u => Φ.symm_apply_apply _
  have himg : ∀ c : Fin (t + 1) → Circle → S,
      (⋃ k, range (Φ ∘ c k)) = Φ '' ⋃ k, range (c k) := fun c => by
    simp only [image_iUnion, range_comp]
  have hconn : ∀ c : Fin (t + 1) → Circle → S, w ∉ ⋃ k, range (c k) →
      IsPreconnected (⋃ k, range (c k))ᶜ → IsConnected (⋃ k, range (Φ ∘ c k))ᶜ := fun c hwc hc => by
    rw [himg, ← image_compl_eq (f := ⇑Φ) Φ.bijective]
    exact IsConnected.image (⟨⟨w, hwc⟩, hc⟩ : IsConnected _) _ Φ.continuous.continuousOn
  have hdisj : ∀ c : Fin (t + 1) → Circle → S,
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range (Φ ∘ c i)) (range (Φ ∘ c j)) := fun c hc i j hij => by
    simpa only [range_comp] using (disjoint_image_iff (f := ⇑Φ) Φ.injective).2 (hc hij)
  have hd := h.isSmoothDiagram FF hφ hH (a := fun k => Φ ∘ α k) (b := fun k => Φ ∘ β k)
    (fun k => isSmoothEmbedding_symm_comp Φ (hα k))
    (fun k => isSmoothEmbedding_symm_comp Φ (hβ k)) (hdisj α hαd) (hdisj β hβd)
    (hconn α (fun hm => hw (Or.inl hm)) hαc) (hconn β (fun hm => hw (Or.inr hm)) hβc)
    (fun k => by simpa only [← range_comp, comp_assoc] using hαD k)
    (fun k => by
      obtain ⟨D, hD, hDu⟩ := hβD k
      exact ⟨D, D.continuous, hD, hDu⟩)
    (fun i j u v e => exists_axesChart_of_velocity Φ (isSmoothEmbedding_symm_comp Φ (hα i))
      (isSmoothEmbedding_symm_comp Φ (hβ j)) e (by
        rw [hsymm, hsymm]
        exact hcr i j u v (Φ.injective e)))
    (w := Φ w) (by
      rw [himg, himg, ← image_union]
      rintro ⟨w', hw', e⟩
      exact hw (Φ.injective e ▸ hw'))
  have e := hd.isComplexHeegaardDiagram hoS hΦ
  rw [show ((FF.extend ∘ (level C ∘ Φ)) ∘ fun _ : Fin 1 => w) =
    level (FF.extend ∘ C) ∘ ![Φ w] from funext fun m => by rw [Fin.fin_one_eq_zero m]; rfl]
  exact e

/-- The diagram of `FloerAnalysis.Surgery.SurfaceCollar.isComplexDiagram`, without its bodies and
inclusion. -/
theorem SurfaceCollar.exists_complexDiagram [Nonempty S] (h : SurfaceCollar oY T φ oX C)
    (FF : Filling oY T p q r s M oM) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) {α β : Fin (t + 1) → Circle → S}
    (hα : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α k))
    (hβ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (β k))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hβd : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hαc : IsPreconnected (⋃ k, range (α k))ᶜ) (hβc : IsPreconnected (⋃ k, range (β k))ᶜ)
    (hαD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' range (α k)))
    (hβD : ∀ k, ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ FF.upperBody φ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = (FF.extend ∘ (level C ∘ Φ)) (β k u))
    (hcr : Crosses α β) {w : S} (hw : w ∉ (⋃ k, range (α k)) ∪ ⋃ k, range (β k)) :
    ∃ (H₁ H₂ : Set M) (ι : S → M), HeegaardFloer.IsComplexHeegaardDiagram oM (t + 1) 1 H₁ H₂
      (fun i => ι ∘ α i) (fun i => ι ∘ β i) (ι ∘ fun _ : Fin 1 => w) ι :=
  ⟨_, _, _, h.isComplexDiagram FF hφ hH hoS hΦ hα hβ hαd hβd hαc hβc hαD hβD hcr hw⟩

omit [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- A continuous circle inside the image of an embedded circle that bounds a disc bounds one. -/
theorem exists_upperDisc_of_range {A : Set M} {f g : Circle → M} (hf : Topology.IsEmbedding f)
    (hg : Continuous g) (hfg : range g ⊆ range f)
    (h : ∃ D : closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding D ∧ range D ⊆ A ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = f u) :
    ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ A ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = g u := by
  obtain ⟨D, hD, hDA, hDf⟩ := h
  exact MOV.exists_disc_of_range_eq hf hg hfg ⟨⟨D, hD.continuous⟩, hDA, hDf⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
