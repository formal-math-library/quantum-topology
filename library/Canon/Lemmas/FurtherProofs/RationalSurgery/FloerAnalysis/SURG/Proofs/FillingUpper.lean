/-
Smooth diagrams of fillings from circles with the images of the upper circles.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.FillingDiagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.UpperCircles

/-!
# Diagrams of fillings from the images of upper circles

Smooth circles on the surface of a tube with tunnels that have, in any parametrisation, the
images of one circle around each tunnel and the circle of the slope of a filling are upper
circles of a diagram of that filling.

## Main results

* `FloerAnalysis.Surgery.SurfaceCollar.isSmoothDiagram_of_upperCircle`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.SurfaceCollar

open _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {p q r s : ℤ} {f : Circle → ℝ}
  {b : Fin (t + 1) → Circle → X}

/-- The upper circles of a slope, read on the surface by their images, are disjoint and do not
separate it. -/
theorem disjoint_and_isConnected_compl (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) (hdet : s * p - q * r = 1)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ f)
    (hdis : Disjoint (range (slopeLoop T p q r s f)) (⋃ i, φ i '' closedFeet))
    (hb : ∀ j, level C '' range (b j) = range (upperCircle T φ (fun _ => 0) p q r s f j)) :
    (Pairwise fun i j => Disjoint (range (b i)) (range (b j))) ∧
      IsConnected (⋃ j, range (b j))ᶜ := by
  obtain ⟨b', -, hb', hd, hc⟩ :=
    exists_upperCircles h hφ (c := fun _ => (0 : ℝ)) (fun _ => by simp) hdet hf hdis
  have hi : Injective (level C) := fun _ _ e => congrArg Prod.fst (h.injective e)
  have he : ∀ j, range (b j) = range (b' j) := fun j => image_injective.2 hi <| by
    rw [hb j, ← range_comp]
    exact congrArg range (funext fun u => (hb' j u).symm)
  refine ⟨fun i j hij => ?_, by simpa only [he] using hc⟩
  show Disjoint (range (b i)) (range (b j))
  rw [he i, he j]
  exact hd hij

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **The diagram of a filling from the images of its upper circles.** -/
theorem isSmoothDiagram_of_upperCircle (h : SurfaceCollar oY T φ oX C)
    (F : Filling oY T p q r s M oM) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) {a : Fin (t + 1) → Circle → X}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hac : IsConnected (⋃ i, range (a i))ᶜ)
    (haD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ) (level C '' range (a i)))
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (b j))
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ f)
    (hdis : Disjoint (range (slopeLoop T p q r s f)) (⋃ i, φ i '' closedFeet))
    (hbr : ∀ j, level C '' range (b j) = range (upperCircle T φ (fun _ => 0) p q r s f j))
    (hchart : ∀ i j s t, a i s = b j t → ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X,
      a i s ∈ c.source ∧ c (a i s) = 0 ∧ (∀ᶠ z in 𝓝 (a i s), z ∈ range (a i) ↔ c z 1 = 0) ∧
        ∀ᶠ z in 𝓝 (a i s), z ∈ range (b j) ↔ c z 0 = 0)
    {w : X} (hw : w ∉ (⋃ i, range (a i)) ∪ ⋃ j, range (b j)) :
    IsSmoothDiagram oM (t + 1) 1 oX (F.extend ∘ C) (F.lowerBody φ) (F.upperBody φ) a b ![w] := by
  obtain ⟨hbd, hbc⟩ := h.disjoint_and_isConnected_compl hφ F.det hf hdis hbr
  refine h.isSmoothDiagram F hφ hH ha hb had hbd hac hbc haD (fun j => ?_) hchart hw
  obtain ⟨D, hD, hDU, -, hDu⟩ :=
    exists_upperDisc hφ (c := fun _ => (0 : ℝ)) (fun _ => by simp) hf.continuous hdis F j
  have hcompl : ∀ x, level C x ∈ K.complement := fun x => h.mem_complement (x, 0)
  have hcont : Continuous (F.extend ∘ level C) := continuous_iff_continuousAt.2 fun x =>
    (F.isLocalDiffeomorphAt_extend (hcompl x)).contMDiffAt.continuousAt.comp
      (contMDiff_level h.isLocalDiffeomorph).continuous.continuousAt
  have hinj : Injective (F.extend ∘ level C) := fun x y e =>
    congrArg Prod.fst (h.injective (F.extend_injOn (hcompl x) (hcompl y) e))
  have hι : Topology.IsEmbedding (F.extend ∘ level C) :=
    (hcont.isClosedEmbedding hinj).isEmbedding
  set e : Circle → M := fun u => F.extend (upperCircle T φ (fun _ => 0) p q r s f j u) with he
  obtain ⟨b', hb's, hb', -, -⟩ :=
    exists_upperCircles h hφ (c := fun _ => (0 : ℝ)) (fun _ => by simp) F.det hf hdis
  have hee : e = (F.extend ∘ level C) ∘ b' j := funext fun u => congrArg F.extend (hb' j u).symm
  have hr : range ((F.extend ∘ level C) ∘ b j) = range e := by
    rw [range_comp, image_comp, hbr j, ← range_comp]
    rfl
  obtain ⟨D', hD', hDT, hDu'⟩ := Bridge.BoundsSingularDisc.of_disc (T := F.upperBody φ)
    (show Topology.IsEmbedding e from hee ▸ hι.comp (hb's j).isEmbedding) rfl hD.continuous
      (fun z => hDU (mem_range_self z))
    (fun z u hz => hDu z u hz) _ (hι.comp (hb j).isEmbedding) hr
  exact ⟨D', hD', range_subset_iff.2 hDT, hDu'⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.SurfaceCollar

end
