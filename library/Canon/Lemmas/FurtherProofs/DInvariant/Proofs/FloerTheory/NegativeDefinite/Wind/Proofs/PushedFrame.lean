import Canon.Bridge.Proofs.Heegaard.Moves
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxSmall
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.SurfaceCollar
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceLift
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Frame

/-!
# The pushed frames of a surgery triangle

A frame with its lower circles pushed round the annulus parallel to the meridian is again generic
for the auxiliary family, its cross is inside the old one, and its lower circles bound singular
discs of the exterior when the old ones do, the push being isotopic to the identity. So
`FurtherProofs.DInvariant.FloerAnalysis.Surgery.IsTriangleCoordinates.complexDiagrams` makes the
pairs of every pushed frame diagrams of the same manifolds.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.isAuxGeneric_pushFrame`: genericity.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.boundsSingularDisc_push`: the discs.
-/

open scoped Manifold ContDiff Topology Real

open Set Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Diag
  FloerAnalysis.Surgery FloerAnalysis.Winding

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : TriangleFrame S t} {a : ℕ} {w : ℝ}

/-- The width of a pushed frame is at most that of the frame. -/
theorem radius_pushFrame_le (h : IsPush F a w) (ha : 0 < a) {i : ℕ} (hi : i ≤ a) :
    (h.frame ha hi).radius ≤ F.radius := by
  show w ≤ F.radius
  linarith [h.le_radius, h.pos]

/-- **Pushed frames of a generic frame are generic for the auxiliary family.** -/
theorem isAuxGeneric_pushFrame (h : IsPush F a w) (hF : F.IsAuxGeneric) (ha : 0 < a) {i : ℕ}
    (hi : i ≤ a) : (h.frame ha hi).IsAuxGeneric where
  phases j s hs hm := by
    obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
    have hev := h.map_eventuallyEq fun p _ => h.band_ne_pushBand j (p := (s, 0)) (by simp) p
    exact hF.phases j s hs
      (mem_iUnion.2 ⟨k, u, h.map.injective (hu.trans hev.self_of_nhds.symm)⟩)
  far hm := by
    obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
    have hev := h.map_eventuallyEq fun p hp =>
      h.torus_ne_pushBand (x := (0, middleStep (1 / 8) (19 / 40))) (by simp [h.pos.le]) hp
    exact hF.far (mem_iUnion.2 ⟨k, u, h.map.injective (hu.trans hev.self_of_nhds.symm)⟩)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

omit [T2Space X] in
/-- **The pushed lower circles bound singular discs of the exterior** when the lower circles
do. -/
theorem boundsSingularDisc_push (h : IsPush F a w) (hC : SurfaceCollar oY T φ oX C)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X)
    (hαD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (F.lower k))) (k : Fin (t + 1)) :
    Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (h.map ∘ F.lower k)) := by
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have hι : Topology.IsEmbedding (level C ∘ Φ) :=
    (((contMDiff_level hC.isLocalDiffeomorph).continuous.comp Φ.continuous).isClosedEmbedding
      fun x y e => Φ.injective (congrArg Prod.fst (hC.injective e))).isEmbedding
  obtain ⟨G, hG, hG0, hG1⟩ := h.exists_homotopy
  have he : (fun x => G (1, x)) = h.map := funext hG1
  have := Bridge.BoundsSingularDisc.of_homotopy hι (fun x => (hC.mem_exterior_iff _ 0).2 le_rfl)
    (Φ := fun r x => G (r, x)) (hG.comp continuous_id) hG0
    (he ▸ h.map.toHomeomorph.isEmbedding) (F.lower_isSmoothEmbedding k).isEmbedding rfl (hαD k)
  rwa [he, ← range_comp] at this

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
