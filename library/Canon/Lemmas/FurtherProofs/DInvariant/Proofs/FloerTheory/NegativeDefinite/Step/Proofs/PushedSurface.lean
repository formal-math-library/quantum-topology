import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.PushTransport
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Tunnel.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.GenericFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleCoordinatesTransport

/-!
# The pushed frame of a step

For every number of turns a framed knot has a frame in its coordinates, pushed that many times
round the annulus, on a surface whose complex structure is chosen after the push.  So for small
widths no sphere passes through a generator of the pushed lower circles with one of the thin
families, at every basepoint of the annulus at once.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_pushedSurface`: the surface, the
  frame and the push. -/

open scoped Manifold ContDiff

open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.DInvariant.FloerAnalysis.Surgery FloerAnalysis.Diag FloerAnalysis.Winding

open HeegaardFloer (torus)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}

/-- **The pushed frame of a step**: a frame in the coordinates of a positively oriented framed
knot with at least one tunnel, generic for the auxiliary family and with lower circles that bound
discs of the exterior, and a width for `a` turns, on a surface with no spheres through the
generators of the pushed lower circles with thin families. -/
theorem exists_pushedSurface (hT : T.PreservesOrientation oY) {a : ℕ} (ha : 0 < a) :
    ∃ (n : ℕ) (φ : Fin n → EuclideanSpace ℝ (Fin 3) → Y) (X : Type) (_ : TopologicalSpace X)
      (_ : T2Space X) (_ : CompactSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → Y) (S : Type)
      (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (a₀ θ₀ R : ℝ)
      (F : TriangleFrame S n) (w : ℝ) (h : IsPush F a w),
      0 < n ∧ IsTunnelCharts T.closedTube φ ∧
      IsSmoothHandlebody (n + 1) (tunnelExterior T φ) ∧
      SurfaceCollar oY T φ oX C ∧
      (∀ x, oS.toFun x =
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
      oS.Preserves oX Φ ∧ _root_.Surface.IsOfType S (n + 1) 0 0 ∧
      IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R F.band F.torus ∧ F.radius ≤ R ∧
      (∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
        ((level C ∘ Φ) '' range (F.lower k))) ∧
      F.IsAuxGeneric ∧
      ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → ∀ B : Fin (n + 1) → Circle → S,
        circleSet B ⊆ circleSet F.meridianSystem ∪ circleSet (F.middleSystem hε hε') ∪
          circleSet (F.longitudeSystem ε) →
        ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
          u 0 ∈ torus (range ∘ (h.frame ha le_rfl).lower) ∩ torus (range ∘ B) →
          ∀ z, u z = u 0 := by
  obtain ⟨n, φ, X, _, _, _, _, _, oX, C, S₀, _, _, _, _, _, _, oS₀, Φ₀, a₀, θ₀, R, F₀, hn, hφ,
    hH, hC, hoS₀, hΦ₀, H₀, hFr, hαD, haux⟩ := exists_triangleFrame_pos (oY := oY) hT
  obtain ⟨w, h₀⟩ := exists_isPush F₀ ha
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, e, hpos, hoS, hΦ, hS, hΦe, ε₀, hε₀, hsph⟩ :=
    exists_generic_transport (hC.isOfType hT hφ hH) hoS₀ hΦ₀ (h₀.frame ha le_rfl)
  have hι : (level C ∘ Φ) ∘ ⇑e = level C ∘ Φ₀ := by rw [comp_assoc, hΦe]
  refine ⟨n, φ, X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oX,
    C, S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    oS, Φ, a₀, θ₀, R, F₀.transport e hpos, w, isPush_transport e hpos h₀, hn, hφ, hH, hC, hoS, hΦ,
    hS, H₀.transport e hpos hι, hFr, fun k => ?_, isAuxGeneric_transport e F₀ hpos haux, ε₀, hε₀,
    ?_⟩
  · rw [show (level C ∘ Φ) '' range ((F₀.transport e hpos).lower k) =
        (level C ∘ Φ₀) '' range (F₀.lower k) by rw [← range_comp, ← range_comp, ← hι]; rfl]
    exact hαD k
  intro ε hε hε' hlt B hB
  have hlow : ((isPush_transport e hpos h₀).frame ha le_rfl).lower =
      ((h₀.frame ha le_rfl).transport e hpos).lower :=
    funext fun k => funext fun x => pushMap_transport e hpos h₀ (F₀.lower k x)
  rw [hlow]
  exact hsph ε hε hε' hlt B hB

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
