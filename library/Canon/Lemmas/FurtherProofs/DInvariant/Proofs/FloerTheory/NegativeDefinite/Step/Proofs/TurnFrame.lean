import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Tunnel.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.FrameTurn

/-!
# The frame of a window of turns

A positively oriented framed knot has, for every number of turns and every choice of an inner
one, a frame pushed round the annulus on a generic surface and, among those with any property of
all small widths, one width at which the quadruples of all inner basepoints are small and
admissible, with data, models and tops at the chosen one, with the middle curve flat, and with the
pairs of the lower circles diagrams of the three fillings at every basepoint (Ozsváth and Szabó,
*Holomorphic disks and three-manifold invariants: properties and applications*, Section 9).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_turnFrame`: the frame.
-/

open scoped Manifold ContDiff Topology

open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.DInvariant.FloerAnalysis.Surgery FloerAnalysis.Surgery.Plus
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus FloerAnalysis.Diag FloerAnalysis.Winding
  HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀]
  [IsManifold (𝓡 3) ∞ M₀] {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [IsManifold (𝓡 3) ∞ M₁] {o₁ : Manifold.Orientation (𝓡 3) M₁}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃]
  [IsManifold (𝓡 3) ∞ M₃] {o₃ : Manifold.Orientation (𝓡 3) M₃}

/-- **The frame of a window of turns.** -/
theorem exists_turnFrame (hT : T.PreservesOrientation oY) (F₀ : Filling oY T 0 1 (-1) 0 M₀ o₀)
    (F₁ : Filling oY T 1 1 0 1 M₁ o₁) (F₃ : Filling oY T 1 0 0 1 M₃ o₃)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀) {a m : ℕ} (ha : 0 < a) (hm₀ : 0 < m)
    (hma : m < a) :
    ∃ (n : ℕ) (φ : Fin n → EuclideanSpace ℝ (Fin 3) → Y) (X : Type) (_ : TopologicalSpace X)
      (_ : T2Space X) (_ : CompactSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → Y) (S : Type)
      (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (a₀ θ₀ R : ℝ)
      (F : TriangleFrame S n) (w : ℝ) (h : IsPush F a w),
      (0 < n ∧ IsTunnelCharts T.closedTube φ ∧
        IsSmoothHandlebody (n + 1) (tunnelExterior T φ) ∧
        SurfaceCollar oY T φ oX C ∧
        (∀ x, oS.toFun x =
          (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
        oS.Preserves oX Φ ∧
        FurtherProofs.DInvariant.FloerAnalysis.Surgery.IsTriangleCoordinates T φ
          (level C ∘ Φ) a₀ θ₀ R F.band F.torus ∧ F.radius ≤ R ∧
        (∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
          ((level C ∘ Φ) '' range (F.lower k))) ∧
        F.IsAuxGeneric) ∧
      ∃ (hS : _root_.Surface.IsOfType S (n + 1) 0 0) (Q K' : Set S) (circ : S → Fin (n + 1))
        (lo up : S → ℝ) (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S)
        (z : Finset S), ∀ {E : ℝ → Prop}, (∀ᶠ ε in 𝓝[>] (0 : ℝ), E ε) →
        ∃ (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1), E ε ∧ ε < 1 / 20 ∧ 4 * ε ≤ w ∧
        IsFlatGraph F w
          (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10)) ∧
        ∃ (hs : ∀ i (hi : i ≤ a), (h.frame ha hi).IsSmall Q K' circ lo up ch q hε hε')
          (hc : ∀ k, k ≠ 0 →
            IsPreconnected (circleSet ((h.frame ha hma.le).families hε hε' k))ᶜ)
          (Δ : MultiAnalyticData ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc))
          (O : Set (EndomorphismPath
            𝓘(ℝ, Fin ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).d → ℂ)
            (SymmetricProductSpace ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).Surface
              ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).d)))
          (g : ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).Generator 0 1 ⊕
              ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).Generator 0 3 ≃
            ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).Generator 0 2),
          TriangleModel Δ (h.frame ha hma.le).coarseSystem Q K' circ lo up ch q z O
            ((hs m hma.le).topFirst hS hc) ((hs m hma.le).topSecond hS hc) g ∧
          PlusTops Δ O ((hs m hma.le).topFirst hS hc) ((hs m hma.le).topSecond hS hc) ∧
          IsAdmissibleInside hs hS hc ∧
          (∀ i ≤ a, pushPoint F w a i ∈ Δ.marked) ∧
          (∀ j : Fin 4, j ≠ 0 → ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
            MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
            MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
            u 0 ∈ torus (range ∘ ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 0) ∩
              torus (range ∘ ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve j) →
            ∀ z, u z = u 0) ∧
          ∀ i ≤ a,
            (IsPointedTriple (h.frame ha hma.le).lower (h.frame ha hma.le).meridianSystem
                ((h.frame ha hma.le).middleSystem hε hε') (pushPoint F w a i) ∧
              pushPoint F w a i ∈ offTriple (h.frame ha hma.le).lower
                (h.frame ha hma.le).meridianSystem ((h.frame ha hma.le).middleSystem hε hε')) ∧
            HeegaardFloer.IsComplexHeegaardDiagram o₀ (n + 1) 1 (F₀.lowerBody φ) (F₀.upperBody φ)
              (fun k : Fin (n + 1 + 1 - 1) => (F₀.extend ∘ (level C ∘ Φ)) ∘
                ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 0 k)
              (fun k : Fin (n + 1 + 1 - 1) => (F₀.extend ∘ (level C ∘ Φ)) ∘
                ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 1 k)
              (fun _ => (F₀.extend ∘ (level C ∘ Φ)) (pushPoint F w a i))
              (F₀.extend ∘ (level C ∘ Φ)) ∧
            HeegaardFloer.IsComplexHeegaardDiagram o₁ (n + 1) 1 (F₁.lowerBody φ) (F₁.upperBody φ)
              (fun k : Fin (n + 1 + 1 - 1) => (F₁.extend ∘ (level C ∘ Φ)) ∘
                ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 0 k)
              (fun k : Fin (n + 1 + 1 - 1) => (F₁.extend ∘ (level C ∘ Φ)) ∘
                ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 2 k)
              (fun _ => (F₁.extend ∘ (level C ∘ Φ)) (pushPoint F w a i))
              (F₁.extend ∘ (level C ∘ Φ)) ∧
            HeegaardFloer.IsComplexHeegaardDiagram o₃ (n + 1) 1 (F₃.lowerBody φ) (F₃.upperBody φ)
              (fun k : Fin (n + 1 + 1 - 1) => (F₃.extend ∘ (level C ∘ Φ)) ∘
                ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 0 k)
              (fun k : Fin (n + 1 + 1 - 1) => (F₃.extend ∘ (level C ∘ Φ)) ∘
                ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 3 k)
              (fun _ => (F₃.extend ∘ (level C ∘ Φ)) (pushPoint F w a i))
              (F₃.extend ∘ (level C ∘ Φ)) := by
  obtain ⟨n, φ, X, _, _, _, _, _, oX, C, S₀, _, _, _, _, _, _, oS₀, Φ₀, a₀, θ₀, R, G, hn, hφ, hH,
    hC, hoS₀, hΦ₀, hcoord, hGR, hαD, haux⟩ := exists_triangleFrame_pos (oY := oY) hT
  obtain ⟨S, _, _, _, _, _, _, oS, Φ, e, hpos, w, h, ⟨-, hoS, hΦ, hcoord', hαD', haux'⟩,
    hrest⟩ :=
    exists_turnAtFrame hT hφ hH hC hoS₀ hΦ₀ hcoord hGR hαD haux F₀ F₁ F₃ hM₀ ha hm₀ hma
  exact ⟨n, φ, X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oX, C,
    S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    oS, Φ, a₀, θ₀, R, G.transport e hpos, w, h,
    ⟨hn, hφ, hH, hC, hoS, hΦ, hcoord', hGR, hαD', haux'⟩, hrest⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
