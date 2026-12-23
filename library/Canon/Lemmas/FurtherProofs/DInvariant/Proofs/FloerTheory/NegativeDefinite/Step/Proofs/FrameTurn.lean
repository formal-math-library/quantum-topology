import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.FrameTriple
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.PushTransport
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.AdmissibleInside
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.AtFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.GenericFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleCoordinatesTransport

/-!
# The window of turns at a given frame

A frame in the coordinates of a knot, generic for the auxiliary family and with lower circles that
bound discs of the exterior, is carried by an orientation preserving diffeomorphism to a generic
surface, pushed there, and has, among those with any property of all small widths, one width with
everything the turns of a two-handle take.  Strands of the lower circles are carried along.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.isStrand_transport`: strands are carried
  along.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_turnAtFrame`: the surface, the push
  and the width. -/

open scoped Manifold ContDiff Topology

open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.DInvariant.FloerAnalysis.Surgery FloerAnalysis.Surgery.Plus
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus FloerAnalysis.Diag FloerAnalysis.Winding
  HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- A strand of the lower circles of a frame is one of the frame carried along. -/
theorem isStrand_transport {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S] [RiemannSurface S']
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') {t : ℕ} (F : TriangleFrame S t)
    (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) {k : Fin (t + 1)}
    {s₀ η r Ls : ℝ} {σ : ℝ → ℝ} (h : IsStrand F.torus F.lower k s₀ η r Ls σ) :
    IsStrand (F.transport e hpos).torus (F.transport e hpos).lower k s₀ η r Ls σ :=
  { h with
    mem := fun s hs => by
      obtain ⟨u, hu⟩ := h.mem s hs
      exact ⟨u, congrArg e hu⟩
    only := fun p hp hp' hp'' => by
      rw [TriangleFrame.circleSet_lower_transport] at hp''
      exact h.only p hp hp' (e.injective.mem_set_image.1 hp'')
    velocity := fun s hs u hu => by
      obtain ⟨q, μ, hμ, hq, hq0, hev⟩ := h.velocity s hs u (e.injective hu)
      exact ⟨q, μ, hμ, hq, hq0, hev.fun_comp e⟩ }

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K}
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀]
  [IsManifold (𝓡 3) ∞ M₀] {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [IsManifold (𝓡 3) ∞ M₁] {o₁ : Manifold.Orientation (𝓡 3) M₁}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃]
  [IsManifold (𝓡 3) ∞ M₃] {o₃ : Manifold.Orientation (𝓡 3) M₃}
  {n : ℕ} {φ : Fin n → EuclideanSpace ℝ (Fin 3) → Y} {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [RiemannSurface S₀] [Nonempty S₀]
  {oS₀ : Manifold.Orientation 𝓘(ℝ, ℂ) S₀} {Φ₀ : S₀ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {a₀ θ₀ R : ℝ}
  {G : TriangleFrame S₀ n}

/-- **The window of turns at a given frame.** -/
theorem exists_turnAtFrame (hT : T.PreservesOrientation oY)
    (hφ : IsTunnelCharts T.closedTube φ) (hH : IsSmoothHandlebody (n + 1) (tunnelExterior T φ))
    (hC : SurfaceCollar oY T φ oX C)
    (hoS₀ : ∀ x, oS₀.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ₀ : oS₀.Preserves oX Φ₀)
    (hcoord : IsTriangleCoordinates T φ (level C ∘ Φ₀) a₀ θ₀ R G.band G.torus) (hGR : G.radius ≤ R)
    (hαD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ₀) '' range (G.lower k)))
    (haux : G.IsAuxGeneric) (F₀ : Filling oY T 0 1 (-1) 0 M₀ o₀)
    (F₁ : Filling oY T 1 1 0 1 M₁ o₁) (F₃ : Filling oY T 1 0 0 1 M₃ o₃)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀) {a m : ℕ} (ha : 0 < a) (hm₀ : 0 < m)
    (hma : m < a) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X)
      (e : S₀ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
      (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)
      (w : ℝ) (h : IsPush (G.transport e hpos) a w),
      (⇑Φ ∘ ⇑e = ⇑Φ₀ ∧
        (∀ x, oS.toFun x =
          (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
        oS.Preserves oX Φ ∧
        IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R (G.transport e hpos).band
          (G.transport e hpos).torus ∧
        (∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
          ((level C ∘ Φ) '' range ((G.transport e hpos).lower k))) ∧
        (G.transport e hpos).IsAuxGeneric) ∧
      ∃ (hS : _root_.Surface.IsOfType S (n + 1) 0 0) (Q K' : Set S) (circ : S → Fin (n + 1))
        (lo up : S → ℝ) (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S)
        (z : Finset S), ∀ {E : ℝ → Prop}, (∀ᶠ ε in 𝓝[>] (0 : ℝ), E ε) →
        ∃ (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1), E ε ∧ ε < 1 / 20 ∧ 4 * ε ≤ w ∧
        IsFlatGraph (G.transport e hpos) w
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
          (∀ i ≤ a, pushPoint (G.transport e hpos) w a i ∈ Δ.marked) ∧
          (∀ j : Fin 4, j ≠ 0 → ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
            MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
            MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
            u 0 ∈ torus (range ∘ ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 0) ∩
              torus (range ∘ ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve j) →
            ∀ z, u z = u 0) ∧
          ∀ i ≤ a,
            (IsPointedTriple (h.frame ha hma.le).lower (h.frame ha hma.le).meridianSystem
                ((h.frame ha hma.le).middleSystem hε hε') (pushPoint (G.transport e hpos) w a i) ∧
              pushPoint (G.transport e hpos) w a i ∈ offTriple (h.frame ha hma.le).lower
                (h.frame ha hma.le).meridianSystem ((h.frame ha hma.le).middleSystem hε hε')) ∧
            HeegaardFloer.IsComplexHeegaardDiagram o₀ (n + 1) 1 (F₀.lowerBody φ) (F₀.upperBody φ)
              (fun k : Fin (n + 1 + 1 - 1) => (F₀.extend ∘ (level C ∘ Φ)) ∘
                ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 0 k)
              (fun k : Fin (n + 1 + 1 - 1) => (F₀.extend ∘ (level C ∘ Φ)) ∘
                ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 1 k)
              (fun _ => (F₀.extend ∘ (level C ∘ Φ)) (pushPoint (G.transport e hpos) w a i))
              (F₀.extend ∘ (level C ∘ Φ)) ∧
            HeegaardFloer.IsComplexHeegaardDiagram o₁ (n + 1) 1 (F₁.lowerBody φ) (F₁.upperBody φ)
              (fun k : Fin (n + 1 + 1 - 1) => (F₁.extend ∘ (level C ∘ Φ)) ∘
                ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 0 k)
              (fun k : Fin (n + 1 + 1 - 1) => (F₁.extend ∘ (level C ∘ Φ)) ∘
                ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 2 k)
              (fun _ => (F₁.extend ∘ (level C ∘ Φ)) (pushPoint (G.transport e hpos) w a i))
              (F₁.extend ∘ (level C ∘ Φ)) ∧
            HeegaardFloer.IsComplexHeegaardDiagram o₃ (n + 1) 1 (F₃.lowerBody φ) (F₃.upperBody φ)
              (fun k : Fin (n + 1 + 1 - 1) => (F₃.extend ∘ (level C ∘ Φ)) ∘
                ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 0 k)
              (fun k : Fin (n + 1 + 1 - 1) => (F₃.extend ∘ (level C ∘ Φ)) ∘
                ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 3 k)
              (fun _ => (F₃.extend ∘ (level C ∘ Φ)) (pushPoint (G.transport e hpos) w a i))
              (F₃.extend ∘ (level C ∘ Φ)) := by
  obtain ⟨w, h₀⟩ := exists_isPush G ha
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, e, hpos, hoS, hΦ, hS, hΦe, δ, hδ, hsph⟩ :=
    exists_generic_transport (hC.isOfType hT hφ hH) hoS₀ hΦ₀ (h₀.frame ha le_rfl)
  have hι : (level C ∘ Φ) ∘ ⇑e = level C ∘ Φ₀ := by rw [comp_assoc, hΦe]
  set F := G.transport e hpos with hF
  have h : IsPush F a w := isPush_transport e hpos h₀
  have hcoord' : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R F.band F.torus :=
    hcoord.transport e hpos hι
  have hαD' : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (F.lower k)) := fun k => by
    rw [show (level C ∘ Φ) '' range (F.lower k) = (level C ∘ Φ₀) '' range (G.lower k) by
      rw [← range_comp, ← range_comp, ← hι]; rfl]
    exact hαD k
  have haux' : F.IsAuxGeneric := isAuxGeneric_transport e G hpos haux
  have hlow : (h.frame ha le_rfl).lower = ((h₀.frame ha le_rfl).transport e hpos).lower :=
    funext fun k => funext fun x => pushMap_transport e hpos h₀ (G.lower k x)
  obtain ⟨Q, K', circ, lo, up, ch, q, z, hQ, hfar, ε₁, hε₁, hdata⟩ :=
    exists_stepData hφ hH hC hoS hΦ hS hcoord' (F := F) hGR hαD' h F₀ F₁ F₃ hM₀ haux' ha hm₀ hma
      ⟨δ, hδ, fun ε hε hε' hlt B hB => by rw [hlow]; exact hsph ε hε hε' hlt B hB⟩
  obtain ⟨ε₂, hε₂, hadm⟩ := exists_admissible_pushFrames h ha hS hfar fun i _ hia ψ hψ =>
    periodicDomain_eq_zero_pushFrame hφ hH hC hoS hΦ hS hcoord' (F := F) hGR hαD' h F₀ F₁ F₃ hM₀
      ha hia.le hψ
  obtain ⟨ε₃, hε₃, hflat⟩ := h.exists_isFlatGraph_middle
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oS, Φ, e, hpos, w, h, ⟨hΦe, hoS, hΦ, hcoord', hαD', haux'⟩, hS, Q, K', circ,
    lo, up, ch, q, z, fun {E} hE => ?_⟩
  obtain ⟨ε, ⟨hEε, h₁, h₂, h₃, h₄⟩, hε⟩ := ((hE.and ((eventually_lt_nhds hε₁).filter_mono
    nhdsWithin_le_nhds |>.and (((eventually_lt_nhds hε₂).filter_mono nhdsWithin_le_nhds).and
    (((eventually_lt_nhds hε₃).filter_mono nhdsWithin_le_nhds).and
    ((eventually_lt_nhds (show (0 : ℝ) < 1 / 20 by norm_num)).filter_mono
      nhdsWithin_le_nhds))))).and eventually_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  have hε' : ε ≤ 1 := by linarith
  obtain ⟨hεw, hs, hc, Δ, O, g, H, T', -, hmarked, hspheres, hd⟩ := hdata ε hε hε' h₁
  exact ⟨ε, hε, hε', hEε, h₄, hεw, hflat ε hε hε' h₃, hs, hc, Δ, O, g, H, T',
    fun i hi₀ hia => (hadm ε hε hε' h₂ i hi₀ hia (hs i hia.le) hc).1, hmarked, hspheres,
    fun i hia =>
      have hT := frame_triples (F := h.frame ha hma.le) (G := h.frame ha hia) rfl rfl rfl rfl
        (hs i hia) (by linarith) (show ε ≤ w / 2 by linarith) hS hc
      ⟨⟨hT.1, hT.2.1⟩, hd i hia⟩⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
