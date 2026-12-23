import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.AtFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.QuadrupleStep
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.FrameShift
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.Transfer

/-!
# Integral degrees along a frame

Let the surgeries with coefficients `0 / 1` and `1 / 1` of a framed knot be integral homology
spheres.  In a pushed frame with a tunnel the pairs of the lower circles are diagrams of the two,
some class of triangles at the first top joins any two generators, and its shift is an integer.
So the degrees on the one are integers exactly when those on the other are.

## Main results

* `FurtherProofs.InvolutiveCobordism.hasIntegralDegrees_iff_of_pushedFrame`: the equivalence.
-/

open scoped Manifold ContDiff
open Set Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Diag
  FloerAnalysis.Winding FloerTheory.NegativeDefinite
open FurtherProofs.DInvariant.FloerAnalysis.Surgery
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
open FurtherProofs.DInvariant.FloerTheory.InvolutiveCobordism (isRationalHomologySphere)

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {n : ℕ} {φ : Fin n → EuclideanSpace ℝ (Fin 3) → Y} {X : Type}
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type}
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S]
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {a₀ θ₀ R : ℝ}
  {F : TriangleFrame S n} {w : ℝ}
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [CompactSpace M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁}

/-- **Integral degrees along a pushed frame with a tunnel.** -/
theorem hasIntegralDegrees_iff_of_pushedFrame {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    (hn : 0 < n) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (n + 1) (tunnelExterior T φ)) (hC : SurfaceCollar oY T φ oX C)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (hS : _root_.Surface.IsOfType S (n + 1) 0 0)
    (hcoord : DInvariant.FloerAnalysis.Surgery.IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R
      F.band F.torus) (hFR : F.radius ≤ R)
    (hαD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (F.lower k)))
    (h : IsPush F 2 w) (haux : F.IsAuxGeneric)
    (hsph : ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → ∀ B : Fin (n + 1) → Circle → S,
      circleSet B ⊆ circleSet F.meridianSystem ∪ circleSet (F.middleSystem hε hε') ∪
        circleSet (F.longitudeSystem ε) →
      ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ HeegaardFloer.torus (range ∘ (h.frame two_pos le_rfl).lower) ∩
            HeegaardFloer.torus (range ∘ B) →
        ∀ z, u z = u 0)
    (F₀ : Filling oY T 0 1 (-1) 0 M₀ o₀) (F₁ : Filling oY T 1 1 0 1 M₁ o₁)
    (F₃ : Filling oY T 1 0 0 1 Y oY)
    (hM₀ : Manifold3.IsIntegralHomologySphere (𝓡 3) M₀)
    (hM₁ : Manifold3.IsIntegralHomologySphere (𝓡 3) M₁) :
    HasIntegralDegrees deg o₀ ↔ HasIntegralDegrees deg o₁ := by
  have hma : 1 < 2 := one_lt_two
  obtain ⟨Q, K', circ, lo, up, ch, q, z, -, -, ε₀, hε₀, hdata⟩ := exists_stepData hφ hH hC hoS hΦ
    hS hcoord hFR hαD h F₀ F₁ F₃ (isRationalHomologySphere hM₀) haux two_pos one_pos hma hsph
  set ε := min (ε₀ / 2) (1 / 32)
  have hε : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hε16 : ε < 1 / 16 := (min_le_right _ _).trans_lt (by norm_num)
  have hε1 : ε ≤ 1 := by linarith
  obtain ⟨hεw, hs, hc, Δ, O, g, -, -, -, hmarked, hsph', hd⟩ :=
    hdata ε hε hε1 ((min_le_left _ _).trans_lt (half_lt_self hε₀))
  obtain ⟨d₀, d₁, -⟩ := hd 1 hma.le
  set G := h.frame two_pos hma.le
  have hεr : ε ≤ G.radius / 2 := show ε ≤ w / 2 by linarith
  have hsm : G.IsSmall Q K' circ lo up ch q hε hε1 := hs 1 hma.le
  have hT := isPointedTriple_frame hsm hS hc
  obtain ⟨-, ha, hb, hc', tab, tac, -, -⟩ := id hT
  have hab : IsUnit (Matrix.of fun i j =>
      algebraicIntersection (G.lower i) (G.meridianSystem j)).det :=
    isUnit_det_of_isIntegralHomologySphere ha hb tab d₀ hM₀
  have hac : IsUnit (Matrix.of fun i j =>
      algebraicIntersection (G.lower i) (G.middleSystem hε hε1 j)).det :=
    isUnit_det_of_isIntegralHomologySphere ha hc' tac d₁ hM₁
  obtain ⟨p, hp⟩ := exists_mem_tori hab.ne_zero
  obtain ⟨p', hp'⟩ := exists_mem_tori hac.ne_zero
  obtain ⟨ψ⟩ := nonempty_triangleClass (Nat.succ_le_succ hn) hT hab hp (G.topFirst_mem hε hε1) hp'
  obtain ⟨k, hk⟩ := exists_int_frameShift hsm hε16 hεr hS hc hn hab hac ψ
  obtain ⟨j, hj⟩ := (hT.hasQuadraticIndex (x := SymmetricProductSpace.mk p)
    (y := G.topFirst ε) (v := SymmetricProductSpace.mk p') (Nat.succ_le_succ hn)).exists_index ψ
  have hsu : ∀ u : S, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : S → S) u : ℂ →L[ℝ] ℂ).det := by
    intro u
    rw [mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]
  have hT₂ := isTwoHandleTriple_frame hsm hS hc
  have hθ := isTopIntersectionPoint_topFirst hsm hε16 hεr hS hc
  exact HasIntegralDegrees.of_triangle hdeg hM₀ hM₁
    (D := pairDiagramAt Δ 1 zero_ne_one (hmarked 1 hma.le) d₀ (hsph' 1 one_ne_zero))
    (D' := pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked 1 hma.le) d₁
      (hsph' 2 (Fin.succ_ne_zero (1 : Fin 3))))
    (Nat.succ_pos n) (Nat.succ_pos n) (e := Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞) ⟨hsu, rfl, rfl⟩
    (hD := rfl) (c := G.middleSystem hε hε1) (fun _ _ => rfl)
    hT₂ hθ
    (x := ⟨(SymmetricProductSpace.mk p : SymmetricProductSpace S (n + 1)), hp⟩)
    (y := ⟨(SymmetricProductSpace.mk p' : SymmetricProductSpace S (n + 1)), hp'⟩) (p := p')
    rfl hj hk

end FurtherProofs.InvolutiveCobordism

end
