import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.AtFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Poincare.Proofs.FrameDegree
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Poincare.Proofs.IntegralQuadruple

/-!
# The integral comparison at a knot

Let two surgeries of a framed knot in `Y` have, together with `Y`, numbers of structures the
first of which is the sum of the other two, and let the hat complexes of `Y` be smaller than the
first number.  Then some integral correction term of the second surgery is at most one quarter
more than the greatest of the first.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Poincare.exists_le_int_of_pushedFrame`: the comparison at a
  pushed frame with tunnels. -/

open scoped Manifold ContDiff

open Set Function Manifold3 Manifold3.TunnelFilling Module HeegaardFloer FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.DInvariant.FloerAnalysis.Surgery FloerAnalysis.Surgery.Plus
  FloerAnalysis.Diag FloerAnalysis.Winding FloerTheory.NegativeDefinite
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Poincare

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {n : ℕ}
  {φ : Fin n → EuclideanSpace ℝ (Fin 3) → Y} {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S]
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {a₀ θ₀ R : ℝ}
  {F : TriangleFrame S n} {w : ℝ}
  {M₀ M₁ : BordismB.ClosedOrientedManifold 3}

omit [CompactSpace Y] in
/-- **The comparison at a pushed frame with tunnels**, over the integers. -/
theorem exists_le_int_of_pushedFrame (hn : 0 < n)
    (hφ : IsTunnelCharts T.closedTube φ) (hH : IsSmoothHandlebody (n + 1) (tunnelExterior T φ))
    (hC : SurfaceCollar oY T φ oX C)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (hS : _root_.Surface.IsOfType S (n + 1) 0 0)
    (hcoord : FloerAnalysis.Surgery.IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R F.band F.torus)
    (hFR : F.radius ≤ R)
    (hαD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (F.lower k)))
    (haux : F.IsAuxGeneric) (h : IsPush F 2 w)
    (hsph : ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → ∀ B : Fin (n + 1) → Circle → S,
      circleSet B ⊆ circleSet F.meridianSystem ∪ circleSet (F.middleSystem hε hε') ∪
        circleSet (F.longitudeSystem ε) →
      ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ torus (range ∘ (h.frame two_pos le_rfl).lower) ∩ torus (range ∘ B) →
        ∀ z, u z = u 0)
    (F₀ : Filling oY T 0 1 (-1) 0 M₀.carrier M₀.orientation)
    (F₁ : Filling oY T 1 1 0 1 M₁.carrier M₁.orientation)
    (F₃ : Filling oY T 1 0 0 1 Y oY)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀.carrier)
    (hM₁ : Manifold3.IsRationalHomologySphere (𝓡 3) M₁.carrier)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) M₀.carrier) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M₁.carrier) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) Y))
    {N : ℕ} (hN : N < Nat.card (Manifold.VectorFieldClass (𝓡 3) M₀.carrier))
    (hrank : ∀ D : AnalyticDiagram oY, D.IsAdmissible → D.HoldsForGenericPath fun J =>
      finrank (ZMod 2) (LinearMap.ker (hatMap (totalCount D J))) ≤
        N + finrank (ZMod 2) (LinearMap.range (hatMap (totalCount D J))))
    (deg : {deg : DegreeFamily // IsAbsoluteGrading deg})
    (hT₀ : HasIntegralTowers M₀) (hT₁ : HasIntegralTowers M₁)
    {d : Manifold.VectorFieldClass (𝓡 3) M₀.carrier → ℚ}
    {d' : Manifold.VectorFieldClass (𝓡 3) M₁.carrier → ℚ}
    (hd : ∀ t, IsCorrectionTerm M₀.orientation t (d t))
    (hd' : ∀ t, IsCorrectionTerm M₁.orientation t (d' t))
    {E : ℚ} (hE : ∀ u, d u ≤ E) : ∃ t, d' t ≤ E + 1 / 4 := by
  obtain ⟨ε₁, hε₁, hflat⟩ := h.exists_isFlatGraph_middle
  obtain ⟨Q, K', circ, lo, up, ch, q, z, -, -, ε₀, hε₀, hdata⟩ :=
    exists_stepData hφ hH hC hoS hΦ hS hcoord hFR hαD h F₀ F₁ F₃ hM₀ haux two_pos one_pos
      one_lt_two hsph
  obtain ⟨ε, hε, hlt₀, hlt₁, hlt₂, hε'⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ ε < ε₁ ∧ ε < 1 / 20 ∧ ε ≤ 1 :=
    ⟨min (min ε₀ ε₁ / 2) (1 / 40), lt_min (half_pos (lt_min hε₀ hε₁)) (by norm_num),
      (min_le_left _ _).trans_lt (by linarith [min_le_left ε₀ ε₁]),
      (min_le_left _ _).trans_lt (by linarith [min_le_right ε₀ ε₁]),
      (min_le_right _ _).trans_lt (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  obtain ⟨hεw, hs, hc, Δ, O, g, H, T', hadm, hmark, hsph', hdiag⟩ := hdata ε hε hε' hlt₀
  obtain ⟨d₀, d₁, d₃⟩ := hdiag 1 one_le_two
  refine exists_le_int_of_quadruple hlt₂ H T' hadm hM₀ hM₁ (d₀ := d₀) (hs₀ := hsph' 1 (by decide))
    (d₁ := d₁) (hs₁ := hsph' 2 (by decide)) (d₃ := d₃) (hs₃ := hsph' 3 (by decide))
    (deg := deg) hT₀ hT₁ hd hd'
    (hrank _ (isAdmissible hY _)) hN hE fun x y ψ m hμ hm => ?_
  exact deg_sub_le_of_frame h two_pos one_le_two hn hεw (hflat ε hε hε' hlt₁)
    (hz := hmark 1 one_le_two) d₃ deg.2 hM₀ hM₁ hY hcard ψ hμ hm

end FurtherProofs.DInvariant.FloerTheory.Poincare

end
