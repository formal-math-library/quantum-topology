import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Proofs.PushedSmall
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.PushedFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.HasPlusTops
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.HasTriangleFacts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleModels

/-!
# The step at one frame

In a pushed frame of a framed knot whose surgery of the meridian slot is a rational homology
sphere, one set of far data and one bound on the width serve all basepoints of the annulus: the
quadruple at a chosen inner basepoint is admissible and has data with every basepoint marked,
models of the triangle and tops of `+`, and the pairs of the lower circles are diagrams of the
three fillings at every basepoint, without spheres through their generators.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.periodicDomain_eq_zero_pushFrame`: the
  meridian slot has no periodic domain but zero.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_stepData`: the data for all small
  widths. -/

open scoped Manifold ContDiff Topology ENNReal

open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.DInvariant.FloerAnalysis.Surgery FloerAnalysis.Surgery.Plus
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus FloerAnalysis.Diag FloerAnalysis.Winding
  HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {n : ℕ} {φ : Fin n → EuclideanSpace ℝ (Fin 3) → Y} {X : Type}
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type}
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S]
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {a₀ θ₀ R : ℝ}
  {F : TriangleFrame S n} {a : ℕ} {w : ℝ}
  (hφ : IsTunnelCharts T.closedTube φ) (hH : IsSmoothHandlebody (n + 1) (tunnelExterior T φ))
  (hC : SurfaceCollar oY T φ oX C)
  (hoS : ∀ x, oS.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
  (hΦ : oS.Preserves oX Φ) (hS : _root_.Surface.IsOfType S (n + 1) 0 0)
  (hcoord : FloerAnalysis.Surgery.IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R F.band F.torus)
  (hFR : F.radius ≤ R)
  (hαD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
    ((level C ∘ Φ) '' range (F.lower k)))
  (h : IsPush F a w)
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀]
  [IsManifold (𝓡 3) ∞ M₀] {o₀ : Manifold.Orientation (𝓡 3) M₀}
  (F₀ : Filling oY T 0 1 (-1) 0 M₀ o₀)
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [IsManifold (𝓡 3) ∞ M₁] {o₁ : Manifold.Orientation (𝓡 3) M₁}
  (F₁ : Filling oY T 1 1 0 1 M₁ o₁)
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃]
  [IsManifold (𝓡 3) ∞ M₃] {o₃ : Manifold.Orientation (𝓡 3) M₃}
  (F₃ : Filling oY T 1 0 0 1 M₃ o₃)
  (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀)

include hφ hH hC hoS hΦ hS hcoord hFR hαD F₀ F₁ F₃ hM₀

/-- **The meridian slot of a pushed frame has no periodic domain but zero**, the surgery of that
slot being a rational homology sphere. -/
theorem periodicDomain_eq_zero_pushFrame (ha : 0 < a) {i : ℕ} (hi : i ≤ a) {ψ : S → ℤ}
    (hψ : IsPeriodicDomain univ (circleSet (h.frame ha hi).lower)
      (circleSet (h.frame ha hi).meridianSystem) {(h.frame ha hi).base} ψ) :
    ∀ v ∈ univ \ (circleSet (h.frame ha hi).lower ∪ circleSet (h.frame ha hi).meridianSystem),
      ψ v = 0 := by
  obtain ⟨Q, K', circ, lo, up, ch, q, -, -, ε₁, hε₁, hsm⟩ := exists_isSmall_pushFrames h ha
  have hε : 0 < min (ε₁ / 2) 1 := lt_min (half_pos hε₁) one_pos
  obtain ⟨-, hs⟩ := hsm _ hε (min_le_right _ _) ((min_le_left _ _).trans_lt (half_lt_self hε₁))
  obtain ⟨hc, d₀, -⟩ := hcoord.complexDiagrams (F := h.frame ha hi) hC hφ hH hoS hΦ
    ((radius_pushFrame_le h ha hi).trans hFR) (boundsSingularDisc_push h hC Φ hαD) F₀ F₁ F₃
    (hs i hi)
  exact fun v hv => quadruple_periodicDomain_eq_zero (hs i hi) hS hc (i := 0) (j := 1) (by decide)
    ⟨_, _, _, d₀⟩ hM₀ hψ v hv.2

/-- **The step at one frame.**  One set of far data has all basepoints of the annulus as far
points, and below one width the quadruple at the chosen inner basepoint is admissible, has data
with all basepoints marked, models of the triangle and tops of `+`, and at every basepoint the
pairs of the lower circles are diagrams of the fillings without spheres through generators. -/
theorem exists_stepData (haux : F.IsAuxGeneric) (ha : 0 < a) {m : ℕ} (hm₀ : 0 < m) (hma : m < a)
    (hsph : ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → ∀ B : Fin (n + 1) → Circle → S,
      circleSet B ⊆ circleSet F.meridianSystem ∪ circleSet (F.middleSystem hε hε') ∪
        circleSet (F.longitudeSystem ε) →
      ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ torus (range ∘ (h.frame ha le_rfl).lower) ∩ torus (range ∘ B) →
        ∀ z, u z = u 0) :
    ∃ (Q K' : Set S) (circ : S → Fin (n + 1)) (lo up : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S) (z : Finset S),
      (∀ i ≤ a, pushPoint F w a i ∈ Q) ∧
      HS.IsFarData (h.frame ha hma.le).lower (h.frame ha hma.le).coarseSystem
        Q K' circ lo up ch q ∧
      ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → 4 * ε ≤ w ∧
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
          ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).IsAdmissible ∧
          (∀ i ≤ a, pushPoint F w a i ∈ Δ.marked) ∧
          (∀ j : Fin 4, j ≠ 0 → ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
            MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
            MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
            u 0 ∈ torus (range ∘ ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve 0) ∩
              torus (range ∘ ((h.frame ha hma.le).quadruple (hs m hma.le) hS hc).curve j) →
            ∀ z, u z = u 0) ∧
          ∀ i ≤ a,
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
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  set G := h.frame ha hma.le with hG
  have hcoarse := coarse_eq_zero_pushFrame h ha hm₀ hma fun ψ hψ =>
    periodicDomain_eq_zero_pushFrame hφ hH hC hoS hΦ hS hcoord hFR hαD h F₀ F₁ F₃ hM₀ ha hma.le hψ
  obtain ⟨z, hzoff, hzmeet, hzsum⟩ := G.exists_weighted_points hcoarse
  obtain ⟨Q, K', circ, lo, up, ch, q, hEQ, hfar, ε₁, hε₁, hsm⟩ :=
    G.exists_isSmall (E := pushPoint F w a '' Iic a ∪ ↑z)
      (((finite_Iic a).image _).union z.finite_toSet) (Or.inl ⟨m, mem_Iic.2 hma.le, rfl⟩)
      (union_subset (image_subset_iff.2 fun j hj => pushPoint_notMem_coarse h ha hma.le hj) hzoff)
  have hQ : ∀ i ≤ a, pushPoint F w a i ∈ Q := fun i hi => hEQ (Or.inl ⟨i, hi, rfl⟩)
  obtain ⟨ε₂, hε₂, hmodel⟩ := hasTriangleModels_of_fredholm G hp hp'
    (fun _ Δ _ _ _ hij hjl hil =>
      Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' hij hjl hil 1)
    hS hcoarse Q K' circ lo up ch q hfar z (fun p hp => hEQ (Or.inr hp)) hzmeet hzsum
  obtain ⟨ε₃, hε₃, hauxsm⟩ :=
    G.exists_isAuxSmall_of_farData (isAuxGeneric_pushFrame h haux ha hma.le) hfar
  obtain ⟨ε₄, hε₄, hsph⟩ := hsph
  refine ⟨Q, K', circ, lo, up, ch, q, z, hQ, hfar, min (min ε₁ ε₂) (min (min ε₃ ε₄)
    (min (1 / 32) (w / 4))), lt_min (lt_min hε₁ hε₂) (lt_min (lt_min hε₃ hε₄)
      (lt_min (by norm_num) (by linarith [h.pos]))), fun ε hε hε' hlt => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := hlt
  have hsm' := hsm ε hε hε' h₁
  have hs : ∀ i (hi : i ≤ a), (h.frame ha hi).IsSmall Q K' circ lo up ch q hε hε' := fun i hi =>
    isSmall_pushFrame h ha hma.le hi hsm' (hQ i hi)
  have hd := fun i (hi : i ≤ a) => hcoord.complexDiagrams (F := h.frame ha hi) hC hφ hH hoS hΦ
    ((radius_pushFrame_le h ha hi).trans hFR)
    (boundsSingularDisc_push h hC Φ hαD) F₀ F₁ F₃ (hs i hi)
  obtain ⟨hc, -⟩ := hd m hma.le
  have haux' := hauxsm ε hε hε' h₃ (hs m hma.le)
  -- data with every basepoint marked
  have hexists := (TriangleFrame.auxPentagon haux' hS hc).exists_multiAnalyticData_subset
    (W := (pushPoint (S := S) F w a '' Iic a : Set S))
  obtain ⟨P₀, hP₀⟩ := hexists ((finite_Iic a).image _) (disjoint_left.2 (by
      rintro _ ⟨i, hi, rfl⟩ hmem
      obtain ⟨n₀, n₁, n₂, n₃⟩ := (hs i hi).base_notMem
      obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
      fin_cases k
      exacts [n₀ hk, (h.frame ha hi).base_outside ((h.frame ha hi).auxSystem_subset_inner hε hε'
        (hs i hi).lt_half (hs i hi).le_radius hk), n₁ hk, n₂ hk, n₃ hk]))
  obtain ⟨hadm, -, hO⟩ := hmodel ε hε hε' h₂ (hs m hma.le) hc
  obtain ⟨O', hO', T'⟩ := haux'.exists_plusTops (hS := hS) (hc := hc) (by linarith)
    (show ε ≤ w / 2 by linarith [h.pos]) P₀ hp hp' MinusParity.systemInputs hasPlusTriangleFacts
  obtain ⟨g, hgw, hgs⟩ := (hs m hma.le).exists_matching hS hc
  obtain ⟨O, H⟩ := hO (haux'.quadrupleData P₀) g hgw hgs
  refine ⟨by linarith, hs, hc, haux'.quadrupleData P₀, O ∩ O', g,
    H.mono inter_subset_left (Filter.inter_mem H.nhds hO'), T'.mono inter_subset_right, hadm,
    fun i hi => hP₀ ⟨i, hi, rfl⟩, fun j hj => hsph ε hε hε' h₄ _ ?_, fun i hi => (hd i hi).2⟩
  fin_cases j
  exacts [(hj rfl).elim, subset_union_left.trans subset_union_left,
    subset_union_right.trans subset_union_left, subset_union_right]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
