/-
Maps near a holomorphic curve, up to translation and reparametrisation.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.CarriedMaps
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.Pairings
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.Translates
import Canon.Lemmas.FloerApplications.Taubes.Regularity.TranslationFunction
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Maps near a holomorphic curve are graphs over it

Let `v` be a holomorphic curve in a symplectisation, with a section that is nowhere tangent to it
and finitely many sections that move its critical values.  A map near `v` is, up to a
reparametrisation, the curve `v` moved by small multiples of these sections.  The map can be
translated first so that the integral of the multiple against a given density is zero, if the
density sees the translation.

## Main results

* `FarFloer.Taubes.IsTransverseFrame.exists_isCarried`: the maps near a curve are graphs.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold Manifold3 MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {N k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)} {E : TangentBundle (𝓡 3) M → M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {τ : Fin k → v.Domain → ℝ × Space}

/-- **Maps near a curve are graphs** over it, after a translation for which the graph has pairing
zero with a density. -/
theorem IsTransverseFrame.exists_isCarried [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι x))
    (hv : IsTransverseFrame α J.1 v σ l e X T A) (hτ : IsCriticalFamily α J.1 v e X τ)
    {z₀ : v.Domain} {θ : ℂ → ℂ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' immersedPart v)
    (hθτ : ∀ i, ∀ w ∈ tsupport θ, τ i ((chartAt ℂ z₀).symm w) = 0)
    (hθv : chartPairing z₀ θ (fun z => normalQuotient α J.1 v e z (1, 0)) ≠ 0) :
    ∃ δ₁ > 0, ∀ δ₀ ∈ Icc 0 δ₁, ∀ δ > 0, ∃ δ' > (0 : ℝ), ∀ w : v.Domain → ℝ × M,
      IsNear ι v w (δ' • heightWeight v δ₀) →
        ∃ (c : ℝ) (h : v.Domain → ℂ) (κ : EuclideanSpace ℝ (Fin k)) (χ : v.Domain → v.Domain),
          IsSmallFunction α J.1 v (δ • heightWeight v δ₀) h ∧ ‖κ‖ ≤ δ ∧ chartPairing z₀ θ h = 0 ∧
          IsCarried (moved E v (motion α J.1 v e τ h κ))
            (Parametrisation.shift { v with map := w } c) χ := by
  have hvJ := hv.isCurve
  have hT2 := hvJ.2.1
  have hU := isOpen_immersedPart hα hvJ
  let B := (chartAt ℂ z₀).symm '' tsupport θ
  have hB : IsClosed B := (hθc.isCompact.image_of_continuousOn
    ((chartAt ℂ z₀).continuousOn_symm.mono fun w hw => (hθs hw).1)).isClosed
  have hB' : B ⊆ immersedPart v := image_subset_iff.2 fun w hw => (hθs hw).2
  obtain ⟨n, j, Z, G, P, K, ρ, δ₁, hj, hj', hδ₁, hG⟩ :=
    hv.exists_hasGraphBounds hα hn hE hι hι1 hι2 hB hB'
  refine ⟨δ₁, hδ₁, fun δ₀ hδ₀ δ hδ => ?_⟩
  have h := hG δ₀ hδ₀
  have hK1 := h.isLineAddition.one_le
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  obtain ⟨R, hR⟩ := exists_isSmallRadius hK0 h.isLineAddition.pos
  obtain ⟨C₁, t₁, hC₁, ht₁, h1⟩ := h.exists_isGraphEquation hE hα hn hι hι1 hι2 hvJ hτ
  obtain ⟨C', hC', hM⟩ := exists_metricLength_le hα J.2 hι hι1 hι2
  obtain ⟨q, hq, -, hq1⟩ := hv.exists_translationFunction hα hn
  have hqU : ContinuousOn q (immersedPart v) := hq.2.1.continuousOn.mono fun z hz => hz.1
  rw [← chartPairing_congr hθs hq1] at hθv
  have hp := abs_pos.2 hθv
  set p := |chartPairing z₀ θ q|
  set C := 5 * K ^ 4 + K * (3 * K + Real.exp (2 * K * δ₀))
  have hC0 : 0 < C := by positivity
  set Q := ∫ w, ‖θ w‖
  have hQ : 0 ≤ Q := integral_nonneg fun w => norm_nonneg _
  have hε : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := eventually_mem_nhdsWithin
  have hlt (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x in 𝓝[>] (0 : ℝ), a * x < b := by
    have h : Tendsto (fun x => a * x) (𝓝 0) (𝓝 (a * 0)) := (continuous_const_mul a).tendsto 0
    rw [mul_zero] at h
    exact (h.mono_left nhdsWithin_le_nhds).eventually_lt_const hb
  obtain ⟨ε, hε0, hε1, hε2, hε3, hε4, hε5⟩ := (hε.and <| (hlt 1 ht₁).and <|
    (hlt (8 * K ^ 6 * C * C₁) hR.pos).and <|
      (hlt (26 * K ^ 11 * C * (1 + C') * C₁) hδ).and <|
        (hlt C₁ hδ).and (hlt (K ^ 3) hR.pos)).exists
  obtain ⟨r, hr0, hr1, hr2⟩ := (hε.and <| (hlt 2 hε0).and
    (hlt (8 * K ^ 9 * Q) hp)).exists
  obtain ⟨s, hs0, hs1, hs2⟩ := (hε.and <| (hlt 2 hε0).and
    (hlt (4 * K ^ 2 * Q) (mul_pos hr0 hp))).exists
  refine ⟨s, hs0, fun w hw => ?_⟩
  set D := ambientDifference ι v w
  let m (κ : EuclideanSpace ℝ (Fin k)) (z : v.Domain) : ℝ × EuclideanSpace ℝ (Fin N) :=
    ∑ i, κ i • ambientVector ι (v.map z).2 (τ i z)
  have hm (κ : EuclideanSpace ℝ (Fin k)) {y : ℂ} (hy : y ∈ tsupport θ) :
      m κ ((chartAt ℂ z₀).symm y) = 0 := by
    simp only [m, hθτ _ y hy, map_zero, smul_zero, Finset.sum_const_zero]
  have hS (c : ℝ) (hc : c ∈ Icc (-r) r) : s + |c| < ε := by linarith [abs_le.2 hc]
  have hR' (c : ℝ) (hc : c ∈ Icc (-r) r) : 8 * K ^ 6 * C * (C₁ * (s + |c|)) < R := by
    refine lt_of_le_of_lt ?_ hε2
    rw [← mul_assoc]
    have := (hS c hc).le
    gcongr
  -- the solutions for small translations
  have h2 (c : ℝ) (hc : c ∈ Icc (-r) r) : ∃ (κ : EuclideanSpace ℝ (Fin k)) (U f : v.Domain → ℂ)
      (χ : v.Domain → v.Domain), ‖κ‖ ≤ C₁ * (s + |c|) ∧
        IsGraphEquation ι G α J.1 v e δ₀ (C₁ * (s + |c|)) c D (m κ) U ∧
          (∀ z ∈ immersedPart v,
            IsGraphSolution ι G α J.1 v e j Z (R / K) R c D (m κ) z (χ z) (f z)) ∧
              ∀ x ∈ v.interior \ immersedPart v, χ x = x ∧ f x = U x := by
    obtain ⟨κ, U, h3, h4⟩ := h1 w s c hs0.le (by linarith [hS c hc]) hw
    have h5 (z : v.Domain) : ∃ z' u, (z ∈ immersedPart v →
        IsGraphSolution ι G α J.1 v e j Z (R / K) R c D (m κ) z z' u) ∧
          (z ∉ immersedPart v → z' = z ∧ u = U z) := by
      by_cases hz : z ∈ immersedPart v
      · obtain ⟨z', u, h5⟩ := h.exists_isGraphSolution hR hE hι le_rfl (hR' c hc) h4 hz
        exact ⟨z', u, fun _ => h5, fun h => absurd hz h⟩
      · exact ⟨z, U z, fun h => absurd h hz, fun _ => ⟨rfl, rfl⟩⟩
    choose χ f h6 using h5
    exact ⟨κ, U, f, χ, h3, h4, fun z hz => (h6 z).1 hz, fun x hx => (h6 x).2 hx.2⟩
  have : Nonempty v.Domain := ⟨z₀⟩
  choose! κ U f χ h3 h4 h5 h6 using h2
  have hf (c : ℝ) (hc : c ∈ Icc (-r) r) := h.isSmallFunction hR hE hι hj.continuous le_rfl
    (hR' c hc) (h4 c hc) (h5 c hc) hC'.le fun x w => (hM x w).2
  have htR (c : ℝ) (hc : c ∈ Icc (-r) r) : C₁ * (s + |c|) ≤ R :=
    h.le_radius le_rfl (hR' c hc) (h4 c hc)
  have hL (c : ℝ) (hc : c ∈ Icc (-r) r) (c' : ℝ) (hc' : c' ∈ Icc (-r) r) (y : ℂ)
      (hy : y ∈ tsupport θ) : ‖f c ((chartAt ℂ z₀).symm y) - f c' ((chartAt ℂ z₀).symm y)‖ ≤
        2 * K ^ 2 * |c - c'| := by
    have hz := (hθs hy).2
    obtain ⟨b, l, hb, hl, -⟩ := h.hasBox _ hz
    obtain ⟨e1, e2, e3⟩ := h5 c' hc' _ hz
    rw [hm _ hy, ← hm (κ c) hy] at e3
    exact (h.norm_solution_sub_le hR hι (htR c hc) (h4 c hc) hz hb hl (h5 c hc _ hz)
      ⟨e1, e2, e3⟩).1
  have hb (c : ℝ) (hc : c ∈ Icc (-r) r) (y : ℂ) (hy : y ∈ tsupport θ) :
      ‖f c ((chartAt ℂ z₀).symm y) - c • q ((chartAt ℂ z₀).symm y)‖ ≤
        2 * K ^ 2 * (s + 2 * K ^ 7 * r ^ 2) := by
    have hz := (hθs hy).2
    rw [hq1 _ hz]
    refine (h.norm_solution_sub_normalQuotient_le (s := s) hR hE hα J.2 hι hι2 (htR c hc) (h4 c hc)
      hz (hvJ.2.2.2.2.2.1 _ hz.1) (hv.normalPart_ne_zero _ hz) (mem_image_of_mem _ hy) (hm _ hy)
        ?_ (fun y hy => ?_) (h5 c hc _ hz)).trans ?_
    · refine lt_of_le_of_lt ?_ hε5
      have := hS c hc
      gcongr
      exact (le_add_of_nonneg_left hs0.le).trans this.le
    · refine (hw.norm_sub_le y hy).trans ?_
      exact mul_le_of_le_one_right hs0.le (heightWeight_le_one h.nonneg y)
    · have := sq_le_sq' hc.1 hc.2
      gcongr
  have hbr : 2 * K ^ 2 * (s + 2 * K ^ 7 * r ^ 2) * Q ≤ r * p := by
    linarith [mul_le_mul_of_nonneg_left hr2.le hr0.le]
  obtain ⟨c, hc, h7⟩ := exists_chartPairing_eq_zero hθ.continuous hθc hθs hU hr0.le hqU
    (fun c hc => (hf c hc).contMDiffOn.continuousOn) hL hb hbr
  refine ⟨c, f c, κ c, χ c, (hf c hc).mono fun z _ => ?_, (h3 c hc).trans ?_, h7,
    h.isCarried hR hE hα hι hι1 hι2 hvJ hj hj' le_rfl (hR' c hc) hw (h4 c hc) (h5 c hc) (h6 c hc)⟩
  · refine mul_le_mul_of_nonneg_right (le_trans ?_ hε3.le) (Real.exp_pos _).le
    rw [← mul_assoc]
    have := (hS c hc).le
    gcongr
  · refine le_trans ?_ hε4.le
    have := (hS c hc).le
    gcongr

end FarFloer.Taubes
