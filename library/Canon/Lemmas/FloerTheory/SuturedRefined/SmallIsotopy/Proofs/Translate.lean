/-
Small translates in bands keep the Spin^c structures of nearby crossings.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.BandPush
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.ShortTime

/-!
# Small translates

When the upper circles of a diagram are the cores of bands, a translate or a finger of
small size replaces them by small waves, which are reached by isotopies of a short time.  So
crossings of the moved diagram near those of a generator have its structure.

## Main results

* `FarFloer.Sutured.exists_nhds_isGeneratorSpinc_upperWave`: waves of the upper circles.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured
open FloerAnalysis.Isotopy (AmbientIsotopy IsBandFamily bandCurve)
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

/-- Small waves of both signs are reached by short times of two isotopies. -/
theorem eventually_exists_time {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S]
    [SigmaCompactSpace S] {n : ℕ} {G : Fin n → ℝ × ℝ → S} {K : Set S} (hG : IsBandFamily K G) :
    ∃ L : Bool → Set S, (∀ b, IsCompact (L b)) ∧
      ∃ A : ∀ b, AmbientIsotopy 𝓘(ℝ, ℂ) (L b)ᶜ, ∀ P : Bool → ℝ → Prop,
        (∀ b, ∀ᶠ τ in 𝓝 (0 : ℝ), P b τ) → ∀ᶠ c in 𝓝 (0 : ℝ), ∃ b τ, P b τ ∧
          (A b).map τ '' circleSet (bandCurve G 0) = circleSet (bandCurve G (c, 0)) := by
  have h : ∀ b : Bool, ∃ L : Set S, IsCompact L ∧ ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      ∀ ε > (0 : ℝ), ∀ᶠ τ in 𝓝[≥] (0 : ℝ), ∃ s ∈ Icc (0 : ℝ) ε, ∀ i,
        A.map s '' range (bandCurve G 0 i) =
          range (bandCurve G ((cond b (1 / 2) (-(1 / 2))) * τ, 0) i) := fun b => by
    obtain ⟨L, hL, -, A, hA⟩ := exists_bandPush hG (a := cond b (1 / 2) (-(1 / 2)))
      (by cases b <;> norm_num)
    exact ⟨L, hL, A, hA⟩
  choose L hL A hA using h
  refine ⟨L, hL, A, fun P hP => ?_⟩
  have hev : ∀ b, ∀ᶠ τ in 𝓝[≥] (0 : ℝ), ∃ s, P b s ∧ (A b).map s '' circleSet (bandCurve G 0) =
      circleSet (bandCurve G ((cond b (1 / 2) (-(1 / 2))) * τ, 0)) := fun b => by
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 (hP b)
    filter_upwards [hA b (ε / 2) (half_pos hε)] with τ ⟨s, hs, hi⟩
    refine ⟨s, hεP ?_, by simp only [circleSet, image_iUnion, hi]⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg hs.1]
    linarith [hs.2]
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 ((hev true).and (hev false)))
  refine Metric.eventually_nhds_iff.2 ⟨ε / 2, half_pos hε, fun c hc => ?_⟩
  rw [Real.dist_0_eq_abs] at hc
  obtain ⟨h1, h2⟩ := h (y := 2 * |c|)
    (by rw [Real.dist_0_eq_abs, abs_mul, abs_two, abs_abs]; linarith)
    (show (0 : ℝ) ≤ 2 * |c| by positivity)
  rcases le_total 0 c with h0 | h0
  · obtain ⟨s, hs, he⟩ := h1
    refine ⟨true, s, hs, he.trans ?_⟩
    rw [abs_of_nonneg h0, cond_true, show (1 / 2 : ℝ) * (2 * c) = c by ring]
  · obtain ⟨s, hs, he⟩ := h2
    refine ⟨false, s, hs, he.trans ?_⟩
    rw [abs_of_nonpos h0, cond_false, show -(1 / 2 : ℝ) * (2 * -c) = c by ring]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)
  (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
    A.HasClassAt P s → B.HasClassAt P s)
  {n : ℕ} {G : Fin n → ℝ × ℝ → D.Surface} {K : Set D.Surface}

include hfield in
/-- **Small waves of the upper circles.** -/
theorem exists_nhds_isGeneratorSpinc_upperWave (hG : IsBandFamily K G)
    (hcore : circleSet (bandCurve G 0) = circleSet D.upper) (p : Fin D.size → D.Surface) :
    ∃ U : Fin D.size → Set D.Surface, (∀ k, U k ∈ 𝓝 (p k)) ∧ ∀ᶠ c in 𝓝 (0 : ℝ),
      ∀ (x : D.Generator), SymmetricProductSpace.mk p = (x : D.SymProduct) →
      ∀ E : BalancedDiagram γ, range E.inclusion = range D.inclusion →
        E.inclusion '' circleSet E.lower = D.inclusion '' circleSet D.lower →
        E.inclusion '' circleSet E.upper = D.inclusion '' circleSet (bandCurve G (c, 0)) →
      ∀ (h : E.size = D.size) (x' : E.Generator) (p' : Fin E.size → E.Surface),
        SymmetricProductSpace.mk p' = (x' : E.SymProduct) →
        (∀ k, ∃ y ∈ U (Fin.cast h k), E.inclusion (p' k) = D.inclusion y) →
        ∀ s, D.IsGeneratorSpinc x s → E.IsGeneratorSpinc x' s := by
  have := D.t2Space_surface
  have := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  obtain ⟨L, hL, A, hA⟩ := eventually_exists_time hG
  choose U hU hev using fun b =>
    exists_nhds_isGeneratorSpinc_upperTime D hfield (hL b) (A b) p
  refine ⟨fun k => U true k ∩ U false k, fun k => inter_mem (hU true k) (hU false k),
    (hA _ hev).mono fun c ⟨b, τ, hτ, he⟩ x hx E hr hl hu h x' p' hp' hnear => ?_⟩
  refine hτ x hx E hr hl (by rw [hu, ← hcore, he]) h x' p' hp' fun k => ?_
  obtain ⟨y, hy, hye⟩ := hnear k
  exact ⟨y, by cases b; exacts [hy.2, hy.1], hye⟩

end FarFloer.Sutured

end
