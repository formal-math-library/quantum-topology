/-
Regions of small waves, also crossed by other strands, as factors of product triangles.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.BandTranslateRegions
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.RegionFactor

/-!
# Crossed regions of small waves as factors

The region between a circle, its small wave in a band and a strand through a crossing is long, so
other strands cross it.  As their pieces form a closed set off the side on the strand, a disc in
the region that starts on this side stays on it, and the region is still a factor.

## Main results

* `FloerAnalysis.HS.IsTranslateRegion.isTriangleFactor_of_crossed`: the factor.
* `FloerTheory.TorsionNonvanishing.exists_waveFactors`: the factors at the crossings of the cores of
  finitely many bands, for all small waves.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.HS.IsTranslateRegion

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {A : Set S}
  {α β γ : Circle → S} {K E : Set S} {Φ : S → ℂ} {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ}

/-- **A crossed region is a factor**: strands of the first set may cross it off its side. -/
theorem isTriangleFactor_of_crossed (h : IsTranslateRegion A α β γ K E Φ Ψ φ)
    (hα : range α ⊆ A) {B C₀ : Set S} (hB : B ∩ K ⊆ range β) (hC : C₀ ∩ K ⊆ range γ)
    (hfin : (range β ∩ range γ).Finite) : IsTriangleFactor A B C₀ Ψ := by
  have hR := h.region
  have hK : Ψ '' closedBall 0 1 = K := hR.image_eq
  have hF := h.isTriangleFactor (A := E) inter_subset_left hB hC hfin
  have hcirc : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} ⊆ closedBall 0 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.1.le
  -- a right half in the region that meets the side is in it
  have key : ∀ f : ℂ → S, ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) K →
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ A) → ∀ {z₀ : ℂ}, ‖z₀‖ = 1 → 0 ≤ z₀.re → f z₀ ∈ E →
      ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ E := by
    intro f hf hfK hfA z₀ h₀ h₀' he z hz hre
    by_contra hne
    obtain ⟨p, -, hp, hp'⟩ := isPreconnected_closed_iff.1
      (Surgery.isPreconnected_rightArc.image f (hf.mono hcirc)) E ((A ∩ K) \ E)
      h.isCompact_side.isClosed h.isClosed_rest
      (fun p ⟨w, hw, e⟩ => (em (p ∈ E)).imp id fun hpE =>
        ⟨⟨e ▸ hfA w hw.1 hw.2, e ▸ hfK (hcirc hw)⟩, hpE⟩)
      ⟨f z₀, ⟨z₀, ⟨h₀, h₀'⟩, rfl⟩, he⟩
      ⟨f z, ⟨z, ⟨hz, hre⟩, rfl⟩, ⟨hfA z hz hre, hfK (hcirc ⟨hz, hre⟩)⟩, hne⟩
    exact hp'.2 hp
  have hv : Ψ Complex.I ∈ E :=
    key Ψ hR.inv_continuousOn hR.inv_mapsTo
      (fun z hz hre => hα ((h.hasFactorTurns.mem hz).1 hre)) (z₀ := -Complex.I) (by simp) (by simp)
      h.vertex_mem _ (by simp) (by simp)
  have hI : ∀ {z₀ : ℂ}, z₀ = -Complex.I ∨ z₀ = Complex.I → ‖z₀‖ = 1 ∧ 0 ≤ z₀.re := by
    rintro z₀ (rfl | rfl) <;> simp
  exact {
    continuousOn := hF.continuousOn
    mdifferentiableAt := hF.mdifferentiableAt
    eqOn := fun f hf hfK hfd hA hB' hC' hvert => hF.eqOn f hf hfK hfd
      (key f hf (hK ▸ hfK) hA (z₀ := -Complex.I) (by simp) (by simp)
        (hvert _ (Or.inl rfl) ▸ h.vertex_mem)) hB' hC' hvert
    noDisc_x := fun f z₀ hz₀ hf hfK hfd he hA hB' => hF.noDisc_x f z₀ hz₀ hf hfK hfd he
      (key f hf (hK ▸ hfK) hA (hI hz₀).1 (hI hz₀).2 (he ▸ h.vertex_mem)) hB'
    noDisc_y := hF.noDisc_y
    noDisc_v := fun f z₀ hz₀ hf hfK hfd he hA hC' => hF.noDisc_v f z₀ hz₀ hf hfK hfd he
      (key f hf (hK ▸ hfK) hA (hI hz₀).1 (hI hz₀).2 (he ▸ hv)) hC' }

end FloerAnalysis.HS.IsTranslateRegion

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Isotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [PreconnectedSpace S] {d : ℕ}

/-- **Factors of small waves.**  Near every crossing of a family with the cores of bands, for all
small waves, the crossing, the zero at which the wave rises and the crossing of the wave are the
vertices of a factor within the height of the wave, for any third set which is there on the wave
alone. -/
theorem exists_waveFactors {G : Fin d → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i))
    (hGd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j)
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hbG : ∀ i s, b i (Circle.exp s) = G i (s, 0)) {ψ : ℝ}
    (hzeros : ∀ i s, Real.sin (s - ψ) = 0 → G i (s, 0) ∉ circleSet a) :
    ∃ U : S → Set S, (∀ p ∈ circleSet a ∩ circleSet b, U p ∈ 𝓝 p) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c : Fin d → Circle → S,
        (∀ i s, c i (Circle.exp s) = G i (s, η * Real.sin (s - ψ))) →
        ∀ i k (C₀ : Set S), C₀ ∩ G i '' {q | |q.2| ≤ η ∧ |q.2| < 1} ⊆ range (c i) →
        ∀ p ∈ range (a k) ∩ range (b i), ∀ v ∈ U p, v ∈ range (a k) ∩ range (c i) →
          ∃ Ψ : ℂ → S, IsTriangleFactor (circleSet a) (circleSet b) C₀ Ψ ∧
            HasFactorTurns (a k) (b i) (c i) Ψ ∧
            Ψ '' closedBall 0 1 ⊆ G i '' {q | |q.2| ≤ η ∧ |q.2| < 1} ∧
            Ψ (-Complex.I) = p ∧ Ψ Complex.I = v ∧ Ψ (-1) = HS.orientedBand (G i) (ψ, 0) := by
  obtain ⟨U, hU, h⟩ := HS.exists_bandTranslateRegions hG ha hb hab hbG hzeros
  refine ⟨U, hU, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT one_pos] with η hη hη1 c hc i k C₀ hC₀ p hp v hv hv'
  obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hx, hI, hy⟩ := hη c hc i k p hp v hv hv'
  refine ⟨Ψ, hR.isTriangleFactor_of_crossed (subset_iUnion (fun m => range (a m)) k) ?_ ?_ ?_,
    hR.hasFactorTurns, hR.region.image_eq.subset.trans hK, hx, hI, hy⟩
  · rintro w ⟨hw, hwK⟩
    obtain ⟨m, u, rfl⟩ := mem_iUnion.1 hw
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨q, hq, he⟩ := hK hwK
    rw [hbG] at he
    obtain rfl := hGd i m q (s, 0) hq.2 (by simp) he
    exact mem_range_self _
  · exact (inter_subset_inter_right _ hK).trans hC₀
  · refine ((finite_singleton (G i (ψ + π, 0))).insert (G i (ψ, 0))).subset ?_
    rintro _ ⟨⟨u, rfl⟩, w, hw⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨r, rfl⟩ := Circle.exp_surjective w
    rw [hbG, hc] at hw
    rw [hbG]
    have hle : |η * Real.sin (r - ψ)| < 1 := by
      rw [abs_mul, abs_of_pos hη1.1]
      exact (mul_le_of_le_one_right hη1.1.le (Real.abs_sin_le_one _)).trans_lt hη1.2
    obtain ⟨h2, n, hn⟩ := (hG i).injective (r, _) (s, 0) hle (by simp) hw
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 ((mul_eq_zero.1 h2).resolve_left hη1.1.ne')
    simp only at hn
    rcases Int.even_or_odd m with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · refine Or.inl ?_
      rw [show s = ψ + ((l - n : ℤ) : ℝ) * (2 * π) by push_cast at hm ⊢; linarith,
        (hG i).periodic_int]
    · refine Or.inr ?_
      rw [mem_singleton_iff, show s = ψ + π + ((l - n : ℤ) : ℝ) * (2 * π) by
        push_cast at hm ⊢; linarith, (hG i).periodic_int]

end FloerTheory.TorsionNonvanishing

end
