/-
The first derivatives of sections over the cylinder by a connection.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.ChartNorms
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.SquareLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces

/-!
# The norm of first order by a connection

A connection `d + Γ` may replace the coordinate derivatives `d` in the norm of first order of
sections over the cylinder: the two norms are equivalent over the compact parts of the charts.

## Main results

* `InstantonFloer.Admissible.exists_covariant_le`: the two norms over a part of a chart.
* `InstantonFloer.Admissible.tendsto_totalNormSq_one_iff`: the two norms over a finite cover.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb FurtherProofs.InstantonKnot.Official

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A}

/-- The square of a length in terms of two others. -/
private theorem sq_le_of_le_add {a d x b : ENNReal} (h : a ≤ d + b * x) :
    a ^ 2 ≤ (4 + 4 * b ^ 2) * (x ^ 2 + d ^ 2) := by
  refine (pow_le_pow_left' h 2).trans ((add_sq_le _ _).trans ?_)
  calc 4 * (d ^ 2 + (b * x) ^ 2) = 4 * b ^ 2 * x ^ 2 + 4 * d ^ 2 := by ring
    _ ≤ (4 + 4 * b ^ 2) * x ^ 2 + (4 + 4 * b ^ 2) * d ^ 2 :=
      add_le_add (mul_le_mul_left le_add_self _) (mul_le_mul_left le_self_add _)
    _ = _ := (mul_add _ _ _).symm

/-- **The norm of first order by a connection** `d + Γ` over a compact part of a chart. -/
theorem exists_covariant_le (i : A.Index) {C : Set (Coord 3)} (hC : IsCompact C)
    (hCi : C ⊆ A.domain i)
    {Γ : Coord 3 → End3 × (Fin 3 → End3) →L[ℝ] ℝ × Coord 3 →L[ℝ] End3 × (Fin 3 → End3)}
    (hΓ : ContinuousOn Γ C) (ε : ℝ) : ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ u : ℝ → FramePair A,
      ContDiffOn ℝ ∞ (valueAt u i) (univ ×ˢ A.domain i) →
        ∫⁻ p in univ ×ˢ C, (‖Real.exp (ε * p.1) • valueAt u i p‖ₑ ^ 2 +
          ‖fderiv ℝ (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) p +
            Γ p.2 (Real.exp (ε * p.1) • valueAt u i p)‖ₑ ^ 2) ≤ c * normSq ε 1 i C u ∧
        normSq ε 1 i C u ≤ c * ∫⁻ p in univ ×ˢ C, (‖Real.exp (ε * p.1) • valueAt u i p‖ₑ ^ 2 +
          ‖fderiv ℝ (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) p +
            Γ p.2 (Real.exp (ε * p.1) • valueAt u i p)‖ₑ ^ 2) := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hΓ
  set b := ENNReal.ofReal B
  have hb : 1 + (4 + 4 * b ^ 2) ≠ ⊤ := by finiteness
  refine ⟨1 + (4 + 4 * b ^ 2), hb, fun u hu => ?_⟩
  set f : ℝ × Coord 3 → End3 × (Fin 3 → End3) := fun q => Real.exp (ε * q.1) • valueAt u i q
  have hm : MeasurableSet ((univ : Set ℝ) ×ˢ C) := MeasurableSet.univ.prod hC.measurableSet
  have h0 (p : ℝ × Coord 3) : ‖iteratedFDeriv ℝ 0 f p‖ₑ = ‖f p‖ₑ := by
    rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]
  have h1 (p : ℝ × Coord 3) : ‖iteratedFDeriv ℝ 1 f p‖ₑ = ‖fderiv ℝ f p‖ₑ := by
    rw [← ofReal_norm, norm_iteratedFDeriv_one, ofReal_norm]
  have hn : normSq ε 1 i C u = (∫⁻ p in univ ×ˢ C, ‖f p‖ₑ ^ 2) +
      ∫⁻ p in univ ×ˢ C, ‖fderiv ℝ f p‖ₑ ^ 2 := by
    simp only [normSq, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [f] at h0 h1 ⊢
    simp only [h0, h1]
  have hΓf (p : ℝ × Coord 3) (hp : p ∈ univ ×ˢ C) : ‖Γ p.2 (f p)‖ₑ ≤ b * ‖f p‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((Γ p.2).le_of_opNorm_le (hB p.2 hp.2) _)
  have ha : AEMeasurable (fun p => ‖f p‖ₑ ^ 2) (volume.restrict (univ ×ˢ C)) :=
    (aemeasurable_derivs (ε := ε) hu hC hCi 0).congr (.of_forall fun p => congrArg (· ^ 2) (h0 p))
  constructor
  · rw [hn, ← lintegral_add_left' ha, ← lintegral_const_mul' _ _ hb]
    refine setLIntegral_mono' hm fun p hp => ?_
    rw [add_mul, one_mul]
    exact add_le_add le_self_add (sq_le_of_le_add
      ((enorm_add_le _ _).trans (add_le_add_right (hΓf p hp) _)))
  · rw [hn, add_mul, one_mul]
    refine add_le_add (lintegral_mono fun p => le_self_add) ?_
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine setLIntegral_mono' hm fun p hp => sq_le_of_le_add ?_
    calc ‖fderiv ℝ f p‖ₑ = ‖fderiv ℝ f p + Γ p.2 (f p) - Γ p.2 (f p)‖ₑ := by
          rw [add_sub_cancel_right]
      _ ≤ _ := enorm_sub_le.trans (add_le_add_right (hΓf p hp) _)

/-- **The norm of first order by a connection** over a finite cover of the bifold. -/
theorem tendsto_totalNormSq_one_iff {K : Finset A.Index × (A.Index → Set (Coord 3))}
    (hK : K ∈ compactCovers A)
    {Γ : A.Index → Coord 3 → End3 × (Fin 3 → End3) →L[ℝ] ℝ × Coord 3 →L[ℝ] End3 × (Fin 3 → End3)}
    (hΓ : ∀ i ∈ K.1, ContinuousOn (Γ i) (K.2 i)) (ε : ℝ) {ι : Type*} {l : Filter ι}
    {u : ι → ℝ → FramePair A}
    (hu : ∀ n i, ContDiffOn ℝ ∞ (valueAt (u n) i) (univ ×ˢ A.domain i)) :
    Tendsto (fun n => totalNormSq K ε 1 (u n)) l (𝓝 0) ↔
      Tendsto (fun n => ∑ i ∈ K.1, ∫⁻ p in univ ×ˢ K.2 i,
        (‖Real.exp (ε * p.1) • valueAt (u n) i p‖ₑ ^ 2 +
          ‖fderiv ℝ (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt (u n) i q) p +
            Γ i p.2 (Real.exp (ε * p.1) • valueAt (u n) i p)‖ₑ ^ 2)) l (𝓝 0) := by
  have h (i : A.Index) (hi : i ∈ K.1) :=
    exists_covariant_le i (hK.1 i hi).1 (hK.1 i hi).2 (hΓ i hi) ε
  choose! c hc h using h
  have key {f g : ι → A.Index → ENNReal} (hfg : ∀ n, ∀ i ∈ K.1, f n i ≤ c i * g n i)
      (hg : Tendsto (fun n => ∑ i ∈ K.1, g n i) l (𝓝 0)) :
      Tendsto (fun n => ∑ i ∈ K.1, f n i) l (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ∑ i ∈ K.1, c i) hg
      (.inr (ENNReal.sum_ne_top.2 hc))
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (hfg n i hi).trans (mul_le_mul_right
      (Finset.single_le_sum (f := g n) (fun _ _ => zero_le) hi) _)
  exact ⟨key fun n i hi => (h i hi (u n) (hu n i)).1, key fun n i hi => (h i hi (u n) (hu n i)).2⟩

end InstantonFloer.Admissible
