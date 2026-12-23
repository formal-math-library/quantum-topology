/-
Limits of tamed solutions that solve a fixed equation near all but finitely many points.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.Limit

/-!
# Limits off finitely many points

If tamed solutions of bounded energy eventually solve the equation of a family near every point
but finitely many, a continuous limit solves it everywhere, with energy at most the bound.

## Main results

* `FloerTheory.BorderedUniqueness.isStripSolution_limit_offFinite`: the limit and its energy.
-/

open Set Metric Filter MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set X} {e : X → W} {K : Set X}
  {Tame : (∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) → Prop}
  (hsmall : ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (D : Set (ℝ × ℝ))
    (F : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (v : ℝ × ℝ → X),
    IsTamedSolution T₀ T₁ K Tame D F v →
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ D →
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) ≤ ENNReal.ofReal η)

include hsmall in
/-- **Limits off finitely many points.**  The limit solves the equation also at the exceptional
points, and its energy is at most the bound. -/
theorem isStripSolution_limit_offFinite (T : IsStripTarget (E := E) T₀ T₁ e) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsLocalStructureFamily T₀ T₁ Ω fun _ : Unit => J)
    (hJc : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ Ω → ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) J (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) J (z, y))))
    {F : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsTamedSolution T₀ T₁ K Tame Ω (F n) (v n))
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    {B : Set (ℝ × ℝ)} (hB : B.Finite)
    (heq : ∀ z ∈ (Ω \ B) ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∃ r > 0, ∀ᶠ n in atTop,
      ∀ y ∈ closedBall z r ∩ Ioo (0 : ℝ) 1 ×ˢ univ, F n y (v n y) = J y (v n y))
    {g : ℝ × ℝ → X} (hgc : ContinuousOn g (Ω ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hlim : ∀ z ∈ Ω ∩ Icc (0 : ℝ) 1 ×ˢ univ, Tendsto (fun n => v n z) atTop (𝓝 (g z))) :
    IsStripSolution T₀ T₁ J Ω g ∧ ∀ U ⊆ Ω ∩ Ioo (0 : ℝ) 1 ×ˢ univ, MeasurableSet U →
      ∫⁻ w in U, ENNReal.ofReal (‖fderiv ℝ (e ∘ g) w‖ ^ 2) ≤ ENNReal.ofReal A := by
  have hJ' : IsLocalStructureFamily T₀ T₁ (Ω \ B) fun _ : Unit => J := fun δ hδ => by
    obtain ⟨J', hJ', h⟩ := hJ δ hδ
    exact ⟨J', hJ', fun i z hz hzD => h i z hz (hzD.trans sdiff_subset)⟩
  obtain ⟨hsol, hF⟩ := isStripSolution_limit_offSquares hsmall T (hΩ.sdiff hB.isClosed) hJ'
    (fun x z hz hzD => hJc x z hz hzD.1) hv hA (ι := Empty) (Z := fun _ i => i.elim) (δ := 0)
    tendsto_const_nhds (fun z hz => by
      obtain ⟨r, hr, hev⟩ := heq z hz
      obtain ⟨r', hr', hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hz.1.1)
      exact ⟨min r r', lt_min hr hr', hev.mono fun n hn =>
        ⟨(closedBall_subset_closedBall (min_le_right _ _)).trans hsub, fun y hy _ =>
          hn y ⟨closedBall_subset_closedBall (min_le_left _ _) hy.1, hy.2⟩⟩⟩)
    (hgc.mono (inter_subset_inter_left _ sdiff_subset)) fun z hz => hlim z ⟨hz.1.1, hz.2⟩
  have hE : ∀ U ⊆ Ω ∩ Ioo (0 : ℝ) 1 ×ˢ univ, MeasurableSet U →
      ∫⁻ w in U, ENNReal.ofReal (‖fderiv ℝ (e ∘ g) w‖ ^ 2) ≤ ENNReal.ofReal A := by
    intro U hU hUm
    rw [← setLIntegral_congr (sdiff_null_ae_eq_self (hB.measure_zero (volume.prod volume)) :
      (U \ B : Set (ℝ × ℝ)) =ᵐ[volume] U)]
    exact hF _ (fun w hw => ⟨⟨(hU hw.1).1, hw.2⟩, (hU hw.1).2⟩) (hUm.diff hB.measurableSet) _
      (Eventually.of_forall fun n => (lintegral_mono_set
        fun w hw => (hU hw.1).2).trans (hA n))
  refine ⟨isStripSolution_of_continuousOn T hΩ hJ hB hsol hgc fun z hz => ?_, hE⟩
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hz.1)
  exact ⟨r, hr, ((hE _ (fun w hw => ⟨hrΩ hw.2, hw.1⟩)
    ((measurableSet_Ioo.prod MeasurableSet.univ).inter measurableSet_closedBall)).trans_lt
      ENNReal.ofReal_lt_top).ne⟩

end FloerTheory.BorderedUniqueness

end
