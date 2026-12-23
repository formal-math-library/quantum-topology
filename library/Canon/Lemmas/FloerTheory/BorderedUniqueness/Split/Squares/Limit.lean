/-
Limits of tamed solutions that solve a fixed equation outside small squares.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Chain
import Canon.Lemmas.FloerAnalysis.REG.Removal.Extension
import Canon.Lemmas.FloerAnalysis.TRI.BoundedPiece
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBounds

/-!
# Limits off shrinking squares

Tamed solutions on pieces of the strip carry little energy on small squares.  If outside boundedly
many squares of sides tending to zero their structures are those of a fixed family, a continuous
pointwise limit solves the equation of the family: off the finitely many limits of the centres the
derivatives converge, the energy passes to the limit, and the remaining points are removable.

## Main results

* `FloerTheory.BorderedUniqueness.IsTamedSolution.translate`: translates are tamed solutions.
* `FloerTheory.BorderedUniqueness.isStripSolution_of_continuousOn`: continuous removal.
* `FloerTheory.BorderedUniqueness.isStripSolution_limit_offSquares`: the limit and its energy.
-/

open Set Metric Filter MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

section TamedSolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {T₀ T₁ K : Set X}
  {Tame : (∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) → Prop}

/-- A solution on the piece `D` of the strip with an edge, with values in `K`, of an equation
whose structures satisfy `Tame` inside. -/
structure IsTamedSolution (T₀ T₁ K : Set X)
    (Tame : (∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) → Prop)
    (D : Set (ℝ × ℝ))
    (F : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (v : ℝ × ℝ → X) : Prop where
  /-- It is a solution. -/
  solution : IsStripSolution T₀ T₁ F D v
  /-- The piece is connected inside. -/
  isPreconnected : IsPreconnected (D ∩ Ioo (0 : ℝ) 1 ×ˢ univ)
  /-- The piece has an edge. -/
  exists_edge : ∃ q ∈ D, q.1 = 0 ∨ q.1 = 1
  /-- The values lie in the set. -/
  mem : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, v z ∈ K
  /-- The structures inside are tamed. -/
  tame : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, Tame (F z)

/-- A translate of a tamed solution is one. -/
theorem IsTamedSolution.translate {D : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {v : ℝ × ℝ → X} (h : IsTamedSolution T₀ T₁ K Tame D F v) (τ : ℝ) :
    IsTamedSolution T₀ T₁ K Tame ((fun z => z + (0, τ)) ⁻¹' D) (fun z => F (z + (0, τ)))
      fun z => v (z + (0, τ)) := by
  have hpre : (fun z : ℝ × ℝ => z + ((0 : ℝ), τ)) ⁻¹' D ∩ Ioo (0 : ℝ) 1 ×ˢ univ =
      (fun z : ℝ × ℝ => z - ((0 : ℝ), τ)) '' (D ∩ Ioo (0 : ℝ) 1 ×ˢ univ) := by
    ext z
    refine ⟨fun hz => ⟨z + (0, τ), ⟨hz.1, by simpa using hz.2.1, mem_univ _⟩, by simp⟩, ?_⟩
    rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
    exact ⟨by simpa using hw, by simpa using hw'.1, mem_univ _⟩
  refine ⟨h.solution.translate_preimage τ, hpre ▸ h.isPreconnected.image _
      (continuous_id.sub continuous_const).continuousOn, ?_, fun z hz => h.mem _ ⟨hz.1,
        by simpa using hz.2.1, mem_univ _⟩,
    fun z hz => h.tame _ ⟨hz.1, by simpa using hz.2.1, mem_univ _⟩⟩
  obtain ⟨q, hq, hq'⟩ := h.exists_edge
  exact ⟨q - (0, τ), by simpa using hq, by simpa using hq'⟩

end TamedSolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set X} {e : X → W} {K : Set X}
  {Tame : (∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) → Prop}

omit [FiniteDimensional ℝ W] in
/-- **Continuous removal.**  A continuous map that solves the equation off finitely many points,
with finite energy near them, solves it there too. -/
theorem isStripSolution_of_continuousOn (T : IsStripTarget (E := E) T₀ T₁ e) {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsLocalStructureFamily T₀ T₁ D fun _ : Unit => J) {B : Set (ℝ × ℝ)} (hB : B.Finite)
    {g : ℝ × ℝ → X} (hg : IsStripSolution T₀ T₁ J (D \ B) g)
    (hgc : ContinuousOn g (D ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hE : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∃ r > 0, ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z r,
      ENNReal.ofReal (‖fderiv ℝ (e ∘ g) w‖ ^ 2) ≠ ⊤) :
    IsStripSolution T₀ T₁ J D g := by
  classical
  -- near each point it is a solution
  have key : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∃ U, z ∈ U ∧ U ⊆ D ∧
      IsStripSolution T₀ T₁ J U g := by
    intro z hz
    by_cases hzB : z ∈ B
    swap
    · exact ⟨D \ B, ⟨hz.1, hzB⟩, sdiff_subset, hg⟩
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 (hD.inter
      (hB.sdiff (t := {z})).isClosed.isOpen_compl)
      z ⟨hz.1, fun h => h.2 rfl⟩
    obtain ⟨J₁, hJ₁, hJeq⟩ := hJ (r / 4) (by positivity)
    have hsub : ball z (r / 4) ⊆ D := fun y hy =>
      (hrD (ball_subset_ball (by linarith) hy)).1
    have hJy : ∀ y ∈ ball z (r / 4), y ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
        J₁ () y = J y := fun y hy hyS => hJeq () y hyS fun w hw =>
      (hrD (mem_ball.2 (by
        linarith [dist_triangle w y z, mem_ball.1 hy, mem_closedBall.1 hw]))).1
    have hv : IsStripSolution T₀ T₁ (J₁ ()) (ball z (r / 4) \ {z}) g := by
      have hsub' : ball z (r / 4) \ {z} ⊆ D \ B := fun y hy =>
        ⟨hsub hy.1, fun h => (hrD (ball_subset_ball (by linarith) hy.1)).2 ⟨h, hy.2⟩⟩
      refine ⟨isOpen_ball.sdiff isClosed_singleton,
        hg.contMDiffOn.mono (inter_subset_inter_left _ hsub'), fun y hy => ?_,
        fun t ht => hg.edge_zero t (hsub' ht), fun t ht => hg.edge_one t (hsub' ht)⟩
      rw [hJy y hy.1.1 ⟨Ioo_subset_Icc_self hy.2.1, mem_univ _⟩]
      exact hg.equation y ⟨hsub' hy.1, hy.2⟩
    obtain ⟨s, hs, hfin⟩ := hE z hz
    obtain ⟨q, hq⟩ := hv.exists_isStripSolution_update T hJ₁ isOpen_ball
      ⟨mem_ball_self (by positivity), hz.2⟩ isCompact_univ (fun _ _ => mem_univ _) hs hfin
    -- the new value is the old one
    have hγ : Tendsto (fun t : ℝ => ((z.1, z.2 + t) : ℝ × ℝ)) (𝓝[≠] 0)
        (𝓝[(ball z (r / 4) ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ {z}] z) := by
      have h : Tendsto (fun t : ℝ => ((z.1, z.2 + t) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝 z) :=
        ((continuous_const.prodMk (continuous_const.add continuous_id)).tendsto' 0 z
          (by simp)).mono_left nhdsWithin_le_nhds
      refine tendsto_nhdsWithin_iff.2 ⟨h, ?_⟩
      filter_upwards [h.eventually (ball_mem_nhds z (by positivity : 0 < r / 4)),
        self_mem_nhdsWithin] with t ht ht0
      refine ⟨⟨ht, hz.2.1, mem_univ _⟩, fun he => ht0 ?_⟩
      simpa using congrArg Prod.snd he
    have hqz : q = g z := by
      have h₁ := ((hq.contMDiffOn.continuousOn z ⟨mem_ball_self (by positivity), hz.2⟩).mono
        sdiff_subset).tendsto.comp hγ
      rw [Function.update_self] at h₁
      have h₂ := ((hgc z hz).mono fun y hy => ⟨hsub hy.1.1, hy.1.2⟩).tendsto.comp hγ
      refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
      filter_upwards [(tendsto_nhdsWithin_iff.1 hγ).2] with t ht
      simp only [Function.comp_apply]
      rw [Function.update_of_ne ht.2]
    rw [hqz, Function.update_eq_self] at hq
    refine ⟨_, mem_ball_self (by positivity), hsub,
      hq.isOpen, hq.contMDiffOn, fun y hy => ?_, hq.edge_zero, hq.edge_one⟩
    rw [← hJy y hy.1 ⟨Ioo_subset_Icc_self hy.2.1, mem_univ _⟩]
    exact hq.equation y hy
  refine ⟨hD, fun z hz => ?_, fun z hz => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨U, hzU, -, hU⟩ := key z hz
    exact (hU.contMDiffOn z ⟨hzU, hz.2⟩).mono_of_mem_nhdsWithin (inter_mem
      (nhdsWithin_le_nhds (hU.isOpen.mem_nhds hzU))
      (mem_of_superset self_mem_nhdsWithin fun y hy => hy.2))
  · obtain ⟨U, hzU, -, hU⟩ := key z ⟨hz.1, Ioo_subset_Icc_self hz.2.1, mem_univ _⟩
    exact hU.equation z ⟨hzU, hz.2⟩
  · obtain ⟨U, hzU, -, hU⟩ := key (0, t) ⟨ht, by simp, mem_univ _⟩
    exact hU.edge_zero t hzU
  · obtain ⟨U, hzU, -, hU⟩ := key (1, t) ⟨ht, by simp, mem_univ _⟩
    exact hU.edge_one t hzU

variable
  (hsmall : ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (D : Set (ℝ × ℝ))
    (F : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (v : ℝ × ℝ → X),
    IsTamedSolution T₀ T₁ K Tame D F v →
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ D →
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) ≤ ENNReal.ofReal η)

include hsmall in
/-- **Limits off squares.**  Tamed solutions whose structures are, outside squares of sides
tending to zero, those of a family have as continuous limits solutions of the family, and their
energy in a part of the strip bounds that of the limit. -/
theorem isStripSolution_limit_offSquares (T : IsStripTarget (E := E) T₀ T₁ e) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsLocalStructureFamily T₀ T₁ Ω fun _ : Unit => J)
    (hJc : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ Ω → ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) J (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) J (z, y))))
    {D : ℕ → Set (ℝ × ℝ)}
    {F : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsTamedSolution T₀ T₁ K Tame (D n) (F n) (v n))
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (heq : ∀ z ∈ Ω ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ D n ∧
      ∀ y ∈ closedBall z r ∩ Ioo (0 : ℝ) 1 ×ˢ univ, (∀ i, δ n < dist y (Z n i)) →
        F n y (v n y) = J y (v n y))
    {g : ℝ × ℝ → X} (hgc : ContinuousOn g (Ω ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hlim : ∀ z ∈ Ω ∩ Icc (0 : ℝ) 1 ×ˢ univ, Tendsto (fun n => v n z) atTop (𝓝 (g z))) :
    IsStripSolution T₀ T₁ J Ω g ∧
      ∀ U ⊆ Ω ∩ Ioo (0 : ℝ) 1 ×ˢ univ, MeasurableSet U → ∀ a : ℝ≥0∞,
        (∀ᶠ n in atTop, ∫⁻ w in U, ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) w‖ ^ 2) ≤ a) →
        ∫⁻ w in U, ENNReal.ofReal (‖fderiv ℝ (e ∘ g) w‖ ^ 2) ≤ a := by
  classical
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨θ, B, hθ, hB, havoid⟩ := exists_subseq_avoids Z hδ
  -- off the limits of the centres
  have key : ∀ z ∈ (Ω \ B) ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∃ r > 0, ball z r ⊆ Ω \ B ∧
      IsStripSolution T₀ T₁ J (ball z r) g ∧
      ∀ y ∈ ball z r ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        Tendsto (fun n => fderiv ℝ (e ∘ v (θ n)) y) atTop (𝓝 (fderiv ℝ (e ∘ g) y)) := by
    intro z hz
    obtain ⟨r₀, hr₀, hr₀Ω⟩ := Metric.isOpen_iff.1 (hΩ.sdiff hB.isClosed) z hz.1
    obtain ⟨r₁, hr₁, hev₁⟩ := heq z ⟨hz.1.1, hz.2⟩
    obtain ⟨r₂, hr₂, hev₂⟩ := havoid z hz.1.2
    set r := min r₀ (min r₁ r₂)
    have hr : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
    have hrΩ : ball z r ⊆ Ω \ B := (ball_subset_ball (min_le_left _ _)).trans hr₀Ω
    have hr1 : ball z r ⊆ closedBall z r₁ := ball_subset_closedBall.trans
      (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)))
    have hr2 : ball z r ⊆ closedBall z r₂ := ball_subset_closedBall.trans
      (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hθ.tendsto_atTop.eventually hev₁).and hev₂)
    have hN := fun n : ℕ => hN₀ (n + N₀) le_add_self
    have hsol : ∀ n, IsStripSolution T₀ T₁ J (ball z r) (v (θ (n + N₀))) := fun n => by
      have hsub := hr1.trans (hN n).1.1
      refine ⟨isOpen_ball, (hv _).solution.contMDiffOn.mono (inter_subset_inter_left _ hsub),
        fun y hy => ?_, fun t ht => (hv _).solution.edge_zero t (hsub ht),
        fun t ht => (hv _).solution.edge_one t (hsub ht)⟩
      rw [← (hN n).1.2 y ⟨hr1 hy.1, hy.2⟩ fun i =>
        not_le.1 fun h => disjoint_left.1 ((hN n).2 i) (hr2 hy.1) (mem_closedBall.2 h)]
      exact (hv _).solution.equation y ⟨hsub hy.1, hy.2⟩
    have hpiece : IsBoundedPiece T₀ T₁ e (ball z r) (fun _ => J) J fun n => v (θ (n + N₀)) := by
      refine ⟨T, isOpen_ball, hsol, fun ρ hρ => ?_, fun η hη ρ hρ => ?_,
        fun x w hw hwD y hy => hJc x w hw (hrΩ hwD).1 y hy⟩
      · obtain ⟨J₁, hJ₁, hJeq⟩ := hJ.comp (fun _ : ℕ => ()) ρ hρ
        exact ⟨J₁, hJ₁, fun n w hw hwD => hJeq n w hw (hwD.trans fun y hy => (hrΩ hy).1)⟩
      · obtain ⟨ρ', hρ', h⟩ := hsmall η hη ρ hρ
        exact ⟨ρ', hρ', fun n w hw s hs hwD => h _ _ _ (hv _) w hw s hs
          (hwD.trans (hr1.trans (hN n).1.1))⟩
    obtain ⟨C, hC⟩ := hpiece.exists_bounds
    obtain ⟨hg, -, hder⟩ := isStripSolution_of_tendsto_bounded T (J := fun _ => J)
      hpiece.tendsto_coeff
      isOpen_ball hsol (fun ρ hρ k n => hC ρ hρ k n) (g := g) fun y hy =>
        (hlim y ⟨(hrΩ hy.1).1, hy.2⟩).comp (hθ.tendsto_atTop.comp (tendsto_add_atTop_nat N₀))
    exact ⟨r, hr, hrΩ, hg, fun y hy => (tendsto_add_atTop_iff_nat N₀).1 (hder y hy)⟩
  have hg : IsStripSolution T₀ T₁ J (Ω \ B) g := by
    refine ⟨hΩ.sdiff hB.isClosed, fun z hz => ?_, fun z hz => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨r, hr, -, hU, -⟩ := key z hz
      exact (hU.contMDiffOn z ⟨mem_ball_self hr, hz.2⟩).mono_of_mem_nhdsWithin (inter_mem
        (nhdsWithin_le_nhds (ball_mem_nhds z hr))
        (mem_of_superset self_mem_nhdsWithin fun y hy => hy.2))
    · obtain ⟨r, hr, -, hU, -⟩ := key z ⟨hz.1, Ioo_subset_Icc_self hz.2.1, mem_univ _⟩
      exact hU.equation z ⟨mem_ball_self hr, hz.2⟩
    · obtain ⟨r, hr, -, hU, -⟩ := key (0, t) ⟨ht, by simp, mem_univ _⟩
      exact hU.edge_zero t (mem_ball_self hr)
    · obtain ⟨r, hr, -, hU, -⟩ := key (1, t) ⟨ht, by simp, mem_univ _⟩
      exact hU.edge_one t (mem_ball_self hr)
  have hFatou : ∀ U ⊆ Ω ∩ Ioo (0 : ℝ) 1 ×ˢ univ, MeasurableSet U → ∀ a : ℝ≥0∞,
      (∀ᶠ n in atTop, ∫⁻ w in U, ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) w‖ ^ 2) ≤ a) →
      ∫⁻ w in U, ENNReal.ofReal (‖fderiv ℝ (e ∘ g) w‖ ^ 2) ≤ a := by
    intro U hU hUm a hev
    have hnull : ∀ᵐ w ∂(volume : Measure (ℝ × ℝ)).restrict U, w ∈ U \ B := by
      filter_upwards [ae_restrict_mem hUm, ae_restrict_of_ae
        (compl_mem_ae_iff.2 (hB.measure_zero (volume.prod volume)))] with w hw hwB
      exact ⟨hw, hwB⟩
    refine le_trans (le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_liminf_le fun n =>
      ENNReal.measurable_ofReal.comp ((measurable_fderiv ℝ (e ∘ v (θ n))).norm.pow_const 2)))
      (liminf_le_of_frequently_le' (hθ.tendsto_atTop.eventually hev).frequently)
    filter_upwards [hnull] with w hw
    obtain ⟨r, hr, -, -, hder⟩ := key w ⟨⟨(hU hw.1).1, hw.2⟩,
      Ioo_subset_Icc_self (hU hw.1).2.1, mem_univ _⟩
    exact (((ENNReal.continuous_ofReal.tendsto _).comp
      ((hder w ⟨mem_ball_self hr, (hU hw.1).2⟩).norm.pow 2)).liminf_eq).symm
  refine ⟨isStripSolution_of_continuousOn T hΩ hJ hB hg hgc fun z hz => ?_, hFatou⟩
  obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hz.1)
  refine ⟨r, hr, ((hFatou _ (fun w hw => ⟨hrΩ hw.2, hw.1⟩)
    ((measurableSet_Ioo.prod MeasurableSet.univ).inter measurableSet_closedBall) (ENNReal.ofReal A)
    (Eventually.of_forall fun n => (lintegral_mono_set inter_subset_left).trans (hA n)))
      |>.trans_lt ENNReal.ofReal_lt_top).ne⟩

end FloerTheory.BorderedUniqueness

end
