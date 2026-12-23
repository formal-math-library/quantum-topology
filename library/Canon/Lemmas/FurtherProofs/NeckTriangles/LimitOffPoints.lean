/-
Limits of solutions on parts of the strip that exhaust it off finitely many points.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Chain
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChartLimit

/-!
# Limits off finitely many points

Solutions of one equation whose domains contain, eventually, a square about each point of an open
part of the strip but finitely many have a limit on all of that part: the singularities of the limit
at the exceptional points can be removed.  Where a solution lives on an open set with null frontier
it is made constant outside, which adds nothing to the Dirichlet integral.

## Main results

* `FurtherProofs.NeckTriangles.dirichletIntegral_piecewise_le`: maps made constant outside a set.
* `FurtherProofs.NeckTriangles.exists_subseq_limit_off_points`: the limit.
* `FurtherProofs.NeckTriangles.exists_subseq_limit_on_part`: the same for maps on open parts.
-/

open Filter Set Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Constant outside.**  A map made constant outside an open set with null frontier has no more
Dirichlet integral than the map on that set. -/
theorem dirichletIntegral_piecewise_le {X : Type*} (e : X → W) (v : ℝ × ℝ → X) {O : Set (ℝ × ℝ)}
    [DecidablePred (· ∈ O)] (hO : IsOpen O) (hfr : volume (frontier O) = 0) (x : X) :
    dirichletIntegral (e ∘ O.piecewise v fun _ => x) univ ≤
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ O, ENNReal.ofReal (‖fderiv ℝ (e ∘ v) z‖ ^ 2) := by
  have hsmall : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ENNReal.ofReal
      (‖fderiv ℝ (e ∘ O.piecewise v fun _ => x) z‖ ^ 2) ≤ O.indicator
        (fun z => ENNReal.ofReal (‖fderiv ℝ (e ∘ v) z‖ ^ 2)) z := by
    filter_upwards [compl_mem_ae_iff.2 hfr] with z hz
    by_cases hzO : z ∈ O
    · have hev : e ∘ O.piecewise v (fun _ => x) =ᶠ[𝓝 z] e ∘ v :=
        eventually_of_mem (hO.mem_nhds hzO) fun p hp =>
          congrArg e (piecewise_eq_of_mem O v _ hp)
      rw [hev.fderiv_eq, indicator_of_mem hzO]
    · have hzc : z ∈ (closure O)ᶜ := fun h => hz ⟨h, fun hi => hzO (interior_subset hi)⟩
      have hev : e ∘ O.piecewise v (fun _ => x) =ᶠ[𝓝 z] fun _ => e x :=
        eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hzc) fun p hp =>
          congrArg e (piecewise_eq_of_notMem O v _ fun h => hp (subset_closure h))
      simp [hev.fderiv_eq]
  refine (lintegral_mono_ae (ae_restrict_of_ae hsmall)).trans ?_
  rw [lintegral_indicator hO.measurableSet, Measure.restrict_restrict hO.measurableSet, inter_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X]
  [FiniteDimensional ℝ W] {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {F : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **Limits off finitely many points.**  Solutions for one structure of a family with bounded
Dirichlet integral, whose domains contain, eventually, a square about each point of the part `D` of
the strip outside the finite set `B₀`, have a subsequence that converges off a finite set to a
solution on all of `D`. -/
theorem exists_subseq_limit_off_points (T : IsStripTarget (E := E) T₀ T₁ e) {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hinf : (D ∩ Icc (0 : ℝ) 1 ×ˢ univ).Infinite) (hF : IsStructureFamily T₀ T₁ F)
    {i : ι} {v : ℕ → ℝ × ℝ → X} {D' : ℕ → Set (ℝ × ℝ)}
    (hv : ∀ n, IsStripSolution T₀ T₁ (F i) (D' n) (v n)) {B₀ : Set (ℝ × ℝ)} (hB₀ : B₀.Finite)
    (hexh : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, z ∉ B₀ →
      ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ D' n)
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) :
    ∃ (ψ : ℕ → ℕ) (B : Set (ℝ × ℝ)) (w : ℝ × ℝ → X), StrictMono ψ ∧ B.Finite ∧
      IsStripSolution T₀ T₁ (F i) D w ∧
      TendstoLocallyUniformlyOn (fun n => e ∘ v (ψ n)) (e ∘ w) atTop
        ((D ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ (B ∪ B₀)) ∧
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ D, ENNReal.ofReal (‖fderiv ℝ (e ∘ w) z‖ ^ 2) ≤
        ENNReal.ofReal A := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hlim : ∀ (x : X), ∀ z ∈ D \ B₀ ∩ S, ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (F i) (z, p.2)) (atTop ×ˢ 𝓝 y)
        (𝓝 (chartCoeff (chartAt E x) (F i) (z, y))) := fun x z hz y hy =>
    have hc := (hF.continuousOn_chartCoeff i (IsManifold.chart_mem_maximalAtlas x)).comp
      (f := fun y : E => (z, y)) (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => ⟨hz.2, hy⟩
    ((hc.continuousAt ((chartAt E x).open_target.mem_nhds hy)).tendsto).comp tendsto_snd
  obtain ⟨-, ψ, B, w, -, hψ, hB, -, hw, hval, -, -, -, hwA⟩ := T.exists_subseq_removed_on
    (hD.sdiff hB₀.isClosed) ((hinf.sdiff hB₀).mono fun z hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩) hF
    (m := fun _ => i) (m' := i) hlim hv (fun z hz => hexh z ⟨hz.1.1, hz.2⟩ hz.1.2) hA
  have hnull : volume B₀ = 0 := hB₀.measure_zero (volume.prod volume)
  have hwA' : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ D, ENNReal.ofReal (‖fderiv ℝ (e ∘ w) z‖ ^ 2) ≤
      ENNReal.ofReal A := by
    refine le_of_eq_of_le (setLIntegral_congr ?_) hwA
    refine (ae_eq_set.2 ⟨?_, ?_⟩)
    · exact measure_mono_null (fun z hz => by_contra fun h => hz.2 ⟨hz.1.1, hz.1.2, h⟩) hnull
    · exact measure_mono_null (fun z hz => absurd ⟨hz.1.1, hz.1.2.1⟩ hz.2) hnull
  obtain ⟨w', hw', hww⟩ := exists_solution_eqOn_sdiff hD (fun D' z u hD' _ hz hu hu' => by
    obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds (show z ∈ D from
      ‹D' ⊆ D› hz.1))
    exact hu.exists_isStripSolution_update T hF hD' hz isCompact_univ (fun _ _ => mem_univ _) hr
      ((lintegral_mono_set (inter_subset_inter_right _ hrD)).trans_lt hu'.lt_top).ne)
    (hB₀.inter_of_left S) inter_subset_right
    (hw.congr_inter (hD.sdiff (hB₀.inter_of_left S).isClosed)
      (fun z hz => ⟨hz.1.1, fun h => hz.1.2 ⟨h, hz.2⟩⟩) fun _ _ => rfl)
    (hwA'.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨ψ, B, w', hψ, hB, hw', ?_, le_of_eq_of_le ?_ hwA'⟩
  · refine (hval.mono fun z hz => ⟨⟨⟨hz.1.1, fun h => hz.2 (Or.inr h)⟩, hz.1.2⟩,
      fun h => hz.2 (Or.inl h)⟩).congr_right fun z hz => congrArg e (hww ⟨hz.1.1, fun h =>
        hz.2 (Or.inr h.1)⟩)
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem ((measurableSet_Ioo.prod MeasurableSet.univ).inter
        hD.measurableSet), compl_mem_ae_iff.2 ((Measure.restrict_apply_le _ B₀).trans_eq
        hnull |>.antisymm bot_le)] with z hz hzB
    have hev : e ∘ w =ᶠ[𝓝 z] e ∘ w' :=
      eventually_of_mem ((hD.sdiff hB₀.isClosed).mem_nhds ⟨hz.2, hzB⟩) fun p hp =>
        congrArg e (hww ⟨hp.1, fun h => hp.2 h.1⟩)
    rw [hev.fderiv_eq]

/-- **Limits on a part of the strip.**  Maps that solve one equation on the parts `O n` of an open
part `R` of the strip, with frontiers without area and bounded Dirichlet integral on `O n`, have a
limit on `R` off finitely many points, if `O n` eventually contains a square about each point of `R`
but finitely many. -/
theorem exists_subseq_limit_on_part (T : IsStripTarget (E := E) T₀ T₁ e) {R : Set (ℝ × ℝ)}
    (hR : IsOpen R) (hinf : (R ∩ Icc (0 : ℝ) 1 ×ˢ univ).Infinite) (hF : IsStructureFamily T₀ T₁ F)
    {i : ι} {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hFJ : ∀ p ∈ R ∩ Icc (0 : ℝ) 1 ×ˢ univ, F i p = J p) {O : ℕ → Set (ℝ × ℝ)}
    (hO : ∀ n, IsOpen (O n)) (hfr : ∀ n, volume (frontier (O n)) = 0) {v : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsStripSolution T₀ T₁ J (R ∩ O n) (v n)) {B₀ : Set (ℝ × ℝ)} (hB₀ : B₀.Finite)
    (hexh : ∀ z ∈ R ∩ Icc (0 : ℝ) 1 ×ˢ univ, z ∉ B₀ →
      ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ O n)
    {A : ℝ} (hA : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ O n,
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) z‖ ^ 2) ≤ ENNReal.ofReal A) :
    ∃ (ψ : ℕ → ℕ) (B : Set (ℝ × ℝ)) (w : ℝ × ℝ → X), StrictMono ψ ∧ B.Finite ∧
      IsStripSolution T₀ T₁ J R w ∧
      TendstoLocallyUniformlyOn (fun n => e ∘ v (ψ n)) (e ∘ w) atTop
        ((R ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B) ∧
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ R, ENNReal.ofReal (‖fderiv ℝ (e ∘ w) z‖ ^ 2) ≤
        ENNReal.ofReal A := by
  classical
  have hsub : ∀ {s : Set (ℝ × ℝ)}, ∀ z ∈ (R ∩ s) ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      z ∈ R ∩ Icc (0 : ℝ) 1 ×ˢ univ := fun z hz =>
    ⟨hz.1.1, Ioo_subset_Icc_self hz.2.1, mem_univ _⟩
  set u : ℕ → ℝ × ℝ → X := fun n => (O n).piecewise (v n) fun _ => v 0 0 with hu
  have huv : ∀ n, EqOn (u n) (v n) (O n) := fun n => piecewise_eqOn _ _ _
  obtain ⟨ψ, B, w, hψ, hB, hw, hlim, hwA⟩ := exists_subseq_limit_off_points T hR hinf hF (i := i)
    (v := u) (D' := fun n => R ∩ O n)
    (fun n => by
      have h := (hv n).congr_inter (hR.inter (hO n)) inter_subset_left
        fun z hz => huv n hz.1.2
      exact ⟨h.isOpen, h.contMDiffOn, fun z hz => by rw [hFJ z (hsub z hz)]; exact h.equation z hz,
        h.edge_zero, h.edge_one⟩)
    hB₀ (fun z hz hzB => by
      obtain ⟨r, hr, hev⟩ := hexh z hz hzB
      obtain ⟨r', hr', hsub'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hR.mem_nhds hz.1)
      exact ⟨min r r', lt_min hr hr', hev.mono fun n hn => subset_inter
        ((closedBall_subset_closedBall (min_le_right _ _)).trans hsub')
        ((closedBall_subset_closedBall (min_le_left _ _)).trans hn)⟩)
    fun n => (dirichletIntegral_piecewise_le e (v n) (hO n) (hfr n) _).trans (hA n)
  refine ⟨ψ, B ∪ B₀, w, hψ, hB.union hB₀, ⟨hw.isOpen, hw.contMDiffOn, fun z hz => ?_, hw.edge_zero,
    hw.edge_one⟩, fun V hV z hz => ?_, hwA⟩
  · rw [← hFJ z ⟨hz.1, Ioo_subset_Icc_self hz.2.1, mem_univ _⟩]
    exact hw.equation z hz
  · obtain ⟨t, ht, hev⟩ := hlim V hV z hz
    obtain ⟨r, hr, hev'⟩ := hexh z hz.1 fun h => hz.2 (Or.inr h)
    refine ⟨t ∩ closedBall z r,
      inter_mem ht (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr)),
      (hev.and (hψ.tendsto_atTop.eventually hev')).mono fun n hn p hp => ?_⟩
    show (e (w p), e (v (ψ n) p)) ∈ V
    rw [← huv _ (hn.2 hp.2)]
    exact hn.1 p hp.1

end FurtherProofs.NeckTriangles

end
