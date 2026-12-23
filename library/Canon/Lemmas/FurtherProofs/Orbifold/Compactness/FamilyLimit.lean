/-
Solutions of the equations of a family of perturbations for parameters which converge.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Calm
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Concentration
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.FourthPower
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.MovingMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Rebase
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Pointwise

/-!
# Solutions for parameters which converge over orbifolds

Solutions of the equations of a family of perturbations, for parameters which converge, are
approximate solutions for the limit of the parameters.  Their equations differ from that of the
limit by a small multiple of the curvature and a small term.  Where the energy does not concentrate
the curvature is bounded in `L⁴`.

## Main results

* `FurtherProofs.Orbifold.Family.exists_tendsto_eLpNorm_equation`: the equation for the limit near
  one point.
* `FurtherProofs.Orbifold.Family.isApproximateSolution`: **solutions for parameters which
  converge** are approximate solutions.
* `FurtherProofs.Orbifold.Family.equation_components_of_notMem`: off the core the equation is
  the same for all parameters.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {x : M}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {l₀ : Λ}
  {Q : Perturbation (F.stretch (P.metric l₀))} (hQ : Q.toFun = (P.rebase l₀).term l₀)
  {ι : Type*} {𝓁 : Filter ι} {l : ι → Λ} {A : ι → M → FormSpace}

omit [I.Boundaryless] [T2Space M] in
/-- The terms for parameters which converge. -/
private theorem eventually_norm_term_sub_le (hl : Tendsto l 𝓁 (𝓝 l₀))
    (hA : ∀ n, F.IsConnection (A n)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in 𝓁, ∀ y, ‖P.term l₀ (A n) y - P.term (l n) (A n) y‖ ≤ δ := by
  have h1 : Tendsto (fun n => ∑ m, |P.coefficient m l₀ - P.coefficient m (l n)| *
      (P.localTerm m).bound) 𝓁 (𝓝 0) := by
    have h2 : Tendsto (fun n => ∑ m, |P.coefficient m l₀ - P.coefficient m (l n)| *
        ((P.localTerm m).bound : ℝ)) 𝓁 (𝓝 (∑ m : P.Index, |P.coefficient m l₀ -
          P.coefficient m l₀| * ((P.localTerm m).bound : ℝ))) :=
      tendsto_finsetSum _ fun m _ => ((tendsto_const_nhds.sub
        (((P.contDiff_coefficient m).continuous.tendsto l₀).comp hl)).abs).mul_const _
    simpa using h2
  filter_upwards [h1.eventually_le_const hδ] with n hn y
  refine le_trans ?_ hn
  have h2 : P.term l₀ (A n) y - P.term (l n) (A n) y =
      ∑ m, (P.coefficient m l₀ - P.coefficient m (l n)) • (P.localTerm m).toFun (A n) y := by
    simp only [term, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sub_smul]
  rw [h2]
  refine norm_sum_le_of_le _ fun m _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h3 := (P.localTerm m).enorm_le y (hA n)
  rw [enorm_eq_nnnorm] at h3
  exact_mod_cast h3

include hQ

/-- The equation for one parameter as that of one perturbation. -/
theorem equation_components (A : M → FormSpace) (x : M) :
    Q.equation ((P.metric l₀).components A) x =
      F.theory.equation (P.metric l₀) A x + P.term l₀ A x := by
  have h1 : (P.rebase l₀).term l₀ ((P.metric l₀).components A) x =
      P.term l₀ ((P.metric l₀).inv.components ((P.metric l₀).components A)) x := rfl
  rw [Perturbation.equation, Pi.add_apply, hQ, h1, (P.metric l₀).components_inv]
  rfl

/-- Off the core the equation is the same for all parameters. -/
theorem equation_components_of_notMem {A : M → FormSpace} (hA : F.IsConnection A) {x : M}
    (hx : x ∉ P.core) (l : Λ) : Q.equation ((P.metric l₀).components A) x =
      F.theory.equation (P.metric l) A x + P.term l A x := by
  rw [P.equation_components hQ, P.term_eq_of_notMem _ hx, P.term_eq_of_notMem _ hx,
    QuaternionBundle.equation_congr (hA.1.isSmoothAt x)
      ((P.metric_eq_one l₀ hx).trans (P.metric_eq_one l hx).symm)]

/-- The equations for parameters which converge. -/
private theorem exists_norm_equation_le (hl : Tendsto l 𝓁 (𝓝 l₀)) (hA : ∀ n, F.IsConnection (A n))
    (x : M) : ∃ K ∈ 𝓝 x, ∀ ε > 0, ∀ᶠ n in 𝓁, ∀ y ∈ K,
      ‖Q.equation ((P.metric l₀).components (A n)) y‖ ≤
        ‖(F.theory.equation (P.metric (l n)) (A n) + P.term (l n) (A n)) y‖ + (ε + ε *
          √((F.stretch (P.metric l₀)).energyDensity ((P.metric l₀).components (A n)) y)) := by
  have : LocallyCompactSpace M := OrbifoldSpace.locallyCompactSpace_quotient I M
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds x
  refine ⟨K, hK, fun ε hε => ?_⟩
  filter_upwards [hl.eventually (P.isSmoothFamily_metric.eventually_norm_equation_sub_le F hKc l₀
    hε), eventually_norm_term_sub_le (P := P) hl hA hε] with n h1 h2 y hy
  have h3 : Q.equation ((P.metric l₀).components (A n)) y =
      (F.theory.equation (P.metric (l n)) (A n) + P.term (l n) (A n)) y +
        ((P.term l₀ (A n) y - P.term (l n) (A n) y) + (F.theory.equation (P.metric l₀) (A n) y -
          F.theory.equation (P.metric (l n)) (A n) y)) := by
    rw [P.equation_components hQ, Pi.add_apply]
    abel
  rw [h3]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add (h2 y) (h1 y hy (A n) ((hA n).1.isSmoothAt y)))))

/-- **The self-dual curvature for the limit** of the parameters is bounded, up to a small multiple
of the curvature, where the left sides of the equations are bounded. -/
theorem exists_norm_selfDualCurvature_le (hl : Tendsto l 𝓁 (𝓝 l₀))
    (hA : ∀ n, F.IsConnection (A n)) {b : ℝ≥0} (h : ∃ V ∈ 𝓝 x, ∀ᶠ n in 𝓁, ∀ y ∈ V,
      ‖(F.theory.equation (P.metric (l n)) (A n) + P.term (l n) (A n)) y‖ ≤ b) {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in 𝓁, ∀ y ∈ V, ∀ i,
      ‖(F.stretch (P.metric l₀)).selfDualCurvature ((P.metric l₀).components (A n)) i y‖ ≤ N + ε *
        √((F.stretch (P.metric l₀)).energyDensity ((P.metric l₀).components (A n)) y) := by
  obtain ⟨K, hK, hK'⟩ := exists_norm_equation_le hQ hl hA x
  obtain ⟨V, hV, h⟩ := h
  refine ⟨b + ε + Q.bound, K ∩ V, inter_mem hK hV, ?_⟩
  filter_upwards [hK' ε hε, h] with n h1 h2 y hy i
  have h3 : (F.stretch (P.metric l₀)).selfDualCurvature ((P.metric l₀).components (A n)) i y =
      Q.equation ((P.metric l₀).components (A n)) y i.succ -
        Q.toFun ((P.metric l₀).components (A n)) y i.succ := (add_sub_cancel_right _ _).symm
  have h4 := enorm_le_coe.1 (Q.enorm_le y ((F.isConnection_components (P.metric l₀)).2 (hA n)))
  rw [h3]
  refine (norm_sub_le _ _).trans ((add_le_add ((PiLp.norm_apply_le _ _).trans (h1 y hy.1))
    ((PiLp.norm_apply_le _ _).trans (NNReal.coe_le_coe.2 h4))).trans ?_)
  linarith [h2 y hy.2]

/-- **Near solutions for parameters which converge** solve the equation for the limit better and
better near points where the energy does not concentrate. -/
theorem exists_tendsto_eLpNorm_equation (hl : Tendsto l 𝓁 (𝓝 l₀)) (hA : ∀ n, F.IsConnection (A n))
    {b : ℝ≥0} (h : ∃ V ∈ 𝓝 x, T.IsSmallOn b V 𝓁 fun n =>
      F.theory.equation (P.metric (l n)) (A n) + P.term (l n) (A n))
    (hE : (F.stretch (P.metric l₀)).IsCalmAt 𝓁 (fun n => (P.metric l₀).components (A n)) x) :
    ∃ V ∈ 𝓝 x, ∀ p ∈ errorExponents, Tendsto (fun n =>
      eLpNorm (Q.equation ((P.metric l₀).components (A n))) p
        ((T.stretch (P.metric l₀)).volume.restrict V)) 𝓁 (𝓝 0) := by
  have hB (n : ι) := (F.isConnection_components (P.metric l₀)).2 (hA n)
  obtain ⟨ε₀, hε₀, h4⟩ := (F.stretch (P.metric l₀)).exists_eLpNorm_energyDensity_le x
  obtain ⟨N, V₁, hV₁, hN⟩ := exists_norm_selfDualCurvature_le hQ hl hA
    (h.imp fun V hV => ⟨hV.1, hV.2.norm_le⟩) hε₀
  obtain ⟨V₂, hV₂, hE⟩ := hE ε₀ hε₀
  obtain ⟨V₃, hV₃, C, hC⟩ := h4 N (inter_mem hV₁ hV₂)
  obtain ⟨K, hK, hK'⟩ := exists_norm_equation_le hQ hl hA x
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨O, hxO, hO, hOt⟩ := (T.stretch (P.metric l₀)).volume.exists_isOpen_measure_lt_top x
  obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.1
    (inter_mem (inter_mem hV₃ hK) (inter_mem hV (hO.mem_nhds hxO)))
  refine ⟨W, hWo.mem_nhds hxW, fun p hp => ENNReal.tendsto_nhds_zero.2 fun η hη => ?_⟩
  obtain ⟨hp1, hpt⟩ := one_le_and_ne_top hp
  set μ := (T.stretch (P.metric l₀)).volume.restrict W with hμ
  have hWt : (T.stretch (P.metric l₀)).volume W ≠ ⊤ :=
    ((measure_mono fun y hy => (hWV hy).2.2).trans_lt hOt).ne
  have hμt : μ univ ≠ ⊤ := by rwa [hμ, Measure.restrict_apply_univ]
  have hp4 : p ≤ 4 := by
    rcases hp with rfl | rfl | rfl
    · norm_num
    · exact ENNReal.div_le_of_le_mul (by norm_num)
    · exact ENNReal.div_le_of_le_mul (by norm_num)
  have hp0 : 0 ≤ 1 / p.toReal - 1 / (4 : ℝ≥0∞).toReal := sub_nonneg.2 (one_div_le_one_div_of_le
    (ENNReal.toReal_pos (one_pos.trans_le hp1).ne' hpt) (ENNReal.toReal_mono (by simp) hp4))
  set D := μ univ ^ p.toReal⁻¹ + C * μ univ ^ (1 / p.toReal - 1 / (4 : ℝ≥0∞).toReal)
  have hD : D ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) hμt,
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0 hμt)⟩
  obtain ⟨ε, hεη, hε⟩ : ∃ ε : ℝ, ENNReal.ofReal ε * D ≤ η / 2 ∧ 0 < ε := by
    have h5 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * D) (𝓝[>] 0) (𝓝 0) := by
      have h6 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
        simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const h6 (.inr hD)
    exact ((h5.eventually_le_const (ENNReal.half_pos hη.ne')).and self_mem_nhdsWithin).exists
  filter_upwards [hN, hE, hK' ε hε, (h.stretch P.isCompact_core fun _ => P.metric_eq_one
    l₀).eventually_exists_eLpNorm_le (fun y hy => (hWV hy).2.1) hWt hp1 hpt
      (ENNReal.half_pos hη.ne')] with n h5 h6 h7 ⟨g, hg, hgW, hgη⟩
  set e := fun y => √((F.stretch (P.metric l₀)).energyDensity ((P.metric l₀).components (A n)) y)
  have he : AEStronglyMeasurable e μ :=
    (QuaternionBundle.continuous_energyDensity (hB n)).sqrt.aestronglyMeasurable
  have h8 : eLpNorm e 4 μ ≤ C := (eLpNorm_mono_measure _ (Measure.restrict_mono
    (fun y hy => (hWV hy).1.1) le_rfl)).trans (hC _ (hB n)
      ((lintegral_mono_set inter_subset_right).trans h6) fun y hy => h5 y hy.1)
  calc eLpNorm (Q.equation ((P.metric l₀).components (A n))) p μ
      ≤ eLpNorm (g + ((fun _ => ε) + ε • e)) p μ :=
        eLpNorm_mono_ae_real (ae_restrict_of_forall_mem hWo.measurableSet fun y hy =>
          (h7 y (hWV hy).1.2).trans (add_le_add (hgW y hy) le_rfl))
    _ ≤ η / 2 + (ENNReal.ofReal ε * μ univ ^ p.toReal⁻¹ + ENNReal.ofReal ε *
          (C * μ univ ^ (1 / p.toReal - 1 / (4 : ℝ≥0∞).toReal))) := by
        refine (eLpNorm_add_le hg.aestronglyMeasurable (aestronglyMeasurable_const.add
          (he.const_smul ε)) hp1).trans (add_le_add hgη ((eLpNorm_add_le aestronglyMeasurable_const
            (he.const_smul ε) hp1).trans (add_le_add ?_ ?_)))
        · refine (eLpNorm_le_of_ae_bound (C := ε) (.of_forall fun _ => ?_)).trans_eq (mul_comm _ _)
          rw [Real.norm_of_nonneg hε.le]
        · refine (eLpNorm_const_smul ε e p μ).trans_le ?_
          rw [← Real.enorm_of_nonneg hε.le]
          exact mul_le_mul' le_rfl ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp4 he).trans
            (mul_le_mul' h8 le_rfl))
    _ ≤ η := by
        rw [← mul_add]
        exact (add_le_add le_rfl hεη).trans_eq (ENNReal.add_halves η)

/-- **Near solutions for parameters which converge** are approximate solutions for the limit.  It is
enough that the left sides of the equations are small. -/
theorem isApproximateSolution_of_isSmallOn (hl : Tendsto l 𝓁 (𝓝 l₀))
    (hA : ∀ n, F.IsConnection (A n)) {𝓠 : Set (Perturbation (F.stretch (P.metric l₀)))} {τ : M → ℝ}
    (hC : ∃ C : ℝ≥0, ∀ᶠ n in 𝓁,
      ∫⁻ x, (F.stretch (P.metric l₀)).endDensity τ ((P.metric l₀).components (A n)) x
        ∂(T.stretch (P.metric l₀)).volume ≤ C)
    (h𝓠 : ∃ t₀ : ℝ, ∀ t : ℝ, ∀ᶠ n in 𝓁, ∃ Q ∈ 𝓠, ∀ x, t₀ < τ x → τ x < t →
      Q.equation ((P.metric l₀).components (A n)) x = 0) {b : ℝ≥0}
    (h : ∀ x, ∃ V ∈ 𝓝 x, T.IsSmallOn b V 𝓁 fun n =>
      F.theory.equation (P.metric (l n)) (A n) + P.term (l n) (A n)) :
    Q.IsApproximateSolution 𝓠 τ 𝓁 fun n => (P.metric l₀).components (A n) :=
  ⟨fun n => (F.isConnection_components (P.metric l₀)).2 (hA n), hC, fun x _ hε =>
    exists_norm_selfDualCurvature_le hQ hl hA ((h x).imp fun _ hV => ⟨hV.1, hV.2.norm_le⟩) hε,
    fun x hE => exists_tendsto_eLpNorm_equation hQ hl hA (h x) hE, h𝓠⟩

/-- **Solutions for parameters which converge** are approximate solutions for the limit.  It is
enough that the left sides of the equations converge to zero. -/
theorem isApproximateSolution (hl : Tendsto l 𝓁 (𝓝 l₀))
    (hA : ∀ n, F.IsConnection (A n)) {𝓠 : Set (Perturbation (F.stretch (P.metric l₀)))} {τ : M → ℝ}
    (hC : ∃ C : ℝ≥0, ∀ᶠ n in 𝓁,
      ∫⁻ x, (F.stretch (P.metric l₀)).endDensity τ ((P.metric l₀).components (A n)) x
        ∂(T.stretch (P.metric l₀)).volume ≤ C)
    (h𝓠 : ∃ t₀ : ℝ, ∀ t : ℝ, ∀ᶠ n in 𝓁, ∃ Q ∈ 𝓠, ∀ x, t₀ < τ x → τ x < t →
      Q.equation ((P.metric l₀).components (A n)) x = 0)
    (h : ∀ x, ∃ V ∈ 𝓝 x, ∀ δ > 0, ∀ᶠ n in 𝓁, ∀ y ∈ V,
      ‖F.theory.equation (P.metric (l n)) (A n) y + P.term (l n) (A n) y‖ ≤ δ) :
    Q.IsApproximateSolution 𝓠 τ 𝓁 fun n => (P.metric l₀).components (A n) :=
  P.isApproximateSolution_of_isSmallOn hQ hl hA hC h𝓠 fun x => (h x).imp fun _ h =>
    ⟨h.1, MetricFrame.isSmallOn_of_forall h.2 one_pos⟩

end FurtherProofs.Orbifold.Family
