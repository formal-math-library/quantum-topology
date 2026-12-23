/-
Covariant derivatives of all orders and the scale of an operator of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Bounded
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Dirac
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize

/-!
# The orders of the scale

Over a closed manifold a family of smooth sections has covariant derivatives up to the order `m`
which are bounded in square mean if and only if its readings in the charts are bounded in the local
Sobolev norms of order `m`.  So the norms of the covariant derivatives are those of the scale of any
operator of Dirac type.

## Main definition

* `FurtherProofs.InstantonKnot.SmoothSection.gradient`: the covariant derivative.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isBddSobolev_read_iff`: the norms in the charts.
* `FurtherProofs.InstantonKnot.MetricBundle.isScaleBounded_of_orderSize`: maps of sections.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- A constant vector has smooth coefficients in the frame of a gauge, read in a chart. -/
theorem MetricFrame.exists_coordinates (T : MetricFrame I M n) (c : T.Base) (v : E) :
    ∃ a : Fin n → E → ℝ, (∀ l, ContDiffOn ℝ ∞ (a l) (extChartAt I c).target) ∧
      ∀ y ∈ (extChartAt I c).target, ∑ l, a l y •
        chartVectorField (T.gauge (T.index c) l) (Refined.toBase c) y = v := by
  set X : Fin n → E → E := fun l => chartVectorField (T.gauge (T.index c) l) (Refined.toBase c)
  set L : E → (Fin n → ℝ) →L[ℝ] E := fun y =>
    ∑ i, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (X i y)
  have hL (y : E) (a : Fin n → ℝ) : L y a = ∑ i, a i • X i y := by simp [L]
  have hLs : ∀ y ∈ (extChartAt I c).target, ContDiffAt ℝ ∞ L y := fun y hy =>
    ContDiffAt.sum fun i _ => (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) E
      (ContinuousLinearMap.proj i)).contDiff.contDiffAt.comp y
        (T.contDiffAt_chartVectorField (T.index c) i (Refined.toBase c)
          (Refined.extChartAt_target_subset c hy) (Refined.toBase_symm_mem c hy))
  have hinv : ∀ y ∈ (extChartAt I c).target,
      ∃ Φ : (Fin n → ℝ) ≃L[ℝ] E, (Φ : (Fin n → ℝ) →L[ℝ] E) = L y := fun y hy => by
    obtain ⟨B, hB⟩ := T.exists_basis_chartVectorField (T.index c) (Refined.toBase c)
      (Refined.extChartAt_target_subset c hy) (Refined.toBase_symm_mem c hy)
    refine ⟨B.equivFun.symm.toContinuousLinearEquiv, ContinuousLinearMap.ext fun a => ?_⟩
    rw [hL]
    exact (B.equivFun_symm_apply a).trans (Finset.sum_congr rfl fun i _ => by rw [hB])
  refine ⟨fun i y => (L y).inverse v i, fun i y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨Φ, hΦ⟩ := hinv y hy
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (L y) := hΦ ▸ contDiffAt_map_inverse Φ
    exact ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp y
      ((h1.comp y (hLs y hy)).clm_apply contDiffAt_const)).contDiffWithinAt
  · obtain ⟨Φ, hΦ⟩ := hinv y hy
    exact (hL y _).symm.trans (ContinuousLinearMap.IsInvertible.self_apply_inverse ⟨Φ, hΦ⟩ v)

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V}

/-- The covariant derivative of a smooth section. -/
def SmoothSection.gradient (u : SmoothSection F) : SmoothSection F.forms :=
  .mk F.forms (F.gradient u) (MetricBundle.isSmooth_gradient u.isSmooth)

namespace MetricBundle

/-- The covariant derivative in a chart. -/
private theorem readings_gradient (u : SmoothSection F)
    (c : DiracSystem.SectionCharts.chartIndex I T.Base) {y : E} (hy : y ∈ F.readings.domain c)
    (l : Fin n) : F.forms.readings.read c u.gradient y l =
      fderiv ℝ (F.readings.read c u) y
        (chartVectorField (T.gauge (T.index (c : T.Base)) l) (Refined.toBase (c : T.Base)) y) +
      ∑ j, T.turn (T.index (c : T.Base)) ((extChartAt I (c : T.Base)).symm y) l j •
        F.form (T.index (c : T.Base)) j ((extChartAt I (c : T.Base)).symm y)
          (F.readings.read c u y) := by
  set k := T.index (c : T.Base)
  set x : M := (extChartAt I (c : T.Base)).symm y
  have hk : x ∈ T.source k := Refined.toBase_symm_mem (c : T.Base) hy
  have hr : fderiv ℝ (F.readings.read c u) y (chartVectorField (T.gauge k l)
      (Refined.toBase (c : T.Base)) y) =
        ∑ j, T.turn k x l j • frameDeriv T.frame j (F.read k u) x := by
    refine (fderiv_comp_extChartAt_symm_chartVectorField (T.gauge k l)
      (Refined.toBase (c : T.Base)) (Refined.extChartAt_target_subset (c : T.Base) hy)
      ((u.isSmooth.contMDiffAt hk).mdifferentiableAt (by simp))).trans ?_
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
  rw [hr, ← Finset.sum_add_distrib]
  refine (F.forms_turn_apply k x (F.gradient u x) l).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [gradient_apply, F.turn_deriv hk (u.isSmooth.isDiffAt x), smul_add]
  rfl

/-- The potential of the connection in a chart. -/
private theorem exists_readings_gradient (F : MetricBundle T V)
    (c : DiracSystem.SectionCharts.chartIndex I T.Base) (l : Fin n) :
    ∃ Γ : E → V →L[ℝ] V, ContDiffOn ℝ ∞ Γ (F.readings.domain c) ∧
      ∀ u : SmoothSection F, ∀ y ∈ F.readings.domain c,
        F.forms.readings.read c u.gradient y l = fderiv ℝ (F.readings.read c u) y
          (chartVectorField (T.gauge (T.index (c : T.Base)) l) (Refined.toBase (c : T.Base)) y) +
            Γ y (F.readings.read c u y) := by
  refine ⟨fun y => LinearMap.toContinuousLinearMap
    (∑ j, T.turn (T.index (c : T.Base)) ((extChartAt I (c : T.Base)).symm y) l j •
      F.form (T.index (c : T.Base)) j ((extChartAt I (c : T.Base)).symm y)), ?_, fun u y hy => ?_⟩
  · refine contDiffOn_clm_apply.2 fun p => ((((F.contMDiffOn_form (T.index (c : T.Base)) l p).comp
      ((contMDiffOn_extChartAt_symm (n := ∞) (I := I) (M := M) (Refined.toBase (c : T.Base))).mono
        (Refined.extChartAt_target_subset (c : T.Base))) fun y hy =>
          Refined.toBase_symm_mem (c : T.Base) hy).contDiffOn)).congr fun y _ => ?_
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  · rw [readings_gradient u c hy l]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, LinearMap.smul_apply]

open DiracSystem in
/-- A family of sections is bounded to the order `m + 1` in the charts if it and its covariant
derivatives are bounded to the order `m`. -/
private theorem isBddSobolev_succ_iff {α : Type*} {p : α → SmoothSection F} {m : ℕ}
    (c : SectionCharts.chartIndex I T.Base) :
    IsBddSobolev (finBasis ℝ E).addHaar (finBasis ℝ E) (F.readings.domain c) (m + 1)
        (fun a => F.readings.read c (p a)) ↔
      IsBddSobolev (finBasis ℝ E).addHaar (finBasis ℝ E) (F.readings.domain c) m
        (fun a => F.readings.read c (p a)) ∧
      IsBddSobolev (finBasis ℝ E).addHaar (finBasis ℝ E) (F.readings.domain c) m
        (fun a => F.forms.readings.read c (p a).gradient) := by
  have hU := F.readings.isOpen_domain c
  choose Γ hΓ hread using F.exists_readings_gradient c
  set X : Fin n → E → E := fun l =>
    chartVectorField (T.gauge (T.index (c : T.Base)) l) (Refined.toBase (c : T.Base))
  have hX (l : Fin n) : ContDiffOn ℝ ∞ (X l) (F.readings.domain c) := fun y hy =>
    (T.contDiffAt_chartVectorField (T.index (c : T.Base)) l (Refined.toBase (c : T.Base))
      (Refined.extChartAt_target_subset (c : T.Base) hy)
      (Refined.toBase_symm_mem (c : T.Base) hy)).contDiffWithinAt
  refine ⟨fun h => ⟨h.of_succ, ?_⟩, fun h => ⟨⟨h.1.contDiffOn, h.1.isLocBdd⟩, fun j => ?_⟩⟩
  · let ι (l : Fin n) : V →L[ℝ] PiLp 2 fun _ : Fin n => V :=
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm :
        (Fin n → V) →L[ℝ] PiLp 2 fun _ : Fin n => V) ∘L ContinuousLinearMap.single ℝ (fun _ => V) l
    have h1 (l : Fin n) := (IsBddSobolev.sum hU .univ fun j _ => (h.deriv j).clm_apply hU
      (((LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord j)).contDiff.comp_contDiffOn
        (hX l)).smul (contDiffOn_const (c := ContinuousLinearMap.id ℝ V)))).add hU
          (h.of_succ.clm_apply hU (hΓ l))
    refine (IsBddSobolev.sum hU .univ fun l _ => (h1 l).clm_apply hU
      (contDiffOn_const (c := ι l))).congr hU fun a y hy => ?_
    have hι (v : Fin n → V) : ∑ l, ι l (v l) = WithLp.toLp 2 v := PiLp.ext fun i => by
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · exact Pi.single_eq_same (M := fun _ => V) i (v i)
      · exact fun l _ hl => Pi.single_eq_of_ne' (M := fun _ => V) hl (v l)
      · simp
    refine (hι _).trans (PiLp.ext fun l => ?_)
    rw [hread l _ y hy]
    refine congrArg (· + Γ l y (F.readings.read c (p a) y)) ?_
    have e := congrArg (fderiv ℝ (F.readings.read c (p a)) y) ((finBasis ℝ E).sum_repr (X l y))
    simp only [map_sum, map_smul] at e
    exact e
  · obtain ⟨b, hb, hbj⟩ := T.exists_coordinates (c : T.Base) (finBasis ℝ E j)
    have h1 (l : Fin n) := ((h.2.clm_apply hU (contDiffOn_const
      (c := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) l))).add hU
        (h.1.clm_apply hU (hΓ l).neg)).clm_apply hU
          ((hb l).smul (contDiffOn_const (c := ContinuousLinearMap.id ℝ V)))
    refine (IsBddSobolev.sum hU .univ fun l _ => h1 l).congr hU fun a y hy => ?_
    have e := congrArg (fderiv ℝ (F.readings.read c (p a)) y) (hbj y hy)
    simp only [map_sum, map_smul] at e
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) e
    show b l y • (F.forms.readings.read c (p a).gradient y l +
      -Γ l y (F.readings.read c (p a) y)) = _
    rw [hread l _ y hy, add_neg_cancel_right]

variable [MeasurableSpace M] [BorelSpace M]

/-- The norm of a smooth section is its norm in `L²`. -/
theorem _root_.FurtherProofs.InstantonKnot.SmoothSection.eLpNorm_eq (u : SmoothSection F) :
    eLpNorm u 2 T.volume = ‖u‖ₑ := by
  have h : MemLp u 2 T.volume := u.isSmooth.memLp 2 (.of_compactSpace _)
  have h1 : ‖h.toLp‖ = ‖u‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def,
      SmoothSection.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx]
  rw [← Lp.enorm_toLp h, enorm_eq_iff_norm_eq, h1]

open DiracSystem in
/-- **The norms in the charts.**  A family of smooth sections is bounded in the local Sobolev norms
of order `m` if and only if its covariant derivatives up to the order `m` are bounded in `L²`. -/
theorem isBddSobolev_read_iff {α : Type*} {p : α → SmoothSection F} {m : ℕ} :
    (∀ c, IsBddSobolev (finBasis ℝ E).addHaar (finBasis ℝ E) (F.readings.domain c) m
      fun a => F.readings.read c (p a)) ↔
        ∃ C : ℝ≥0, ∀ a, eLpNorm (F.orderSize m (p a)) 2 T.volume ≤ C := by
  induction m generalizing V with
  | zero =>
    have h0 (a : α) : eLpNorm (F.orderSize 0 (p a)) 2 T.volume = ‖p a‖ₑ :=
      (eLpNorm_enorm (p a)).trans (p a).eLpNorm_eq
    simp only [h0]
    refine ⟨fun h => ?_, fun ⟨C, hC⟩ c => ⟨fun a => F.readings.contDiffOn_read c (p a), fun a =>
      (F.readings.contDiffOn_read c (p a)).continuousOn, fun K hK hKU => ?_⟩⟩
    · obtain ⟨C, hC⟩ := F.readings.norm_sq_le
      choose D hD using fun c => (h c).isLocBdd.2 (F.readings.core c) (F.readings.isCompact_core c)
        (F.readings.core_subset c)
      refine ⟨(√(|C| * ∑ c, D c)).toNNReal, fun a => ?_⟩
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ((hC (p a)).trans ?_))
      exact (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Finset.sum_nonneg fun c _ => integral_nonneg fun x => sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hD c a) (abs_nonneg C))
    · obtain ⟨D, hD⟩ := F.readings.setIntegral_le c K hK hKU
      refine ⟨|D| * C ^ 2, fun a => (hD (p a)).trans ?_⟩
      refine (mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (abs_nonneg D))
      exact_mod_cast enorm_le_coe.1 (hC a)
  | succ m ih =>
    have h1 := ih (F := F) (p := p)
    have h2 := ih (F := F.forms) (p := fun a => (p a).gradient)
    simp only [isBddSobolev_succ_iff, forall_and]
    refine (and_congr h1 h2).trans ⟨fun ⟨⟨C, hC⟩, D, hD⟩ => ⟨C + D, fun a => ?_⟩,
      fun ⟨C, hC⟩ => ⟨⟨C, fun a => ?_⟩, C, fun a => ?_⟩⟩
    · rw [ENNReal.coe_add]
      refine le_trans ?_ ((eLpNorm_add_le
        (measurable_orderSize m (p a).isSmooth).aestronglyMeasurable
        (measurable_orderSize m (p a).gradient.isSmooth).aestronglyMeasurable
          one_le_two).trans (add_le_add (hC a) (hD a)))
      exact eLpNorm_mono_enorm fun x => add_le_add_left (F.enorm_le_orderSize m (p a) x) _
    · exact (eLpNorm_mono_enorm fun x => F.orderSize_le_orderSize m.le_succ).trans (hC a)
    · exact (eLpNorm_mono_enorm fun x => le_add_self).trans (hC a)

/-- **Maps of sections in the scale.**  A linear map which is bounded from the norm of the covariant
derivatives up to the order `k` to that of the order `l` is so in the scale of an operator of Dirac
type. -/
theorem isScaleBounded_of_orderSize {D K : End ℝ (SmoothSection F)}
    {a : DiracSystem.SectionCharts.chartIndex I T.Base → Fin (finrank ℝ E) → E → V →L[ℝ] V}
    {b : DiracSystem.SectionCharts.chartIndex I T.Base → E → V →L[ℝ] V}
    (h : F.readings.IsDirac (finBasis ℝ E) D a b) {k l : ℕ} {C : ℝ≥0}
    (hK : ∀ u, eLpNorm (F.orderSize l (K u)) 2 T.volume ≤
      C * eLpNorm (F.orderSize k u) 2 T.volume) : h.solvableOperator.IsScaleBounded k l K := by
  obtain ⟨R, hR⟩ := isBddSobolev_read_iff.1 (h.isBddSobolev_unitBall k)
  refine h.isScaleBounded_of_read K fun p hp => isBddSobolev_read_iff.2 ⟨C * R, fun u => ?_⟩
  rw [hp, ENNReal.coe_mul]
  exact (hK u).trans (mul_le_mul_right (hR u) _)

end MetricBundle

end FurtherProofs.InstantonKnot
