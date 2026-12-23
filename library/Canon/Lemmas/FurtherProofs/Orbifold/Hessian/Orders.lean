/-
Covariant derivatives of all orders and the scale of an operator of Dirac type over an orbifold.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Bounded
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Orders
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Readings
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize

/-!
# The orders of the scale over an orbifold

Over a closed orbifold a family of smooth sections has covariant derivatives up to the order `m`
which are bounded in square mean if and only if its readings in the charts are bounded in the local
Sobolev norms of order `m`.  So the norms of the covariant derivatives are those of the scale of any
operator of Dirac type.

## Main definition

* `FurtherProofs.Orbifold.SmoothSection.gradient`: the covariant derivative.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isBddSobolev_read_iff`: the norms in the charts.
* `FurtherProofs.Orbifold.MetricBundle.isScaleBounded_of_orderSize`: maps of sections.
-/

open Set Module MeasureTheory Manifold DiracSystem
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V}

variable [I.Boundaryless]

/-- The covariant derivative of a smooth section. -/
def SmoothSection.gradient (u : SmoothSection F) : SmoothSection F.forms :=
  .mk F.forms (F.gradient u) (MetricBundle.isSmooth_gradient u.isSmooth)

namespace MetricBundle

/-- The potential of the connection in a chart. -/
private theorem exists_readings_gradient [MeasurableSpace E] [BorelSpace E] [CompactSpace X]
    [T2Space X] (F : MetricBundle T V) (c : T.chartIndex) (l : Fin n) :
    ∃ Γ : E → V →L[ℝ] V, ContDiffOn ℝ ∞ Γ (F.readings.domain c) ∧
      ∀ u : SmoothSection F, ∀ y ∈ F.readings.domain c,
        F.forms.readings.read c u.gradient y l = fderiv ℝ (F.readings.read c u) y
          (chartVectorField (T.cover.gauge (T.cover.index (lift (c : X))) l)
            (lift (c : X) : Cover I X) y) + Γ y (F.readings.read c u y) := by
  set k := T.cover.index (lift (c : X))
  set φ := chart I (c : X)
  refine ⟨fun y => LinearMap.toContinuousLinearMap
    (∑ j, T.cover.turn k (φ.symm y) l j • F.cover.form k j (φ.symm y)), ?_, fun u y hy => ?_⟩
  · refine contDiffOn_clm_apply.2 fun p => ((((F.cover.contMDiffOn_form k l p).comp
      ((contMDiffOn_extChartAt_symm _).mono inter_subset_left) fun y hy =>
        T.window_subset_gauge c hy.2).contDiffOn)).congr fun y _ => ?_
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  · set v : Cover I X := φ.symm y
    have hv : v ∈ T.cover.source k := T.window_subset_gauge c hy.2
    have hu : F.cover.IsSmooth (u ∘ proj) := u.isSmooth
    have hr : fderiv ℝ (F.readings.read c u) y (chartVectorField (T.cover.gauge k l)
        (lift (c : X) : Cover I X) y) =
          ∑ j, T.cover.turn k v l j • frameDeriv T.cover.frame j (F.cover.read k (u ∘ proj)) v := by
      refine (fderiv_comp_extChartAt_symm_chartVectorField (T.cover.gauge k l) _ hy.1
        ((hu.contMDiffAt hv).mdifferentiableAt (by simp))).trans ?_
      exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, LinearMap.smul_apply]
    rw [hr, ← Finset.sum_add_distrib]
    refine (F.cover.forms_turn_apply k v (F.gradient u (proj v)) l).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    have e : F.gradient u (proj v) j = F.cover.deriv j (u ∘ proj) v :=
      congrFun (u.isSmooth.deriv_comp_proj j) v
    rw [e, InstantonKnot.MetricBundle.turn_deriv hv (hu.isDiffAt v), smul_add]
    rfl

/-- A constant vector has smooth coefficients in the frame of a gauge, read in a chart. -/
private theorem exists_coordinates (T : MetricFrame I X n) (c : X) (v : E) :
    ∃ a : Fin n → E → ℝ, (∀ l, ContDiffOn ℝ ∞ (a l) (T.windowImage c)) ∧
      ∀ y ∈ T.windowImage c, ∑ l, a l y •
        chartVectorField (T.cover.gauge (T.cover.index (lift c)) l) (lift c : Cover I X) y = v := by
  let x : T.cover.Base := Refined.toBase.symm (lift c)
  have h : T.windowImage c ⊆ (extChartAt I x).target := fun y hy => by
    let z : T.cover.Base := Refined.toBase.symm ((chart I c).symm y)
    have h1 : z ∈ (extChartAt I x).source := by
      rw [Refined.extChartAt_source]
      exact ⟨T.window_subset_source c hy.2, T.window_subset_gauge c hy.2⟩
    have h2 : extChartAt I x z = y := (chart I c).right_inv hy.1
    exact h2 ▸ (extChartAt I x).map_source h1
  obtain ⟨a, ha, hav⟩ := T.cover.exists_coordinates x v
  exact ⟨a, fun l => (ha l).mono h, fun y hy => hav y (h hy)⟩

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace X] [T2Space X]

/-- A family of sections is bounded to the order `m + 1` in the charts if it and its covariant
derivatives are bounded to the order `m`. -/
private theorem isBddSobolev_succ_iff {α : Type*} {p : α → SmoothSection F} {m : ℕ}
    (c : T.chartIndex) :
    IsBddSobolev (finBasis ℝ E).addHaar (finBasis ℝ E) (F.readings.domain c) (m + 1)
        (fun a => F.readings.read c (p a)) ↔
      IsBddSobolev (finBasis ℝ E).addHaar (finBasis ℝ E) (F.readings.domain c) m
        (fun a => F.readings.read c (p a)) ∧
      IsBddSobolev (finBasis ℝ E).addHaar (finBasis ℝ E) (F.readings.domain c) m
        (fun a => F.forms.readings.read c (p a).gradient) := by
  have hU := F.readings.isOpen_domain c
  choose Γ hΓ hread using F.exists_readings_gradient c
  set Z : Fin n → E → E := fun l =>
    chartVectorField (T.cover.gauge (T.cover.index (lift (c : X))) l) (lift (c : X) : Cover I X)
  have hZ (l : Fin n) : ContDiffOn ℝ ∞ (Z l) (F.readings.domain c) := fun y hy =>
    (T.cover.contDiffAt_chartVectorField _ l _ hy.1
      (T.window_subset_gauge c hy.2)).contDiffWithinAt
  refine ⟨fun h => ⟨h.of_succ, ?_⟩, fun h => ⟨⟨h.1.contDiffOn, h.1.isLocBdd⟩, fun j => ?_⟩⟩
  · let ι (l : Fin n) : V →L[ℝ] PiLp 2 fun _ : Fin n => V :=
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm :
        (Fin n → V) →L[ℝ] PiLp 2 fun _ : Fin n => V) ∘L ContinuousLinearMap.single ℝ (fun _ => V) l
    have h1 (l : Fin n) := (IsBddSobolev.sum hU .univ fun j _ => (h.deriv j).clm_apply hU
      (((LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord j)).contDiff.comp_contDiffOn
        (hZ l)).smul (contDiffOn_const (c := ContinuousLinearMap.id ℝ V)))).add hU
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
    have e := congrArg (fderiv ℝ (F.readings.read c (p a)) y) ((finBasis ℝ E).sum_repr (Z l y))
    simp only [map_sum, map_smul] at e
    exact e
  · obtain ⟨b, hb, hbj⟩ := exists_coordinates T (c : X) (finBasis ℝ E j)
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

variable [MeasurableSpace X] [BorelSpace X]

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
    {a : T.chartIndex → Fin (finrank ℝ E) → E → V →L[ℝ] V} {b : T.chartIndex → E → V →L[ℝ] V}
    (h : F.readings.IsDirac (finBasis ℝ E) D a b) {k l : ℕ} {C : ℝ≥0}
    (hK : ∀ u, eLpNorm (F.orderSize l (K u)) 2 T.volume ≤
      C * eLpNorm (F.orderSize k u) 2 T.volume) : h.solvableOperator.IsScaleBounded k l K := by
  obtain ⟨R, hR⟩ := isBddSobolev_read_iff.1 (h.isBddSobolev_unitBall k)
  refine h.isScaleBounded_of_read K fun p hp => isBddSobolev_read_iff.2 ⟨C * R, fun u => ?_⟩
  rw [hp, ENNReal.coe_mul]
  exact (hK u).trans (mul_le_mul_right (hR u) _)

end MetricBundle

end FurtherProofs.Orbifold
