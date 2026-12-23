/-
Covariant derivatives of official forms for a connection that is not the reference connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Curvature

/-!
# Change of the reference connection

The quaternion bundles of two connections on one marked bundle differ by the reference connection
alone.  So the covariant derivatives for every connection are the official ones.

## Main results

* `covForm_toSection`: the covariant derivative of a section.
* `covExtDeriv_toForm`: the covariant exterior derivative of a one-form.
* `divergence_toForm_add`: the covariant divergence of a one-form.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The covariant derivative at a point depends on the gauges and on the potential there. -/
theorem MetricBundle.deriv_congr {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F F' : MetricBundle T V} (h : F'.turn = F.turn) {i : Fin n} {x : M}
    (h' : F'.form (T.index x) i x = F.form (T.index x) i x) (f : M → V) :
    F'.deriv i f x = F.deriv i f x := by
  have hr : F'.read = F.read := by
    unfold MetricBundle.read
    rw [h]
  rw [MetricBundle.deriv, MetricBundle.deriv, hr, h, h']

variable [FiniteDimensional ℝ E]

/-- The covariant derivative of a form at a point depends on the gauges and on the potential
there. -/
theorem MetricBundle.forms_deriv_congr {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F F' : MetricBundle T V}
    (h : F'.turn = F.turn) {i : Fin n} {x : M}
    (h' : F'.form (T.index x) i x = F.form (T.index x) i x) (a : M → PiLp 2 fun _ : Fin n => V) :
    F'.forms.deriv i a x = F.forms.deriv i a x := by
  refine MetricBundle.deriv_congr ?_ ?_ a
  · funext k y
    refine LinearIsometryEquiv.ext fun q => PiLp.ext fun j => ?_
    rw [MetricBundle.forms_turn_apply, MetricBundle.forms_turn_apply, h]
  · refine LinearMap.ext fun q => PiLp.ext fun j => ?_
    rw [MetricBundle.forms_form_apply, MetricBundle.forms_form_apply, h']

namespace Official

private theorem add_mul_sub_mul_add {R : Type*} [Ring R] (a b q : R) :
    (a + b) * q - q * (a + b) = a * q - q * a + ⁅b, q⁆ := by
  rw [Ring.lie_def]
  noncomm_ring

variable [LindelofSpace M] {A : BifoldAtlas n I M (∅ : Set M)} {p : M} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B B' : FrameOneForm A}

/-- The gauges do not depend on the reference connection. -/
theorem turn_quaternionBundle (hB : P.IsConnection B) (hB' : P.IsConnection B') :
    (quaternionBundle (I := I) g ho hA hB').turn = (quaternionBundle (I := I) g ho hA hB).turn := by
  funext k p
  refine LinearIsometryEquiv.ext fun q => ?_
  show (bundleCover g ho hA hB').turn k p q = (bundleCover g ho hA hB).turn k p q
  unfold BundleCover.turn
  split_ifs
  · rfl
  · rfl

/-- The potential for another reference connection. -/
theorem form_quaternionBundle (hB : P.IsConnection B) (hB' : P.IsConnection B')
    {k : (frameCover (I := I) g ho hA).Index} (hk : p ∈ A.chart k.1 '' A.domain k.1) (i : Fin n)
    (q : ℍ[ℝ]) : (quaternionBundle (I := I) g ho hA hB').form k i p q =
      ((quaternionBundle (I := I) g ho hA hB).recentre
        (isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB))).form k i p q := by
  set F := quaternionBundle (I := I) g ho hA hB
  set F' := quaternionBundle (I := I) g ho hA hB'
  set v := (frameCover (I := I) g ho hA).toMetricFrame.frame i p
  have h1 : F.turn k p (toForm (I := I) g ho hA (B' - B) p i) =
      spinValue (formValue (B' - B) k.1 p v) :=
    (turn_eq_chartTurn g ho hA hB hk _).trans
      (chartTurn_toForm (I := I) g ho hA hB (isOneForm_sub hB' hB) hk i)
  have h2 : spinValue (formValue B' k.1 p v) =
      spinValue (formValue B k.1 p v) + spinValue (formValue (B' - B) k.1 p v) := by
    have h : formValue B' k.1 p v = formValue B k.1 p v + formValue (B' - B) k.1 p v := by
      simp only [formValue_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [h]
    exact map_add spinCLM _ _
  have h3 : F.turn k p ⁅toForm (I := I) g ho hA (B' - B) p i, (F.turn k p).symm q⁆ =
      ⁅spinValue (formValue (B' - B) k.1 p v), q⁆ :=
    (QuaternionBundle.turn_lie F k p _ _).trans
      (congrArg₂ (⁅·, ·⁆) h1 ((F.turn k p).apply_symm_apply q))
  refine (F'.form_apply k i p q).trans (Eq.trans ?_ (congrArg₂ (· + ·) (F.form_apply k i p q)
    h3).symm)
  rw [potential_eq, potential_eq, h2]
  exact add_mul_sub_mul_add _ _ _

/-- The covariant derivative of a section for another reference connection. -/
theorem deriv_quaternionBundle (hB : P.IsConnection B) (hB' : P.IsConnection B') (i : Fin n)
    (f : M → ℍ[ℝ]) (p : M) : (quaternionBundle (I := I) g ho hA hB').deriv i f p =
      (quaternionBundle (I := I) g ho hA hB).deriv i f p +
        ⁅toForm (I := I) g ho hA (B' - B) p i, f p⁆ := by
  have hk := (frameCover (I := I) g ho hA).toMetricFrame.mem_source_index p
  have h0 := isSmooth_toForm (I := I) g ho hA hB (isOneForm_sub hB' hB)
  rw [← QuaternionBundle.deriv_recentre h0]
  exact MetricBundle.deriv_congr (F := ((quaternionBundle g ho hA hB).recentre h0).toMetricBundle)
    (turn_quaternionBundle g ho hA hB hB') (LinearMap.ext fun q =>
      form_quaternionBundle g ho hA hB hB' hk i q) f

/-- The covariant derivative of a one-form for another reference connection. -/
theorem forms_deriv_quaternionBundle (hB : P.IsConnection B) (hB' : P.IsConnection B') (i : Fin n)
    (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : M) (j : Fin n) :
    (quaternionBundle (I := I) g ho hA hB').forms.deriv i a p j =
      (quaternionBundle (I := I) g ho hA hB).forms.deriv i a p j +
        ⁅toForm (I := I) g ho hA (B' - B) p i, a p j⁆ := by
  have hk := (frameCover (I := I) g ho hA).toMetricFrame.mem_source_index p
  have h0 := isSmooth_toForm (I := I) g ho hA hB (isOneForm_sub hB' hB)
  rw [← QuaternionBundle.forms_deriv_recentre h0]
  have h := MetricBundle.forms_deriv_congr
    (F := ((quaternionBundle g ho hA hB).recentre h0).toMetricBundle)
    (turn_quaternionBundle g ho hA hB hB') (LinearMap.ext fun q =>
      form_quaternionBundle g ho hA hB hB' hk i q) a
  rw [h]

/-- **The covariant derivative of a section.** -/
theorem covForm_toSection (hB : P.IsConnection B) (hB' : P.IsConnection B') {γ : FrameZeroForm A}
    (hγ : P.IsZeroForm γ) : (quaternionBundle (I := I) g ho hA hB).covForm
      (toForm (I := I) g ho hA (B' - B)) (toSection (I := I) g ho hA γ) =
        toForm (I := I) g ho hA (covDeriv B' γ) :=
  funext fun p => PiLp.ext fun i => (deriv_quaternionBundle g ho hA hB hB' i _ p).symm.trans
    (deriv_toSection g ho hA hB' hγ p i)

/-- **The covariant exterior derivative of a one-form.** -/
theorem covExtDeriv_toForm (hB : P.IsConnection B) (hB' : P.IsConnection B') {b : FrameOneForm A}
    (hb : P.IsOneForm b) (i j : Fin n) (p : M) :
    (quaternionBundle (I := I) g ho hA hB).covExtDeriv (toForm (I := I) g ho hA (B' - B))
      (toForm (I := I) g ho hA b) i j p = toTwoForm (I := I) g ho hA (covCurl B' b) i j p := by
  refine Eq.trans ?_ (extDeriv_toForm g ho hA hB' hb i j p)
  refine Eq.trans ?_ (congrArg₂ (· - ·) (forms_deriv_quaternionBundle g ho hA hB hB' i _ p j)
    (forms_deriv_quaternionBundle g ho hA hB hB' j _ p i)).symm
  rw [QuaternionBundle.covExtDeriv, MetricBundle.extDeriv]
  abel

/-- **The covariant divergence of a one-form.** -/
theorem divergence_toForm_add (hB : P.IsConnection B) (hB' : P.IsConnection B')
    {b : FrameOneForm A} (hb : P.IsOneForm b) (p : M) :
    (quaternionBundle (I := I) g ho hA hB).divergence (toForm (I := I) g ho hA b) p +
      ∑ i, ⁅toForm (I := I) g ho hA (B' - B) p i, toForm (I := I) g ho hA b p i⁆ =
        -toSection (I := I) g ho hA (covAdjoint g B' b) p := by
  refine Eq.trans ?_ (divergence_toForm g ho hA hB' hb p)
  rw [MetricBundle.divergence, MetricBundle.divergence, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (forms_deriv_quaternionBundle g ho hA hB hB' i _ p i).symm

end Official

end FurtherProofs.InstantonKnot
