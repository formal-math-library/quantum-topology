/-
Square integrable sections over the cylinder as classes of sections over the charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces

/-!
# Sections over the cylinder as classes over the charts

A square integrable section over the cylinder gives a section over the charts, up to null sets,
after the weight.  Smooth sections with compact support that tend to it almost everywhere over the
cylinder tend to it almost everywhere over the charts.

## Main result

* `FurtherProofs.InstantonKnot.Official.exists_toClass`: the class of a section.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open GaugeAnalysis.ConvexCharts InstantonWeb.FlatModel InstantonFloer.Admissible

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [CompactSpace M]

/-- The manifold carries the Borel sets. -/
local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
local instance : BorelSpace M := ⟨rfl⟩

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The value in a chart of the pair of forms of a section depends linearly on the value of the
section. -/
private theorem exists_chartValue (P : BifoldBundle A) :
    ∃ C : A.Index → Coord 3 → pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] End3 × (Fin 3 → End3),
      (∀ i, ∀ x ∉ A.domain i, C i x = 0) ∧ ∀ (y : M → pairsIn imaginary (valuesIn 3 imaginary)) i x,
        (ofSection (I := I) g ho hA P (fun p => (y p).1.fst) i x,
          ofForm (I := I) g ho hA P (fun p => (y p).1.snd) i x) = C i x (y (A.chart i x)) := by
  refine ⟨fun i x => LinearMap.toContinuousLinearMap
    { toFun := fun v => (ofSection (I := I) g ho hA P (fun _ => v.1.fst) i x,
        ofForm (I := I) g ho hA P (fun _ => v.1.snd) i x)
      map_add' := fun v w => ?_
      map_smul' := fun c v => ?_ }, fun i x hx => ?_, fun y i x => rfl⟩
  · refine Prod.ext ?_ (funext fun μ => ?_)
    · by_cases hx : x ∈ A.domain i <;> simp [ofSection, hx]
    · by_cases hx : x ∈ A.domain i <;>
        simp [ofForm, hx, vectorValue, Finset.sum_add_distrib]
  · refine Prod.ext ?_ (funext fun μ => ?_)
    · by_cases hx : x ∈ A.domain i <;> simp [ofSection, hx]
    · by_cases hx : x ∈ A.domain i <;>
        simp [ofForm, hx, vectorValue, Finset.smul_sum, smul_comm c]
  · exact ContinuousLinearMap.ext fun v => Prod.ext (if_neg hx) (funext fun μ => if_neg hx)

/-- The function of a pair at a point depends only on the components there. -/
private theorem toPair_congr {u u' : FramePair A} {p : M}
    (h : (u.1 (baseChart (I := I) g ho hA p) (inv A (baseChart (I := I) g ho hA p) p),
      u.2 (baseChart (I := I) g ho hA p) (inv A (baseChart (I := I) g ho hA p) p)) =
        (u'.1 (baseChart (I := I) g ho hA p) (inv A (baseChart (I := I) g ho hA p) p),
          u'.2 (baseChart (I := I) g ho hA p) (inv A (baseChart (I := I) g ho hA p) p))) :
    toPair (I := I) g ho hA u p = toPair (I := I) g ho hA u' p := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (congrArg spinValue h1)
    (PiLp.ext fun j => congrArg spinValue ?_)))
  rw [formValue_apply, formValue_apply]
  exact Finset.sum_congr rfl fun μ _ => congrArg (_ • ·) (congrFun h2 μ)

/-- The function of a multiple of a pair. -/
private theorem toPair_smul (c : ℝ) (u : FramePair A) (p : M) :
    toPair (I := I) g ho hA (c • u) p = c • toPair (I := I) g ho hA u p :=
  Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext
    (congrFun (toSection_smul g ho hA c u.1) p) (congrFun (toForm_smul g ho hA c u.2) p)

/-- The function of the pair that a function gives. -/
private theorem toPair_ofPair (P : BifoldBundle A)
    (y : M → pairsIn imaginary (valuesIn 3 imaginary)) (p : M) :
    toPair (I := I) g ho hA (ofSection (I := I) g ho hA P fun p => (y p).1.fst,
      ofForm (I := I) g ho hA P fun p => (y p).1.snd) p = y p :=
  Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext
    (congrFun (toSection_ofSection g ho hA P fun p => (y p).2.1) p)
    (congrFun (toForm_ofForm g ho hA P fun p => (y p).2.2) p)

variable [I.Boundaryless]

include hB

/-- **Sections over the cylinder as classes over the charts.** -/
theorem exists_toClass (ε : ℝ) :
    ∃ c : PairValues (I := I) g ho hA →ₗ[ℝ] SectionClass A,
      (∀ (y : PairValues (I := I) g ho hA) (v : ℝ → FramePair A), Submodule.Quotient.mk v = c y →
        y =ᵐ[(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume]
          weightedPair (I := I) g ho hA ε v) ∧
      ∀ (φ : ℕ → testSections P) (y : PairValues (I := I) g ho hA) (v : ℝ → FramePair A),
        (∀ᵐ q ∂(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume,
          Tendsto (fun n => weightedPair (I := I) g ho hA ε (φ n) q) atTop (𝓝 (y q))) →
        (Submodule.Quotient.mk v = c y ↔
          ∀ i, ∀ᵐ p, Tendsto (fun n => valueAt (φ n : ℝ → FramePair A) i p) atTop
            (𝓝 (valueAt v i p))) := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨C, hC, hCy⟩ := exists_chartValue (I := I) g ho hA P
  let S (w : ℝ × M → pairsIn imaginary (valuesIn 3 imaginary)) (t : ℝ) : FramePair A :=
    Real.exp (-(ε * t)) • (ofSection (I := I) g ho hA P fun p => (w (t, p)).1.fst,
      ofForm (I := I) g ho hA P fun p => (w (t, p)).1.snd)
  have hS w i (p : ℝ × Coord 3) :
      valueAt (S w) i p = Real.exp (-(ε * p.1)) • C i p.2 (w (p.1, A.chart i p.2)) :=
    congrArg (Real.exp (-(ε * p.1)) • ·) (hCy (fun x => w (p.1, x)) i p.2)
  have key (v : ℝ → FramePair A) w : (Submodule.Quotient.mk v : SectionClass A) =
      Submodule.Quotient.mk (S w) ↔ ∀ i, ∀ᵐ p, valueAt v i p = valueAt (S w) i p :=
    (Submodule.Quotient.eq _).trans (forall_congr' fun i => eventually_congr (.of_forall fun p =>
      sub_eq_zero (a := valueAt v i p) (b := valueAt (S w) i p)))
  have hw {w w' : ℝ × M → pairsIn imaginary (valuesIn 3 imaginary)}
      (h : ∀ᵐ q ∂(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume, w q = w' q) i :
      ∀ᵐ p, valueAt (S w) i p = valueAt (S w') i p := by
    filter_upwards [ae_chart g ho hA h i] with p hp
    rw [hS, hS]
    by_cases hx : p.2 ∈ A.domain i
    · rw [hp hx]
    · rw [hC i _ hx]
      rfl
  let c : PairValues (I := I) g ho hA →ₗ[ℝ] SectionClass A :=
    { toFun := fun y => Submodule.Quotient.mk (S y)
      map_add' := fun y z => by
        refine ((key (S y + S z) _).2 fun i => ?_).symm
        filter_upwards [hw (Lp.coeFn_add y z) i] with p hp
        have h : valueAt (S y + S z) i p = valueAt (S y) i p + valueAt (S z) i p := rfl
        rw [hp, h, hS, hS, hS, Pi.add_apply, map_add, smul_add]
      map_smul' := fun a y => by
        refine ((key (a • S y) _).2 fun i => ?_).symm
        filter_upwards [hw (Lp.coeFn_smul a y) i] with p hp
        have h : valueAt (a • S y) i p = a • valueAt (S y) i p := rfl
        rw [hp, h, hS, hS, Pi.smul_apply, map_smul, smul_comm] }
  have : Countable (charts A) := (exists_countable_cover A).choose_spec.1.to_subtype
  refine ⟨c, fun y v h => ?_, fun φ y v h => ?_⟩
  · have h1 := (ae_all_iff (ι := charts A)).2 fun i =>
      ae_of_chart (I := I) g ho hA ((key v y).1 h i.1) i.1
    filter_upwards [h1] with q hq
    have h2 := toPair_congr (I := I) g ho hA (p := q.2)
      (hq ((frameCover (I := I) g ho hA).first q.2) (mem_baseChart g ho hA q.2))
    rw [weightedPair, h2, toPair_smul, toPair_ofPair, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul]
  · have h1 (n : ℕ) i (p : ℝ × Coord 3) : valueAt (φ n : ℝ → FramePair A) i p =
        Real.exp (-(ε * p.1)) •
          C i p.2 (weightedPair (I := I) g ho hA ε (φ n) (p.1, A.chart i p.2)) := by
      obtain ⟨h2, h3⟩ := (φ n).2.1 p.1
      rw [weightedPair, map_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_smul]
      refine Eq.trans ?_ (hCy (toPair (I := I) g ho hA ((φ n).1 p.1)) i p.2)
      exact Prod.ext (congrFun (congrFun (ofSection_toSection g ho hA h2) i) p.2).symm
        (congrFun (congrFun (ofForm_toForm g ho hA hB h3) i) p.2).symm
    have h2 i : ∀ᵐ p, Tendsto (fun n => valueAt (φ n : ℝ → FramePair A) i p) atTop
        (𝓝 (valueAt (S y) i p)) := by
      filter_upwards [ae_chart g ho hA h i] with p hp
      simp only [h1, hS]
      by_cases hx : p.2 ∈ A.domain i
      · exact (((C i p.2).continuous.tendsto _).comp (hp hx)).const_smul _
      · simp only [hC i _ hx]
        exact tendsto_const_nhds
    refine (key v y).trans (forall_congr' fun i => ⟨fun h3 => ?_, fun h3 => ?_⟩)
    · filter_upwards [h2 i, h3] with p h4 h5 using h5 ▸ h4
    · filter_upwards [h2 i, h3] with p h4 h5 using tendsto_nhds_unique h5 h4

end FurtherProofs.InstantonKnot.Official
