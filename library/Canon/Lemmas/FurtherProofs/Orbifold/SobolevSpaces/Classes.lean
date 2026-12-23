/-
Square integrable sections over the cylinder on a bifold as classes of sections over the charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.Cylinder

/-!
# Sections over the cylinder on a bifold as classes over the charts

A square integrable section over the cylinder on a bifold gives a section over the charts, up to
null sets, after the weight.  Smooth sections with compact support that tend to it almost everywhere
over the cylinder tend to it almost everywhere over the charts.

## Main result

* `FurtherProofs.Orbifold.Official.exists_toClass`: the class of a section.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter MeasureTheory InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (SectionClass testSections valueAt)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot (imaginary pairsIn valuesIn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} [CompactSpace M] [T2Space M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i))

private theorem components_add (a b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (y : Over A) (ν : Fin 3) :
    components g hA (a + b) y ν = components g hA a y ν + components g hA b y ν := by
  have h : y.coord ∈ (overAtlas A).domain y.index := y.coord_mem
  simp [components, InstantonKnot.Official.ofForm, InstantonKnot.Official.vectorValue, h,
    Finset.sum_add_distrib]

private theorem components_smul (c : ℝ) (a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (y : Over A)
    (ν : Fin 3) : components g hA (c • a) y ν = c • components g hA a y ν := by
  simp [components, InstantonKnot.Official.ofForm, InstantonKnot.Official.vectorValue,
    Finset.smul_sum, smul_comm c]

/-- The value in a chart of the pair of forms of a section depends linearly on the value of the
section. -/
private theorem exists_chartValue (P : BifoldBundle A) :
    ∃ C : A.Index → Coord 3 → pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] End3 × (Fin 3 → End3),
      (∀ i, ∀ x ∉ A.domain i, C i x = 0) ∧
        ∀ (y : Bifold A → pairsIn imaginary (valuesIn 3 imaginary)) i x,
          (ofSection P (fun p => (y p).1.fst) i x, ofForm g hA P (fun p => (y p).1.snd) i x) =
            C i x (y (A.chart i x)) := by
  refine ⟨fun i x => LinearMap.toContinuousLinearMap
    { toFun := fun v => (ofSection P (fun _ => v.1.fst) i x, ofForm g hA P (fun _ => v.1.snd) i x)
      map_add' := fun v w => ?_
      map_smul' := fun c v => ?_ }, fun i x hx => ?_, fun y i x => ?_⟩
  · refine Prod.ext ?_ (funext fun μ => ?_)
    · by_cases hx : x ∈ A.domain i <;> simp [ofSection, hx, mul_add, add_mul]
    · by_cases hx : x ∈ A.domain i
      · simp [ofForm, hx, components_add, mul_add, add_mul, Finset.sum_add_distrib]
      · simp [ofForm, hx]
  · refine Prod.ext ?_ (funext fun μ => ?_)
    · by_cases hx : x ∈ A.domain i <;> simp [ofSection, hx]
    · by_cases hx : x ∈ A.domain i
      · simp [ofForm, hx, components_smul, Finset.smul_sum, smul_comm c]
      · simp [ofForm, hx]
  · exact ContinuousLinearMap.ext fun v => Prod.ext (if_neg hx) (if_neg hx)
  · rfl

/-- The function of a pair at a point depends only on the components there. -/
private theorem toPair_congr {u u' : FramePair A} {p : Bifold A}
    (h : (u.1 (Over.index (lift p)) (Over.coord (lift p)),
      u.2 (Over.index (lift p)) (Over.coord (lift p))) =
        (u'.1 (Over.index (lift p)) (Over.coord (lift p)),
          u'.2 (Over.index (lift p)) (Over.coord (lift p)))) :
    toPair g hA u p = toPair g hA u' p := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (congrArg spinValue h1)
    (PiLp.ext fun j => ?_)))
  have h3 (b : FrameOneForm A) := (toForm_over g hA (overForm b) (lift p : Over A) j).trans
    (congrArg spinValue (formValue_over (overForm b) (lift p) ((overFrame g hA).frame j (lift p))))
  exact (h3 u.2).trans ((congrArg spinValue (Finset.sum_congr rfl fun μ _ =>
    congrArg (_ • ·) (congrFun h2 μ))).trans (h3 u'.2).symm)

/-- The function of the pair that a function gives. -/
private theorem toPair_ofPair (P : BifoldBundle A)
    (y : Bifold A → pairsIn imaginary (valuesIn 3 imaginary)) (p : Bifold A) :
    toPair g hA (ofSection P fun p => (y p).1.fst, ofForm g hA P fun p => (y p).1.snd) p = y p :=
  Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext
    (congrFun (toSection_ofSection P fun p => (y p).2.1) p)
    (congrFun (toForm_ofForm g hA P fun p => (y p).2.2) p)

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- **Sections over the cylinder as classes over the charts.** -/
theorem exists_toClass (ε : ℝ) :
    ∃ c : PairValues g ho hA →ₗ[ℝ] SectionClass A,
      (∀ (y : PairValues g ho hA) (v : ℝ → FramePair A), Submodule.Quotient.mk v = c y →
        y =ᵐ[(metricFrame g ho hA).cylinder.volume] weightedPair g hA ε v) ∧
      ∀ (φ : ℕ → testSections P) (y : PairValues g ho hA) (v : ℝ → FramePair A),
        (∀ᵐ q ∂(metricFrame g ho hA).cylinder.volume,
          Tendsto (fun n => weightedPair g hA ε (φ n) q) atTop (𝓝 (y q))) →
        (Submodule.Quotient.mk v = c y ↔
          ∀ i, ∀ᵐ p, Tendsto (fun n => valueAt (φ n : ℝ → FramePair A) i p) atTop
            (𝓝 (valueAt v i p))) := by
  obtain ⟨C, hC, hCy⟩ := exists_chartValue g hA P
  let S (w : ℝ × Bifold A → pairsIn imaginary (valuesIn 3 imaginary)) (t : ℝ) : FramePair A :=
    Real.exp (-(ε * t)) • (ofSection P fun p => (w (t, p)).1.fst,
      ofForm g hA P fun p => (w (t, p)).1.snd)
  have hS w i (p : ℝ × Coord 3) :
      valueAt (S w) i p = Real.exp (-(ε * p.1)) • C i p.2 (w (p.1, A.chart i p.2)) :=
    congrArg (Real.exp (-(ε * p.1)) • ·) (hCy (fun x => w (p.1, x)) i p.2)
  have key (v : ℝ → FramePair A) w : (Submodule.Quotient.mk v : SectionClass A) =
      Submodule.Quotient.mk (S w) ↔ ∀ i, ∀ᵐ p, valueAt v i p = valueAt (S w) i p :=
    (Submodule.Quotient.eq _).trans (forall_congr' fun i => eventually_congr (.of_forall fun p =>
      sub_eq_zero (a := valueAt v i p) (b := valueAt (S w) i p)))
  have hw {w w' : ℝ × Bifold A → pairsIn imaginary (valuesIn 3 imaginary)}
      (h : ∀ᵐ q ∂(metricFrame g ho hA).cylinder.volume, w q = w' q) i :
      ∀ᵐ p, valueAt (S w) i p = valueAt (S w') i p := by
    filter_upwards [ae_chart (I := I) g ho hA h i] with p hp
    rw [hS, hS]
    by_cases hx : p.2 ∈ A.domain i
    · rw [hp hx]
    · rw [hC i _ hx]
      rfl
  let c : PairValues g ho hA →ₗ[ℝ] SectionClass A :=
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
  refine ⟨c, fun y v h => ?_, fun φ y v h => ?_⟩
  · filter_upwards [ae_lift g ho hA fun i => (key v y).1 h i.1] with q hq
    have h2 := toPair_congr g hA (p := q.2) hq
    rw [weightedPair, h2, toPair_smul, toPair_ofPair, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul]
  · have h1 (n : ℕ) i (p : ℝ × Coord 3) : valueAt (φ n : ℝ → FramePair A) i p =
        Real.exp (-(ε * p.1)) •
          C i p.2 (weightedPair g hA ε (φ n) (p.1, A.chart i p.2)) := by
      obtain ⟨h2, h3⟩ := (φ n).2.1 p.1
      rw [weightedPair, map_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_smul]
      refine Eq.trans ?_ (hCy (toPair g hA ((φ n).1 p.1)) i p.2)
      exact Prod.ext (congrFun (congrFun (ofSection_toSection h2) i) p.2).symm
        (congrFun (congrFun (ofForm_toForm g hA h3) i) p.2).symm
    have h2 i : ∀ᵐ p, Tendsto (fun n => valueAt (φ n : ℝ → FramePair A) i p) atTop
        (𝓝 (valueAt (S y) i p)) := by
      filter_upwards [ae_chart (I := I) g ho hA h i] with p hp
      simp only [h1, hS]
      by_cases hx : p.2 ∈ A.domain i
      · exact (((C i p.2).continuous.tendsto _).comp (hp hx)).const_smul _
      · simp only [hC i _ hx]
        exact tendsto_const_nhds
    refine (key v y).trans (forall_congr' fun i => ⟨fun h3 => ?_, fun h3 => ?_⟩)
    · filter_upwards [h2 i, h3] with p h4 h5 using h5 ▸ h4
    · filter_upwards [h2 i, h3] with p h4 h5 using tendsto_nhds_unique h5 h4

end FurtherProofs.Orbifold.Official
