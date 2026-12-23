/-
Sections and one-forms of a bifold bundle as functions with values in the quaternions.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.Stabiliser
import Canon.Lemmas.GaugeAnalysis.WebConnection
import Canon.Lemmas.GaugeAnalysis.WebSpinHolonomy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle

/-!
# Forms with values in the adjoint bundle

A section of the adjoint bundle of a bifold bundle, given by its components in all charts, is a
smooth section with imaginary values of the quaternion bundle, and every such section comes from
one.  A one-form is given in the same way by its values on the vectors of the frame.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.chartTurn`: the identification of the fibre with that of
  a chart.
* `FurtherProofs.InstantonKnot.Official.toSection`,
  `FurtherProofs.InstantonKnot.Official.ofSection`: a section as a function, and back.
* `FurtherProofs.InstantonKnot.Official.toForm`,
  `FurtherProofs.InstantonKnot.Official.ofForm`: a one-form as a function, and back.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (P : BifoldBundle A)

/-- The chart in which the fibre at a point is read. -/
def baseChart (p : M) : A.Index := ((frameCover (I := I) g ho hA).first p).1

theorem mem_baseChart (p : M) :
    p ∈ A.chart (baseChart (I := I) g ho hA p) '' A.domain (baseChart (I := I) g ho hA p) :=
  (frameCover (I := I) g ho hA).mem_source_first p

/-- The identification of the fibre at a point with that of a chart. -/
def chartTurn (i : A.Index) (p : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  quaternionTurn (change (I := I) P hA i (baseChart (I := I) g ho hA p) p)

variable {P} {B : FrameOneForm A} {i j : A.Index} {p : M}

/-- The identifications with two charts differ by the change of frames. -/
theorem quaternionTurn_chartTurn (hi : p ∈ A.chart i '' A.domain i)
    (hj : p ∈ A.chart j '' A.domain j) (q : ℍ[ℝ]) :
    quaternionTurn (change (I := I) P hA i j p) (chartTurn (I := I) g ho hA P j p q) =
      chartTurn (I := I) g ho hA P i p q := by
  have hb := mem_baseChart (I := I) g ho hA p
  rw [chartTurn, ← quaternionTurn_mul_apply (isRotation_change P hA hi hj)
    (isRotation_change P hA hj hb)]
  exact congrArg (fun h => quaternionTurn h q) (cocycle_mul (ρ := wholeSection (hA i))
    (σ := wholeSection (hA j)) (θ := wholeSection (hA (baseChart (I := I) g ho hA p))) hi hj hb)

/-- In the gauge of a chart of the cover the fibre is that of the chart. -/
theorem turn_eq_chartTurn (hB : P.IsConnection B) {k : (frameCover (I := I) g ho hA).Index}
    (hk : p ∈ A.chart k.1 '' A.domain k.1) (q : ℍ[ℝ]) :
    (quaternionBundle g ho hA hB).turn k p q = chartTurn (I := I) g ho hA P k.1 p q :=
  congrArg (fun e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => e q) ((bundleCover g ho hA hB).turn_of_mem hk)

/-- A section of the adjoint bundle as a function. -/
def toSection (γ : FrameZeroForm A) (p : M) : ℍ[ℝ] :=
  spinValue (γ (baseChart (I := I) g ho hA p) (inv A (baseChart (I := I) g ho hA p) p))

theorem re_toSection (γ : FrameZeroForm A) (p : M) : (toSection (I := I) g ho hA γ p).re = 0 :=
  spin_re _

omit [LindelofSpace M] in
/-- Two charts about a point are related by a change of charts. -/
theorem isLift_wholeSection (hA : ∀ i, Convex ℝ (A.domain i)) (hi : p ∈ A.chart i '' A.domain i)
    (hj : p ∈ A.chart j '' A.domain j) :
    ∃ U ψ, A.IsLift j i U ψ ∧ inv A j p ∈ U ∧ ψ = chartChange (wholeSection (I := I) (hA i)) j ∧
      ψ (inv A j p) = inv A i p :=
  ⟨_, _, isLift_chartChange (wholeSection (I := I) (hA i)) j, ⟨(inv_spec hj).1,
    show A.chart j (inv A j p) ∈ _ by rw [(inv_spec hj).2]; exact hi⟩, rfl,
    congrArg (inv A i) (inv_spec hj).2⟩

omit [LindelofSpace M] in
/-- The automorphism over a rotation carries the quaternion of a skew map to that of the conjugate
map. -/
theorem quaternionTurn_spinValue_of_mul {h a b : End3} (hh : IsRotation h) (ha : star a = -a)
    (e : b * h = h * a) : quaternionTurn h (spinValue a) = spinValue b := by
  obtain ⟨q, hq⟩ := exists_lifts hh
  rw [quaternionTurn_of_lifts hh hq, ← spinValue_conj hq ha, ← e, mul_assoc, (lifts_star hq).2,
    mul_one]

omit [LindelofSpace M] in
/-- The change of frames carries the components of a section to each other. -/
theorem quaternionTurn_spinValue {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    (hi : p ∈ A.chart i '' A.domain i) (hj : p ∈ A.chart j '' A.domain j) :
    quaternionTurn (change (I := I) P hA i j p) (spinValue (γ j (inv A j p))) =
      spinValue (γ i (inv A i p)) := by
  obtain ⟨U, ψ, hl, hU, -, hψ⟩ := isLift_wholeSection (I := I) hA hi hj
  refine quaternionTurn_spinValue_of_mul (isRotation_change P hA hi hj) (hγ.2.2.1 _ _) ?_
  have h := hγ.2.2.2 j i U ψ hl _ hU (isFree_of_mem_domain (inv_spec hj).1)
  rwa [hψ] at h

/-- A section in a chart. -/
theorem chartTurn_toSection {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    (hi : p ∈ A.chart i '' A.domain i) :
    chartTurn (I := I) g ho hA P i p (toSection (I := I) g ho hA γ p) =
      spinValue (γ i (inv A i p)) :=
  quaternionTurn_spinValue hA hγ hi (mem_baseChart g ho hA p)

/-- **A section of the adjoint bundle is a smooth section.** -/
theorem isSmooth_toSection (hB : P.IsConnection B) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) :
    (quaternionBundle g ho hA hB).IsSmooth (toSection (I := I) g ho hA γ) := fun k x hx => by
  have hs := (wholeSection (I := I) (hA k.1)).contMDiffOn_toFun.contMDiffAt
    ((wholeSection (hA k.1)).isOpen_baseSet.mem_nhds hx)
  have hd := (A.isOpen_domain k.1).mem_nhds (inv_spec hx).1
  refine ((spinCLM.contMDiff.contMDiffAt.comp x (((hγ.1 k.1).contDiffAt hd).contMDiffAt.comp x
    hs)).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(wholeSection (I := I) (hA k.1)).isOpen_baseSet.mem_nhds hx] with y hy
  exact (turn_eq_chartTurn g ho hA hB hy _).trans (chartTurn_toSection g ho hA hγ hy)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [LindelofSpace M] in
/-- The skew map of a turned quaternion. -/
theorem skewOf_quaternionTurn {h : End3} (hh : IsRotation h) (q : ℍ[ℝ]) :
    skewOf (quaternionTurn h q) * h = h * skewOf q := by
  obtain ⟨u, hu⟩ := exists_lifts hh
  rw [quaternionTurn_of_lifts hh hu, skewOf_conj hu]

/-- A skew map is that of its quaternion. -/
theorem skewOf_spinValue {a : End3} (ha : star a = -a) : skewOf (spinValue a) = a :=
  ContinuousLinearMap.ext fun v => imQuaternion_injective <|
    (imQuaternion_skewOf _ _).trans (spin_commutator ha v).symm

omit [LindelofSpace M] in
/-- The change of frames between two charts at a point of one. -/
theorem change_chart (P : BifoldBundle A) (hA : ∀ i, Convex ℝ (A.domain i)) {r s : Coord n}
    (hr : r ∈ A.domain i) (hs : s ∈ A.domain j) (e : A.chart j s = A.chart i r) :
    change (I := I) P hA j i (A.chart i r) = P.transition i j r s := by
  show P.transition i j (inv A i (A.chart i r)) (inv A j (A.chart i r)) = _
  rw [inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hr, ← e,
    inv_chart (injOn_chart (hA j) fun x hx => isFree_of_mem_domain hx) hs]

/-- A smooth section in a chart. -/
theorem contDiffAt_skewOf (hB : P.IsConnection B) {f : M → ℍ[ℝ]} {x : Coord n}
    (hx : x ∈ A.domain i) {k : (frameCover (I := I) g ho hA).Index}
    (hk : A.chart i x ∈ A.chart k.1 '' A.domain k.1)
    (hf : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ ((quaternionBundle g ho hA hB).read k f) (A.chart i x)) :
    ContDiffAt ℝ ∞
      (fun y => skewOf (chartTurn (I := I) g ho hA P i (A.chart i y) (f (A.chart i y)))) x := by
  have hc := A.contMDiffAt_chart i x hx (isFree_of_mem_domain hx)
  have h1 := (contMDiffAt_change P hA ⟨x, hx, rfl⟩ hk).comp x hc
  have h2 := skewOf.contMDiff.contMDiffAt.comp x (hf.comp x hc)
  have h3 := (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contMDiff.contMDiffAt.comp x h1
  refine (h1.clm_comp (h2.clm_comp h3)).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(A.isOpen_domain i).mem_nhds hx, hc.continuousAt.preimage_mem_nhds
    ((A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hk)] with y hy hyk
  have hq := isRotation_change (I := I) P hA ⟨y, hy, rfl⟩ hyk
  have e := skewOf_quaternionTurn hq ((quaternionBundle g ho hA hB).read k f (A.chart i y))
  show _ = change P hA i k.1 (A.chart i y) *
    (skewOf ((quaternionBundle g ho hA hB).read k f (A.chart i y)) *
      star (change P hA i k.1 (A.chart i y)))
  rw [← mul_assoc, ← e, mul_assoc, FrameHolonomy.mul_star_of_isRotation hq, mul_one,
    ← quaternionTurn_chartTurn g ho hA ⟨y, hy, rfl⟩ hyk, ← turn_eq_chartTurn g ho hA hB hyk]
  rfl

open scoped Classical in
/-- A function as a section of the adjoint bundle. -/
def ofSection (P : BifoldBundle A) (f : M → ℍ[ℝ]) : FrameZeroForm A := fun i x =>
  if x ∈ A.domain i then
    skewOf (chartTurn (I := I) g ho hA P i (A.chart i x) (f (A.chart i x))) else 0

/-- **A smooth section is a section of the adjoint bundle.** -/
theorem isZeroForm_ofSection (hB : P.IsConnection B) {f : M → ℍ[ℝ]}
    (hf : (quaternionBundle (I := I) g ho hA hB).IsSmooth f) :
    P.IsZeroForm (ofSection (I := I) g ho hA P f) := by
  refine ⟨fun i x hx => ?_, fun i x hx => if_neg hx, fun i x => ?_,
    fun i j U ψ hl r hr _ => ?_⟩
  · have hk := mem_baseChart (I := I) g ho hA (A.chart i x)
    refine ((contDiffAt_skewOf g ho hA hB hx hk ((hf _).contMDiffAt
      ((A.isOpen_image _ _ (A.isOpen_domain _) Subset.rfl).mem_nhds hk))).congr_of_eventuallyEq
        ?_).contDiffWithinAt
    filter_upwards [(A.isOpen_domain i).mem_nhds hx] with y hy using if_pos hy
  · unfold ofSection
    split_ifs
    · exact star_skewOf _
    · exact (map_zero (starL' ℝ : End3 ≃L[ℝ] End3)).trans neg_zero.symm
  · have hs := hl.2.2.1 hr
    have hri := hl.2.1 hr
    have e := hl.2.2.2.2 r hr
    have hp : A.chart i r ∈ A.chart j '' A.domain j := ⟨_, hs, e⟩
    have hp' : A.chart i r ∈ A.chart i '' A.domain i := ⟨r, hri, rfl⟩
    rw [ofSection, if_pos hs, ofSection, if_pos hri, e, ← change_chart P hA hri hs e,
      ← quaternionTurn_chartTurn g ho hA hp hp']
    exact skewOf_quaternionTurn (isRotation_change P hA hp hp') _

/-- The identification with the chart in which the fibre is read. -/
theorem chartTurn_baseChart (P : BifoldBundle A) (p : M) (q : ℍ[ℝ]) :
    chartTurn (I := I) g ho hA P (baseChart (I := I) g ho hA p) p q = q :=
  (chartTurn g ho hA P (baseChart g ho hA p) p).injective <|
    quaternionTurn_chartTurn g ho hA (mem_baseChart g ho hA p) (mem_baseChart g ho hA p) q

/-- A function with imaginary values is the section that it gives. -/
theorem toSection_ofSection (P : BifoldBundle A) {f : M → ℍ[ℝ]} (hf : ∀ p, (f p).re = 0) :
    toSection (I := I) g ho hA (ofSection (I := I) g ho hA P f) = f := by
  funext p
  have hp := inv_spec (mem_baseChart (I := I) g ho hA p)
  rw [toSection, ofSection, if_pos hp.1, hp.2, chartTurn_baseChart, spinValue_skewOf,
    imQuaternion_vecPart (hf p)]

/-- A section of the adjoint bundle is determined by its function. -/
theorem ofSection_toSection {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) :
    ofSection (I := I) g ho hA P (toSection (I := I) g ho hA γ) = γ := by
  funext i x
  unfold ofSection
  split_ifs with hx
  · rw [chartTurn_toSection g ho hA hγ ⟨x, hx, rfl⟩, skewOf_spinValue (hγ.2.2.1 i _),
      inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx]
  · exact (hγ.2.1 i x hx).symm

/-- A one-form with values in the adjoint bundle as a function: its values on the frame. -/
def toForm (b : FrameOneForm A) (p : M) : PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  WithLp.toLp 2 fun j => spinValue (formValue b (baseChart (I := I) g ho hA p) p
    ((frameCover (I := I) g ho hA).toMetricFrame.frame j p))

omit [LindelofSpace M] in
/-- The change of frames carries the values of a one-form to each other. -/
theorem quaternionTurn_formValue (hB : P.IsConnection B) {b : FrameOneForm A} (hb : P.IsOneForm b)
    (hi : p ∈ A.chart i '' A.domain i) (hj : p ∈ A.chart j '' A.domain j) (v : TangentSpace I p) :
    quaternionTurn (change (I := I) P hA i j p) (spinValue (formValue b j p v)) =
      spinValue (formValue b i p v) := by
  refine quaternionTurn_spinValue_of_mul (isRotation_change P hA hi hj)
    (star_formValue hb.2.2.1 j p v) ?_
  let e : Unit → (x : M) → TangentSpace I x := fun _ _ => (v : E)
  have h1 := change_mul_formValue hB hA hj hi e ()
  have h2 := change_mul_formValue (isConnection_add hB hb) hA hj hi e ()
  have h3 (i : A.Index) : formValue (B + b) i p v = formValue B i p v + formValue b i p v := by
    simp only [formValue_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  change _ * formValue (B + b) j p v = _ + formValue (B + b) i p v * _ at h2
  change _ * formValue B j p v = _ + formValue B i p v * _ at h1
  rw [h3, h3, mul_add, add_mul, h1, add_assoc, add_right_inj, add_right_inj] at h2
  exact h2.symm

/-- A one-form in a chart. -/
theorem chartTurn_toForm (hB : P.IsConnection B) {b : FrameOneForm A} (hb : P.IsOneForm b)
    (hi : p ∈ A.chart i '' A.domain i) (j : Fin n) :
    chartTurn (I := I) g ho hA P i p (toForm (I := I) g ho hA b p j) = spinValue
      (formValue b i p ((frameCover (I := I) g ho hA).toMetricFrame.frame j p)) :=
  quaternionTurn_formValue hA hB hb hi (mem_baseChart g ho hA p) _

/-- A one-form in a gauge: its values on the frame of the chart. -/
theorem read_toForm (hB : P.IsConnection B) {b : FrameOneForm A} (hb : P.IsOneForm b)
    {k : (frameCover (I := I) g ho hA).Index} (hk : p ∈ A.chart k.1 '' A.domain k.1) (i : Fin n) :
    (quaternionBundle g ho hA hB).forms.read k (toForm (I := I) g ho hA b) p i =
      spinValue (∑ μ, column g k.1 i (inv A k.1 p) μ • b k.1 (inv A k.1 p) μ) := by
  have h1 (j : Fin n) := (turn_eq_chartTurn g ho hA hB hk _).trans
    (chartTurn_toForm (I := I) g ho hA hB hb hk j)
  have h2 := (frameCover (I := I) g ho hA).frame_eq_sum hk i
  have h3 : (frameCover (I := I) g ho hA).frame k i p = chartFrame g k.1 i p := rfl
  have h4 := formValue_apply b k.1 p (chartFrame (I := I) g k.1 i p)
  rw [coordinates_chartFrame g (hA k.1) hk, ← h3, h2, map_sum] at h4
  rw [← h4]
  have h5 := MetricBundle.forms_turn_apply (quaternionBundle g ho hA hB).toMetricBundle k p
    (toForm g ho hA b p) i
  refine h5.trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    (map_sum spinCLM _ Finset.univ).symm)
  rw [map_smul, map_smul]
  exact congrArg ((frameCover (I := I) g ho hA).toMetricFrame.turn k p i j • ·) (h1 j)

/-- **A one-form with values in the adjoint bundle is a smooth section.** -/
theorem isSmooth_toForm (hB : P.IsConnection B) {b : FrameOneForm A} (hb : P.IsOneForm b) :
    (quaternionBundle g ho hA hB).forms.IsSmooth (toForm (I := I) g ho hA b) := fun k x hx => by
  have hs := (wholeSection (I := I) (hA k.1)).contMDiffOn_toFun.contMDiffAt
    ((wholeSection (hA k.1)).isOpen_baseSet.mem_nhds hx)
  have hd := (A.isOpen_domain k.1).mem_nhds (inv_spec hx).1
  have h : ContDiffAt ℝ ∞ (fun y => WithLp.toLp 2 fun i =>
      spinCLM (∑ μ, column g k.1 i y μ • b k.1 y μ)) (inv A k.1 x) :=
    (PiLp.contDiff_toLp (n := ∞)).contDiffAt.comp _ (contDiffAt_pi.2 fun i =>
      spinCLM.contDiff.contDiffAt.comp _ (ContDiffAt.sum fun μ _ => ((contDiffAt_euclidean.1
        ((contDiffOn_column g k.1 i).contDiffAt hd) μ).smul ((hb.1 k.1 μ).contDiffAt hd))))
  refine ((h.contMDiffAt.comp x hs).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(wholeSection (I := I) (hA k.1)).isOpen_baseSet.mem_nhds hx] with y hy
  exact PiLp.ext fun i => read_toForm g ho hA hB hb hy i

/-- The value of a one-form on a tangent vector. -/
def vectorValue (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : M) : TangentSpace I p →ₗ[ℝ] ℍ[ℝ] :=
  ∑ j, (((frameCover (I := I) g ho hA).isLocalFrameOn
    ((frameCover (I := I) g ho hA).first p)).coeff j p).smulRight (a j)

/-- The value on a vector of the frame is a component. -/
theorem vectorValue_frame (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : M) (j : Fin n) :
    vectorValue (I := I) g ho hA a p ((frameCover (I := I) g ho hA).toMetricFrame.frame j p) =
      a j := by
  have h (m : Fin n) := ((frameCover (I := I) g ho hA).isLocalFrameOn
    ((frameCover (I := I) g ho hA).first p)).coeff_self
      ((frameCover (I := I) g ho hA).mem_source_first p) m j
  rw [vectorValue, LinearMap.sum_apply]
  refine (Finset.sum_congr rfl fun m _ => congrArg (· • a m) (h m)).trans ?_
  simp

/-- The value on a tangent vector in a gauge. -/
theorem turn_vectorValue (hB : P.IsConnection B) (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    {k : (frameCover (I := I) g ho hA).Index} (hk : p ∈ A.chart k.1 '' A.domain k.1)
    (v : TangentSpace I p) :
    (quaternionBundle g ho hA hB).turn k p (vectorValue (I := I) g ho hA (a p) p v) =
      ∑ j, ((frameCover (I := I) g ho hA).isLocalFrameOn k).coeff j p v •
        (quaternionBundle g ho hA hB).forms.read k a p j := by
  have hv := ((frameCover (I := I) g ho hA).isLocalFrameOn k).coeff_sum_eq
    (fun _ => (v : E)) hk
  have h (j : Fin n) : (quaternionBundle g ho hA hB).turn k p (vectorValue (I := I) g ho hA (a p) p
      ((frameCover (I := I) g ho hA).frame k j p)) =
        (quaternionBundle g ho hA hB).forms.read k a p j := by
    rw [(frameCover (I := I) g ho hA).frame_eq_sum hk j, map_sum, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_)
      (MetricBundle.forms_turn_apply (quaternionBundle g ho hA hB).toMetricBundle k p (a p) j).symm
    rw [map_smul, map_smul]
    exact congrArg (fun q => (frameCover (I := I) g ho hA).turn k p j m •
      (quaternionBundle g ho hA hB).turn k p q) (vectorValue_frame g ho hA (a p) p m)
  conv_lhs => rw [show v = _ from hv]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, h]

omit [LindelofSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
variable (A) in
/-- The vector fields of the coordinates of a chart. -/
def coordField (i : A.Index) (μ : Fin n) (p : M) : TangentSpace I p :=
  (coordinates A i p).inverse (EuclideanSpace.single μ 1)

omit [LindelofSpace M] in
/-- The coordinates of the vector fields of the coordinates. -/
theorem coordinates_coordField (hA : ∀ i, Convex ℝ (A.domain i)) (hi : p ∈ A.chart i '' A.domain i)
    (μ : Fin n) : coordinates A i p (coordField (I := I) A i μ p) = EuclideanSpace.single μ 1 := by
  obtain ⟨L, hL, -⟩ := exists_equiv_coordinates (I := I) (hA i) hi
  rw [coordField, ← hL, show (L : TangentSpace I p →L[ℝ] Coord n).inverse = L.symm from
    ContinuousLinearMap.inverse_equiv L]
  exact L.apply_symm_apply _

omit [LindelofSpace M] in
/-- A tangent vector is the sum of the coordinate vectors with its coordinates. -/
theorem sum_coordField (hA : ∀ i, Convex ℝ (A.domain i)) (hi : p ∈ A.chart i '' A.domain i)
    (v : TangentSpace I p) :
    ∑ μ, coordinates A i p v μ • coordField (I := I) A i μ p = v := by
  obtain ⟨L, hL, -⟩ := exists_equiv_coordinates (I := I) (hA i) hi
  refine L.injective ?_
  have h : ∀ μ, L (coordField A i μ p) = EuclideanSpace.single μ 1 := fun μ =>
    (congrArg (fun f : TangentSpace I p →L[ℝ] Coord n => f _) hL).trans
      (coordinates_coordField hA hi μ)
  rw [map_sum]
  simp only [map_smul, h]
  refine Eq.trans ?_ (congrArg (fun f : TangentSpace I p →L[ℝ] Coord n => f v) hL).symm
  ext ν
  simp [Pi.single_apply]

omit [LindelofSpace M] in
/-- The vector fields of the coordinates are smooth. -/
theorem contMDiffAt_coordField (hA : ∀ i, Convex ℝ (A.domain i))
    (hi : p ∈ A.chart i '' A.domain i) (μ : Fin n) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, coordField (I := I) A i μ x⟩ : TangentBundle I M)) p := by
  obtain ⟨L, hL, -⟩ := exists_equiv_coordinates (I := I) (hA i) hi
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact ContMDiffAt.mpullback_vectorField_preimage (I := I) (I' := 𝓘(ℝ, Coord n)) (n := ∞)
    (m := ∞) (f := inv A i) (x₀ := p) (V := fun _ => EuclideanSpace.single μ 1)
    (contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const)
    ((wholeSection (hA i)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA i)).isOpen_baseSet.mem_nhds hi)) ⟨L, hL⟩ (by simp)

omit [LindelofSpace M] in
/-- A change of charts carries the vector fields of the coordinates to each other. -/
theorem coordField_eq_sum (hA : ∀ i, Convex ℝ (A.domain i)) {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (hl : A.IsLift i j U ψ) {r : Coord n} (hr : r ∈ U) (μ : Fin n) :
    coordField (I := I) A i μ (A.chart i r) =
      ∑ ν, jacobian ψ r ν μ • coordField (I := I) A j ν (A.chart i r) := by
  have hri := hl.2.1 hr
  have hinv (j : A.Index) := injOn_chart (hA j) fun x hx => isFree_of_mem_domain hx
  have hi : A.chart i r ∈ A.chart i '' A.domain i := ⟨r, hri, rfl⟩
  have hj : A.chart i r ∈ A.chart j '' A.domain j := ⟨_, hl.2.2.1 hr, hl.2.2.2.2 r hr⟩
  obtain ⟨L, hL, -⟩ := exists_equiv_coordinates (I := I) (hA j) hj
  have hψ : chartChange (wholeSection (I := I) (hA j)) i =ᶠ[𝓝 r] ψ :=
    eventually_of_mem (hl.1.mem_nhds hr) fun s hs => by
      rw [← inv_chart (hinv j) (hl.2.2.1 hs), hl.2.2.2.2 s hs]
      rfl
  have h := coordinates_apply (I := I) (hA i) (hA j) hi hj (coordField A i μ (A.chart i r))
  rw [coordinates_coordField hA hi, inv_chart (hinv i) hri, hψ.fderiv_eq] at h
  refine L.injective ?_
  have hLv (v : TangentSpace I (A.chart i r)) : L v = coordinates A j (A.chart i r) v :=
    congrArg (fun f : TangentSpace I (A.chart i r) →L[ℝ] Coord n => f v) hL
  rw [hLv, h, map_sum]
  simp only [map_smul, hLv, coordinates_coordField hA hj]
  ext ν
  simp [Pi.single_apply, jacobian]

open scoped Classical in
/-- A function as a one-form with values in the adjoint bundle. -/
def ofForm (P : BifoldBundle A) (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : FrameOneForm A :=
  fun i x μ => if x ∈ A.domain i then skewOf (chartTurn (I := I) g ho hA P i (A.chart i x)
    (vectorValue (I := I) g ho hA (a (A.chart i x)) (A.chart i x)
      (coordField A i μ (A.chart i x)))) else 0

theorem isOneForm_ofForm (hB : P.IsConnection B) {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : (quaternionBundle (I := I) g ho hA hB).forms.IsSmooth a) :
    P.IsOneForm (ofForm (I := I) g ho hA P a) := by
  refine ⟨fun i μ x hx => ?_, fun i x hx => funext fun μ => if_neg hx, fun i x μ => ?_,
    fun i j U ψ hl r hr _ μ => ?_⟩
  · have hk := mem_baseChart (I := I) g ho hA (A.chart i x)
    set k := (frameCover (I := I) g ho hA).first (A.chart i x)
    have hks := (A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hk
    have h (j : Fin n) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q =>
        ((frameCover (I := I) g ho hA).isLocalFrameOn k).coeff j q (coordField A i μ q) •
          (quaternionBundle g ho hA hB).forms.read k a q j) (A.chart i x) :=
      (contMDiffAt_coeff ((frameCover (I := I) g ho hA).isLocalFrameOn k)
        (A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl) hk
          (contMDiffAt_coordField hA ⟨x, hx, rfl⟩ μ) j).smul
        ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) j : _ →L[ℝ] ℍ[ℝ]).contMDiff.contMDiffAt.comp _
          ((ha k).contMDiffAt hks))
    have hs := (contMDiffAt_finsetSum fun j (_ : j ∈ Finset.univ) => h j).congr_of_eventuallyEq
      (f₁ := (quaternionBundle g ho hA hB).read k fun q =>
        vectorValue g ho hA (a q) q (coordField A i μ q)) (by
      filter_upwards [hks] with q hq using turn_vectorValue g ho hA hB a hq _)
    refine ((contDiffAt_skewOf g ho hA hB hx hk hs).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(A.isOpen_domain i).mem_nhds hx] with y hy using if_pos hy
  · unfold ofForm
    split_ifs
    · exact star_skewOf _
    · exact (map_zero (starL' ℝ : End3 ≃L[ℝ] End3)).trans neg_zero.symm
  · have hs := hl.2.2.1 hr
    have hri := hl.2.1 hr
    have e := hl.2.2.2.2 r hr
    have hp : A.chart i r ∈ A.chart j '' A.domain j := ⟨_, hs, e⟩
    have hp' : A.chart i r ∈ A.chart i '' A.domain i := ⟨r, hri, rfl⟩
    have h (ν : Fin n) : ofForm g ho hA P a j (ψ r) ν = skewOf (chartTurn (I := I) g ho hA P j
        (A.chart i r) (vectorValue (I := I) g ho hA (a (A.chart i r)) (A.chart i r)
          (coordField A j ν (A.chart i r)))) := by
      rw [ofForm, if_pos hs, e]
    simp only [h, ← map_smul, ← map_sum]
    rw [← coordField_eq_sum hA hl hr, ofForm, if_pos hri, ← change_chart P hA hri hs e,
      ← quaternionTurn_chartTurn g ho hA hp hp']
    exact skewOf_quaternionTurn (isRotation_change P hA hp hp') _

/-- The one-form of a function on a tangent vector. -/
theorem formValue_ofForm (P : BifoldBundle A) (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (hi : p ∈ A.chart i '' A.domain i) (v : TangentSpace I p) :
    formValue (ofForm (I := I) g ho hA P a) i p v = skewOf
      (chartTurn (I := I) g ho hA P i p (vectorValue (I := I) g ho hA (a p) p v)) := by
  have hp := inv_spec hi
  rw [formValue_apply]
  conv_rhs => rw [← sum_coordField hA hi v]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [ofForm, if_pos hp.1, hp.2]

/-- The value of the function of a one-form on a tangent vector, in a chart. -/
theorem chartTurn_vectorValue (hB : P.IsConnection B) {b : FrameOneForm A} (hb : P.IsOneForm b)
    (hi : p ∈ A.chart i '' A.domain i) (v : TangentSpace I p) :
    chartTurn (I := I) g ho hA P i p (vectorValue (I := I) g ho hA (toForm (I := I) g ho hA b p)
      p v) = spinValue (formValue b i p v) := by
  have hv := ((frameCover (I := I) g ho hA).isLocalFrameOn
    ((frameCover (I := I) g ho hA).first p)).coeff_sum_eq (fun _ => (v : E))
      ((frameCover (I := I) g ho hA).mem_source_first p)
  conv_rhs => rw [show v = _ from hv]
  refine Eq.trans ?_ ((congrArg spinCLM (map_sum _ _ _)).trans (map_sum spinCLM _ Finset.univ)).symm
  rw [vectorValue, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, spinCLM_apply]
  exact ((chartTurn (I := I) g ho hA P i p).map_smul _ _).trans
    (congrArg _ (chartTurn_toForm g ho hA hB hb hi j))

/-- A function with imaginary values is that of its one-form. -/
theorem toForm_ofForm (P : BifoldBundle A) {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : ∀ p j, (a p j).re = 0) :
    toForm (I := I) g ho hA (ofForm (I := I) g ho hA P a) = a := by
  funext p
  ext1 j
  show spinValue _ = _
  rw [formValue_ofForm g ho hA P a (mem_baseChart g ho hA p), chartTurn_baseChart,
    vectorValue_frame, spinValue_skewOf, imQuaternion_vecPart (ha p j)]

/-- A one-form is determined by its function. -/
theorem ofForm_toForm (hB : P.IsConnection B) {b : FrameOneForm A} (hb : P.IsOneForm b) :
    ofForm (I := I) g ho hA P (toForm (I := I) g ho hA b) = b := by
  funext i x μ
  unfold ofForm
  split_ifs with hx
  · have hi : A.chart i x ∈ A.chart i '' A.domain i := ⟨x, hx, rfl⟩
    rw [chartTurn_vectorValue g ho hA hB hb hi, skewOf_spinValue (star_formValue hb.2.2.1 i _ _),
      formValue_apply, coordinates_coordField hA hi,
      inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx]
    refine (Finset.sum_eq_single μ (fun ν _ hν => ?_)
      fun h => (h (Finset.mem_univ _)).elim).trans ?_
    · rw [show (EuclideanSpace.single μ (1 : ℝ) : Coord n) ν = 0 by simp [hν]]
      exact zero_smul ℝ (b i x ν)
    · rw [show (EuclideanSpace.single μ (1 : ℝ) : Coord n) μ = 1 by simp]
      exact one_smul ℝ (b i x μ)
  · rw [hb.2.1 i x hx, Pi.zero_apply]

end FurtherProofs.InstantonKnot.Official
