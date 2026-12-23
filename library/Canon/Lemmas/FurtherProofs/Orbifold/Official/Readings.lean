/-
Sections and one-forms of a bifold bundle in the gauges of its bundle of quaternion algebras.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Readings
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Forms

/-!
# Forms of a bifold bundle in gauges

A section of the adjoint bundle of a bifold bundle is given by its components in the charts of the
bifold, and it is a section of the bundle of quaternion algebras, which is read in gauges.  Near
each point, also at the singular points, the reading is a smooth linear image of the components, and
the components are a smooth linear image of the reading.  The same holds for one-forms.

## Main results

* `FurtherProofs.Orbifold.Official.exists_read_toSection`,
  `FurtherProofs.Orbifold.Official.exists_read_toForm`: the readings from the components.
* `FurtherProofs.Orbifold.Official.exists_ofSection_eq`,
  `FurtherProofs.Orbifold.Official.exists_ofForm_index_eq`,
  `FurtherProofs.Orbifold.Official.exists_ofForm_eq`: the components from the readings.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis FarTopology.Excision.ParallelFrame
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (chartTurn chartTurn_vectorValue column
  contDiffOn_column contMDiffAt_coordField coordField coordinates_coordField formValue
  formValue_apply frameCover quaternionTurn quaternionTurn_eq quaternionTurn_mul
  re_add_imQuaternion_vecPart read_toForm skewOf_spinValue turn_eq_chartTurn turn_vectorValue
  vectorValue)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A} (hB : P.IsConnection B)

/-- In the gauges of the charts the fibres are not turned. -/
private theorem read_overQuaternions {l : (overFrame g hA).Index} {z : Over A}
    (hz : z ∈ (overFrame g hA).source l) (f : Over A → ℍ[ℝ]) :
    (overQuaternions g hA hB).read l f z = f z := by
  refine (turn_eq_chartTurn (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
    (fun i => hA i.1) (isConnection_overForm hB) hz _).trans ?_
  change quaternionTurn 1 (f z) = f z
  rw [quaternionTurn_eq FlatModel.isRotation_one]
  exact re_add_imQuaternion_vecPart _

/-- The chart and the coordinates of a point, from a gauge. -/
private theorem index_eq {l : (overFrame g hA).Index} {z : Over A}
    (hz : z ∈ (overFrame g hA).source l) :
    z.index = l.1 ∧ ConvexCharts.inv (overAtlas A) l.1 z = z.coord := by
  obtain ⟨h1, h2⟩ := ConvexCharts.inv_spec hz
  exact ⟨(congrArg Over.index h2).symm.trans (Over.index_mk _ _),
    ((congrArg Over.coord h2).symm.trans (Over.coord_mk h1)).symm⟩

/-- The components in the chart of a gauge. -/
private theorem overForm_inv {l : (overFrame g hA).Index} {z : Over A}
    (hz : z ∈ (overFrame g hA).source l) (b : FrameOneForm A) :
    overForm b l.1 (ConvexCharts.inv (overAtlas A) l.1 z) = b z.index z.coord := by
  obtain ⟨h1, h2⟩ := index_eq g hA hz
  rw [h2]
  exact congrArg (fun j : charts A => b j z.coord) h1.symm

/-- Automorphisms of the quaternions keep imaginary parts. -/
private theorem apply_spinValue_skewOf {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ p q, U (p * q) = U p * U q)
    (q : ℍ[ℝ]) : U (spinValue (skewOf q)) = spinValue (skewOf (U q)) := by
  have h1 : U 1 = 1 := (mul_eq_left₀ (show U 1 ≠ 0 by simp)).1 (by rw [← hU, mul_one])
  have h2 (c : ℝ) : U (c : ℍ[ℝ]) = c := by
    rw [← mul_one (c : ℍ[ℝ]), Quaternion.coe_mul_eq_smul, map_smul, h1]
  have h3 (q : ℍ[ℝ]) : spinValue (skewOf q) = q - (q.re : ℍ[ℝ]) := by
    rw [spinValue_skewOf, eq_sub_iff_add_eq', re_add_imQuaternion_vecPart]
  rw [h3, h3, map_sub, h2, InstantonKnot.re_apply_of_map_mul hU]

/-- A smooth section in a chart. -/
private theorem ofSection_index {f : Bifold A → ℍ[ℝ]}
    (hf : (quaternionBundle g ho hA hB).IsSmooth f) (z : Over A) :
    ofSection P f z.index z.coord =
      skewOf (pullSection (fun m y => quaternionTurn (rotation P m y)) f z) := by
  have h1 := isZeroForm_ofSection g ho hA hB hf
  have h2 := toSection_ofSection P (f := fun p => spinValue (skewOf (f p)))
    fun p => FlatModel.spin_re _
  have h3 : ofSection P (fun p => spinValue (skewOf (f p))) = ofSection P f := by
    unfold ofSection
    simp only [skewOf_spinValue (star_skewOf _)]
  have h4 := pullSection_toSection h1 z
  rw [← h3, h2, h3] at h4
  have h5 := congrArg skewOf
    ((apply_spinValue_skewOf (quaternionTurn_mul _) (f (proj z))).symm.trans h4)
  rw [skewOf_spinValue (star_skewOf _), skewOf_spinValue (h1.2.2.1 _ _)] at h5
  exact h5.symm

/-- The imaginary parts of the components of a one-form. -/
private def imForm (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) : PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  WithLp.toLp 2 fun j => spinValue (skewOf (a j))

/-- The components of a one-form depend on the imaginary parts. -/
private theorem components_imForm (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (z : Over A) :
    components g hA (imForm a) z = components g hA a z := by
  have h1 (v : TangentSpace 𝓘(ℝ, Coord n) (Over.mk z.index z.coord)) :
      vectorValue (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A) (fun i => hA i.1)
        (imForm a) (Over.mk z.index z.coord) v = spinValue (skewOf (vectorValue
          (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A) (fun i => hA i.1) a
            (Over.mk z.index z.coord) v)) := by
    simp only [vectorValue, LinearMap.sum_apply, LinearMap.smulRight_apply, ← spinCLM_apply,
      map_sum, map_smul]
    rfl
  funext μ
  unfold components InstantonKnot.Official.ofForm
  split_ifs with hz
  · exact (congrArg (fun q => skewOf (chartTurn _ _ _ _ _ _ q)) (h1 _)).trans ((congrArg skewOf
      (apply_spinValue_skewOf (quaternionTurn_mul _) _)).trans (skewOf_spinValue (star_skewOf _)))
  · rfl

/-- The imaginary parts of a one-form in a gauge. -/
private theorem read_pullForm_imForm {l : (overFrame g hA).Index}
    (a : Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (z : Over A) (j : Fin n) :
    (overQuaternions g hA hB).forms.read l (pullForm (isIsometry_move g ho hA)
      (fun m y => quaternionTurn (rotation P m y)) fun p => imForm (a p)) z j =
        spinValue (skewOf ((overQuaternions g hA hB).forms.read l (pullForm
          (isIsometry_move g ho hA) (fun m y => quaternionTurn (rotation P m y)) a) z j)) := by
  rw [InstantonKnot.MetricBundle.read, InstantonKnot.MetricBundle.read,
    InstantonKnot.MetricBundle.forms_turn_apply, InstantonKnot.MetricBundle.forms_turn_apply,
    map_sum, ← spinCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_smul, spinCLM_apply,
    ← apply_spinValue_skewOf ((overQuaternions g hA hB).turn_mul l z)]
  congr 2
  refine Eq.trans (congrArg (quaternionTurn _) ?_) (apply_spinValue_skewOf (quaternionTurn_mul _) _)
  simp only [map_sum, map_smul, ← spinCLM_apply]
  rfl

/-- The coordinate vectors of a chart in its frame. -/
private def coordCoeff (l : (overFrame g hA).Index) (j ν : Fin n) (z : Over A) : ℝ :=
  ((frameCover (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
    fun i => hA i.1).isLocalFrameOn l).coeff j z (coordField (overAtlas A) l.1 ν z)

private theorem contMDiffOn_coordCoeff (l : (overFrame g hA).Index) (j ν : Fin n) :
    ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, ℝ) ∞ (coordCoeff g hA l j ν) ((overFrame g hA).source l) :=
  fun _ hz => (InstantonKnot.contMDiffAt_coeff _ ((overFrame g hA).isOpen_source l) hz
    (contMDiffAt_coordField (A := overAtlas A) (fun i => hA i.1) hz ν) j).contMDiffWithinAt

/-- A smooth one-form in a chart. -/
private theorem ofForm_index {a : Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : (quaternionBundle g ho hA hB).forms.IsSmooth a) {l : (overFrame g hA).Index} {z : Over A}
    (hz : z ∈ (overFrame g hA).source l) (ν : Fin n) : ofForm g hA P a z.index z.coord ν =
      skewOf (∑ j, coordCoeff g hA l j ν z •
        (overQuaternions g hA hB).forms.read l (pullForm (isIsometry_move g ho hA)
          (fun m y => quaternionTurn (rotation P m y)) a) z j) := by
  have hb := isOneForm_ofForm g ho hA hB ha
  have h1 := toForm_ofForm g hA P (a := fun p => imForm (a p)) fun p j => FlatModel.spin_re _
  have h2 : ofForm g hA P (fun p => imForm (a p)) = ofForm g hA P a := by
    unfold ofForm
    simp only [components_imForm]
  have h3 := pullForm_toForm g ho hA hb
  rw [← h2, h1, h2] at h3
  have h4 := (chartTurn_vectorValue (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A)
    (fun i => hA i.1) (isConnection_overForm hB) (isOneForm_overForm hb) hz
      (coordField (overAtlas A) l.1 ν z)).symm.trans ((turn_eq_chartTurn _ _ _ _ hz _).symm.trans
        (turn_vectorValue _ _ _ (isConnection_overForm hB) _ hz _))
  have h5 : formValue (overForm (ofForm g hA P a)) l.1 z (coordField (overAtlas A) l.1 ν z) =
      ofForm g hA P a z.index z.coord ν := by
    rw [formValue_apply, coordinates_coordField (A := overAtlas A) (fun i => hA i.1) hz,
      overForm_inv g hA hz]
    refine (Finset.sum_eq_single ν (fun μ _ hμ => ?_)
      fun h => (h (Finset.mem_univ _)).elim).trans ?_
    · rw [show (EuclideanSpace.single ν (1 : ℝ) : Coord n) μ = 0 by simp [hμ]]
      exact zero_smul ℝ (ofForm g hA P a _ _ μ)
    · rw [show (EuclideanSpace.single ν (1 : ℝ) : Coord n) ν = 1 by simp]
      exact one_smul ℝ (ofForm g hA P a _ _ ν)
  rw [h5, ← h3] at h4
  have h6 := congrArg skewOf h4
  rw [skewOf_spinValue (hb.2.2.1 _ _ _)] at h6
  rw [h6, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul]
  exact congrArg (coordCoeff g hA l j ν z • ·) ((congrArg skewOf
    (read_pullForm_imForm g ho hA hB a z j)).trans (skewOf_spinValue (star_skewOf _)))

/-- A change of charts as a map to the manifold over the bifold. -/
private theorem exists_isFrameChange_over (P : BifoldBundle A) {y : Over A} {V : Set (Over A)}
    (hV : V ∈ 𝓝 y) {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i)
    (hxy : (proj y : Bifold A) = A.chart i x) : ∃ U ψ w, IsFrameChange P i y.index U ψ w ∧ x ∈ U ∧
      Over.mk y.index (ψ x) = y ∧ ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞
        (fun z => Over.mk y.index (ψ z)) U ∧ MapsTo (fun z => Over.mk y.index (ψ z)) U V := by
  obtain ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, hc⟩ := A.exists_lift i y.index x hx y.coord y.coord_mem
    (hxy.symm.trans (chart_coord y).symm)
  obtain ⟨w, hw⟩ := exists_isFrameChange P ⟨hU, hUd, hm, hψ, hc⟩
  have hφ : ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (fun z => Over.mk y.index (ψ z)) U :=
    (Over.contMDiffOn_mk y.index).comp hψ.contMDiffOn hm
  have hφx : Over.mk y.index (ψ x) = y := by rw [hψx, Over.mk_coord]
  obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.1 (Filter.inter_mem (hU.mem_nhds hxU)
    ((hφ.continuousOn.continuousAt (hU.mem_nhds hxU)).preimage_mem_nhds (by rwa [hφx])))
  exact ⟨W, ψ, w, hw.mono hW fun z hz => (hWU hz).1, hxW, hφx, hφ.mono fun z hz => (hWU hz).1,
    fun z hz => (hWU hz).2⟩

variable {k : (metricFrame g ho hA).cover.Index} {y : Over A}
  (hy : y ∈ (metricFrame g ho hA).cover.source k)

include hy

/-- In a gauge the function of a section is a smooth linear image of its components. -/
theorem exists_read_toSection : ∃ (W : Set (Over A)) (L : Over A → End3 →L[ℝ] ℍ[ℝ]), IsOpen W ∧
    y ∈ W ∧ W ⊆ (metricFrame g ho hA).cover.source k ∧
      ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, End3 →L[ℝ] ℍ[ℝ]) ∞ L W ∧ ∀ γ, P.IsZeroForm γ → ∀ z ∈ W,
        (quaternionBundle g ho hA hB).cover.read k (toSection γ ∘ proj) z =
          L z (γ z.index z.coord) := by
  set l := (overFrame g hA).index y
  obtain ⟨τ, σ, -, hσ, h⟩ := (isInvariant_overQuaternions g ho hA hB).exists_read_pullSection
    (fun _ _ => quaternionTurn_mul _) k l
  refine ⟨_, fun z => σ z ∘L spinCLM, ((metricFrame g ho hA).cover.isOpen_source k).inter
    ((overFrame g hA).isOpen_source l), ⟨hy, (overFrame g hA).mem_source_index y⟩,
      inter_subset_left, hσ.clm_comp contMDiffOn_const, fun γ hγ z hz =>
        (h _ z).2.symm.trans (congrArg (σ z) ?_)⟩
  exact (read_overQuaternions g hA hB hz.2 _).trans (pullSection_toSection hγ z)

/-- In a gauge the function of a one-form is a smooth linear image of its components. -/
theorem exists_read_toForm : ∃ (W : Set (Over A))
    (L : Over A → (Fin n → End3) →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ]), IsOpen W ∧
    y ∈ W ∧ W ⊆ (metricFrame g ho hA).cover.source k ∧
      ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, (Fin n → End3) →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ]) ∞ L W ∧
        ∀ b, P.IsOneForm b → ∀ z ∈ W,
          (quaternionBundle g ho hA hB).forms.cover.read k (toForm g hA b ∘ proj) z =
            L z (b z.index z.coord) := by
  set l := (overFrame g hA).index y
  obtain ⟨τ, σ, -, hσ, h⟩ := (isInvariant_overQuaternions g ho hA hB).exists_read_pullForm
    (fun _ _ => quaternionTurn_mul _) k l
  let K (x : Coord n) : (Fin n → End3) →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℍ[ℝ]).symm.toContinuousLinearMap ∘L
      .pi fun i => spinCLM ∘L ∑ μ, column (overMetric g) l.1 i x μ • .proj μ
  have hKβ (x : Coord n) (β : Fin n → End3) : K x β = WithLp.toLp 2 fun i =>
      spinCLM (∑ μ, column (overMetric g) l.1 i x μ • β μ) :=
    PiLp.ext fun i => by simp [K]
  have hK : ContDiffOn ℝ ∞ K ((overAtlas A).domain l.1) := contDiffOn_clm_apply.2 fun β =>
    ((PiLp.contDiff_toLp (n := ∞)).comp_contDiffOn (contDiffOn_pi.2 fun i =>
      spinCLM.contDiff.comp_contDiffOn (ContDiffOn.sum fun μ _ => (contDiffOn_euclidean.1
        (contDiffOn_column (overMetric g) l.1 i) μ).smul
          (contDiffOn_const (c := β μ))))).congr fun x _ => hKβ x β
  refine ⟨_, fun z => σ z ∘L K z.coord, ((metricFrame g ho hA).cover.isOpen_source k).inter
    ((overFrame g hA).isOpen_source l), ⟨hy, (overFrame g hA).mem_source_index y⟩,
      inter_subset_left, hσ.clm_comp (hK.contMDiffOn.comp Over.contMDiff_coord.contMDiffOn
        fun z hz => ?_), fun b hb z hz => (h _ z).2.symm.trans (congrArg (σ z) ?_)⟩
  · rw [mem_preimage, ← (index_eq g hA hz.2).2]
    exact (ConvexCharts.inv_spec hz.2).1
  · rw [pullForm_toForm g ho hA hb]
    refine PiLp.ext fun i => (read_toForm (I := 𝓘(ℝ, Coord n)) (overMetric g)
      (isOriented_overAtlas A) (fun i => hA i.1) (isConnection_overForm hB)
        (isOneForm_overForm hb) hz.2 i).trans ?_
    rw [overForm_inv g hA hz.2, (index_eq g hA hz.2).2]
    exact (PiLp.ext_iff.1 (hKβ z.coord (b z.index z.coord)) i).symm

/-- In the charts of the manifold over the bifold the components of a smooth one-form are a smooth
linear image of its reading in a gauge. -/
theorem exists_ofForm_index_eq : ∃ (W : Set (Over A))
    (L : Over A → (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] Fin n → End3), IsOpen W ∧ y ∈ W ∧
      W ⊆ (metricFrame g ho hA).cover.source k ∧ ContMDiffOn 𝓘(ℝ, Coord n)
        𝓘(ℝ, (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] Fin n → End3) ∞ L W ∧
          ∀ a, (quaternionBundle g ho hA hB).forms.IsSmooth a → ∀ z ∈ W,
            ofForm g hA P a z.index z.coord =
              L z ((quaternionBundle g ho hA hB).forms.cover.read k (a ∘ proj) z) := by
  set l := (overFrame g hA).index y
  obtain ⟨τ, σ, hτ, -, h⟩ := (isInvariant_overQuaternions g ho hA hB).exists_read_pullForm
    (fun _ _ => quaternionTurn_mul _) k l
  let K (ν : Fin n) (z : Over A) : (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] End3 :=
    skewOf ∘L (∑ j, coordCoeff g hA l j ν z • PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) j) ∘L τ z
  refine ⟨_, fun z => ∑ ν, .single ℝ (fun _ => End3) ν ∘L K ν z,
    ((metricFrame g ho hA).cover.isOpen_source k).inter ((overFrame g hA).isOpen_source l),
      ⟨hy, (overFrame g hA).mem_source_index y⟩, inter_subset_left, ?_,
        fun a ha z hz => funext fun ν => ?_⟩
  · have hK (ν : Fin n) : ContMDiffOn 𝓘(ℝ, Coord n)
        𝓘(ℝ, (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] End3) ∞ (K ν)
          ((metricFrame g ho hA).cover.source k ∩ (overFrame g hA).source l) :=
      contMDiffOn_const.clm_comp (ContMDiffOn.clm_comp (contMDiffOn_finsetSum fun j _ =>
        ((contMDiffOn_coordCoeff g hA l j ν).mono inter_subset_right).smul contMDiffOn_const) hτ)
    exact contMDiffOn_finsetSum fun ν _ => contMDiffOn_const.clm_comp (hK ν)
  · have h1 (q : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
        (∑ ν, ContinuousLinearMap.single ℝ (fun _ => End3) ν ∘L K ν z) q ν = K ν z q := by
      simp [sum_apply, Finset.sum_apply, Pi.single_apply]
    rw [h1, ofForm_index g ho hA hB ha hz.2 ν, ← (h a z).1]
    simp only [K, ContinuousLinearMap.comp_apply, sum_apply]
    rfl

variable {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (hxy : (proj y : Bifold A) = A.chart i x)

include hx hxy

/-- Near each point of a chart the components of a smooth section are a smooth linear image of its
reading in a gauge. -/
theorem exists_ofSection_eq : ∃ (U : Set (Coord n)) (φ : Coord n → Over A)
    (L : Coord n → ℍ[ℝ] →L[ℝ] End3), IsOpen U ∧ x ∈ U ∧ U ⊆ A.domain i ∧ φ x = y ∧
      ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ φ U ∧
        MapsTo φ U ((metricFrame g ho hA).cover.source k) ∧ ContDiffOn ℝ ∞ L U ∧
          ∀ f, (quaternionBundle g ho hA hB).IsSmooth f → ∀ z ∈ U, ofSection P f i z =
            L z ((quaternionBundle g ho hA hB).cover.read k (f ∘ proj) (φ z)) := by
  set l := (overFrame g hA).index y
  obtain ⟨τ, σ, hτ, -, h⟩ := (isInvariant_overQuaternions g ho hA hB).exists_read_pullSection
    (fun _ _ => quaternionTurn_mul _) k l
  obtain ⟨U, ψ, w, hw, hxU, hy', hφ, hm⟩ := exists_isFrameChange_over P
    ((((metricFrame g ho hA).cover.isOpen_source k).inter
      ((overFrame g hA).isOpen_source l)).mem_nhds
        ⟨hy, (overFrame g hA).mem_source_index y⟩) hx hxy
  let V := EuclideanSpace ℝ (Fin 3)
  refine ⟨U, _, fun z => ContinuousLinearMap.compL ℝ V V V (star (w z)) ∘L
    (ContinuousLinearMap.compL ℝ V V V).flip (w z) ∘L skewOf ∘L τ (Over.mk y.index (ψ z)),
      hw.isLift.1, hxU, hw.isLift.2.1, hy', hφ, fun z hz => (hm hz).1, ?_, fun f hf z hz => ?_⟩
  · exact contDiffOn_clm_apply.2 fun q =>
      ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn hw.contDiffOn).clm_comp
        ((skewOf.contDiff.comp_contDiffOn ((contMDiffOn_iff_contDiffOn.1
          (hτ.comp hφ hm)).clm_apply (contDiffOn_const (c := q)))).clm_comp hw.contDiffOn)
  · have h1 := ofSection_index g ho hA hB hf (Over.mk y.index (ψ z))
    rw [Over.coord_mk (hw.isLift.2.2.1 hz), Over.index_mk] at h1
    have h2 := (h f (Over.mk y.index (ψ z))).1.trans (read_overQuaternions g hA hB (hm hz).2 _)
    have h3 := (congrArg skewOf h2).trans h1.symm
    refine Eq.trans ?_ (congrArg (fun a => star (w z) * (a * w z)) h3).symm
    rw [hw.mul_zeroForm (isZeroForm_ofSection g ho hA hB hf) hz, ← mul_assoc,
      (hw.isRotation hz).1, one_mul]

/-- Near each point of a chart the components of a smooth one-form are a smooth linear image of its
reading in a gauge. -/
theorem exists_ofForm_eq : ∃ (U : Set (Coord n)) (φ : Coord n → Over A)
    (L : Coord n → (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] Fin n → End3), IsOpen U ∧ x ∈ U ∧
      U ⊆ A.domain i ∧ φ x = y ∧ ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ φ U ∧
        MapsTo φ U ((metricFrame g ho hA).cover.source k) ∧ ContDiffOn ℝ ∞ L U ∧
          ∀ a, (quaternionBundle g ho hA hB).forms.IsSmooth a → ∀ z ∈ U, ofForm g hA P a i z =
            L z ((quaternionBundle g ho hA hB).forms.cover.read k (a ∘ proj) (φ z)) := by
  obtain ⟨W, L₀, hW, hyW, hWk, hL₀, h⟩ := exists_ofForm_index_eq g ho hA hB (P := P) hy
  obtain ⟨U, ψ, w, hw, hxU, hy', hφ, hm⟩ := exists_isFrameChange_over P (hW.mem_nhds hyW) hx hxy
  let V := EuclideanSpace ℝ (Fin 3)
  let φ (z : Coord n) := Over.mk y.index (ψ z)
  let K (z : Coord n) (ν : Fin n) : (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] End3 := .proj ν ∘L L₀ (φ z)
  have hK (ν : Fin n) : ContDiffOn ℝ ∞ (K · ν) U :=
    contDiffOn_const.clm_comp (contMDiffOn_iff_contDiffOn.1 (hL₀.comp hφ hm))
  have hj (ν μ : Fin n) : ContDiffOn ℝ ∞ (jacobian ψ · ν μ) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn
      ((hw.isLift.2.2.2.1.fderiv_of_isOpen hw.isLift.1 (m := ∞) le_rfl).clm_apply contDiffOn_const)
  let L (z : Coord n) (μ : Fin n) : (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] End3 :=
    ContinuousLinearMap.compL ℝ V V V (star (w z)) ∘L
      (ContinuousLinearMap.compL ℝ V V V).flip (w z) ∘L ∑ ν, jacobian ψ z ν μ • K z ν
  have hL (z : Coord n) (μ : Fin n) (q : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
      L z μ q = star (w z) * ((∑ ν, jacobian ψ z ν μ • K z ν q) * w z) := by
    simp only [L, ContinuousLinearMap.comp_apply, sum_apply]
    rfl
  refine ⟨U, φ, fun z => .pi (L z), hw.isLift.1, hxU, hw.isLift.2.1, hy', hφ,
    fun z hz => hWk (hm hz), contDiffOn_clm_apply.2 fun q => contDiffOn_pi.2 fun μ => ?_,
      fun a ha z hz => funext fun μ => Eq.trans ?_ (hL z μ _).symm⟩
  · exact (((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn hw.contDiffOn).clm_comp
      ((ContDiffOn.sum fun ν _ => (hj ν μ).smul ((hK ν).clm_apply
        (contDiffOn_const (c := q)))).clm_comp hw.contDiffOn)).congr fun z _ => hL z μ q
  · have h1 := h a ha (φ z) (hm hz)
    rw [Over.coord_mk (hw.isLift.2.2.1 hz), Over.index_mk] at h1
    have h2 (ν : Fin n) : K z ν ((quaternionBundle g ho hA hB).forms.cover.read k (a ∘ proj)
        (φ z)) = ofForm g hA P a y.index (ψ z) ν := (congrFun h1 ν).symm
    rw [Finset.sum_congr rfl fun ν _ => congrArg (jacobian ψ z ν μ • ·) (h2 ν),
      hw.mul_oneForm (isOneForm_ofForm g ho hA hB ha) hz μ, ← mul_assoc, (hw.isRotation hz).1,
      one_mul]

end FurtherProofs.Orbifold.Official
