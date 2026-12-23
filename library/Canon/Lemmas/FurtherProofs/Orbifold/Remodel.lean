/-
Orbifolds with other models.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Pull
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Manifold.ModelChange

/-!
# Changes of the model

The charts of a manifold may have their values in other spaces, for example in a product instead of
a Euclidean space.  Metrics and bundles stay the same.

## Main definitions

* `FurtherProofs.Orbifold.ModelChange I I'`: linear changes of the model.
* `FurtherProofs.Orbifold.Remodel c M`: the same manifold or orbifold with the other model.
* `FurtherProofs.Orbifold.QuaternionBundle.remodel`: the same bundle.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isIdentification_remodel`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Module MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}

/-- A linear change of the model of manifolds. -/
structure ModelChange (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') where
  /-- The linear map. -/
  linear : E ≃L[ℝ] E'
  /-- The map of the spaces in which the charts have their values. -/
  space : H ≃ₜ H'
  apply_space (x : H) : I' (space x) = linear (I x)

variable (c : ModelChange I I')

namespace ModelChange

theorem contMDiffOn_space : ContMDiffOn I I' ∞ c.space univ :=
  contMDiffOn_of_model_eq c.space.continuous.continuousOn c.linear.contDiff.contDiffOn
    (subset_univ _) fun x _ => c.apply_space x

theorem contMDiffOn_space_symm : ContMDiffOn I' I ∞ c.space.symm univ :=
  contMDiffOn_of_model_eq c.space.symm.continuous.continuousOn c.linear.symm.contDiff.contDiffOn
    (subset_univ _) fun x _ => c.linear.injective (by
      rw [← c.apply_space, c.space.apply_symm_apply, c.linear.apply_symm_apply])

/-- Null sets stay null sets. -/
theorem addHaar_eq_zero [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] {s : Set E'}
    (hs : (finBasis ℝ E).addHaar (c.linear ⁻¹' s) = 0) : (finBasis ℝ E').addHaar s = 0 := by
  refine Measure.absolutelyContinuous_isAddHaarMeasure _ ((finBasis ℝ E).addHaar.map c.linear) ?_
  exact (c.linear.toHomeomorph.toMeasurableEquiv.map_apply s).trans hs

end ModelChange

/-- The same space with another model. -/
@[nolint unusedArguments]
def Remodel (_ : ModelChange I I') (M : Type*) : Type _ := M

section Manifold

variable (M : Type*) [TopologicalSpace M]

instance : TopologicalSpace (Remodel c M) := inferInstanceAs (TopologicalSpace M)

instance [T2Space M] : T2Space (Remodel c M) := inferInstanceAs (T2Space M)

instance [SigmaCompactSpace M] : SigmaCompactSpace (Remodel c M) :=
  inferInstanceAs (SigmaCompactSpace M)

instance [MeasurableSpace M] : MeasurableSpace (Remodel c M) := inferInstanceAs (MeasurableSpace M)

instance [MeasurableSpace M] [BorelSpace M] : BorelSpace (Remodel c M) :=
  inferInstanceAs (BorelSpace M)

instance [ChartedSpace H M] : ChartedSpace H' (Remodel c M) :=
  Manifold.ModelChange.instChartedSpace c.space.toOpenPartialHomeomorph M fun _ => mem_univ _

variable [ChartedSpace H M] [IsManifold I ∞ M]

instance : IsManifold I' ∞ (Remodel c M) :=
  Manifold.ModelChange.isManifold I I' (ψ := c.space.toOpenPartialHomeomorph) c.contMDiffOn_space
    c.contMDiffOn_space_symm M fun _ => mem_univ _

omit [IsManifold I ∞ M] in
/-- The charts differ by the linear map. -/
theorem extChartAt_remodel (x y : M) :
    extChartAt (M := Remodel c M) I' x y = c.linear (extChartAt I x y) :=
  c.apply_space _

omit [IsManifold I ∞ M] in
theorem mem_target_remodel (x : M) {z : E}
    (hz : c.linear z ∈ (extChartAt (M := Remodel c M) I' x).target) :
    z ∈ (extChartAt I x).target ∧
      (extChartAt I x).symm z = (extChartAt (M := Remodel c M) I' x).symm (c.linear z) := by
  let u : M := (extChartAt (M := Remodel c M) I' x).symm (c.linear z)
  have h1 : u ∈ (extChartAt I x).source := by
    rw [extChartAt_source]
    exact ((extChartAt_source (M := Remodel c M) I' x).subset
      ((extChartAt (M := Remodel c M) I' x).map_target hz)).1
  have h2 : extChartAt I x u = z := c.linear.injective ((extChartAt_remodel c M x u).symm.trans
    ((extChartAt (M := Remodel c M) I' x).right_inv hz))
  exact ⟨h2 ▸ (extChartAt I x).map_source h1,
    (congrArg (extChartAt I x).symm h2.symm).trans ((extChartAt I x).left_inv h1)⟩

private theorem contMDiff_id_remodel : ContMDiff (M' := Remodel c M) I I' ∞ (id : M → M) ∧
    ContMDiff (M := Remodel c M) I' I ∞ (id : M → M) :=
  Manifold.ModelChange.contMDiff_equiv I I' (ψ := c.space.toOpenPartialHomeomorph)
    c.contMDiffOn_space c.contMDiffOn_space_symm M fun _ => mem_univ _

/-- The identity is a diffeomorphism. -/
def Remodel.diffeomorph : Remodel c M ≃ₘ^∞⟮I', I⟯ M where
  toEquiv := Equiv.refl M
  contMDiff_toFun := (contMDiff_id_remodel c M).2
  contMDiff_invFun := (contMDiff_id_remodel c M).1

end Manifold

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (X : Type*) [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- **The same orbifold** with the other model. -/
instance : OrbifoldSpace I' (Remodel c X) where
  Cover := Remodel c (Cover I X)
  topologicalSpace := inferInstanceAs (TopologicalSpace (Remodel c (Cover I X)))
  chartedSpace := inferInstanceAs (ChartedSpace H' (Remodel c (Cover I X)))
  isManifold := inferInstanceAs (IsManifold I' ∞ (Remodel c (Cover I X)))
  t2Space := inferInstanceAs (T2Space (Remodel c (Cover I X)))
  sigmaCompactSpace := inferInstanceAs (SigmaCompactSpace (Remodel c (Cover I X)))
  measurableSpace := inferInstanceAs (MeasurableSpace (Remodel c (Cover I X)))
  borelSpace := inferInstanceAs (BorelSpace (Remodel c (Cover I X)))
  proj := (proj : Cover I X → X)
  continuous_proj := (continuous_proj : Continuous (proj : Cover I X → X))
  isOpenMap_proj := (isOpenMap_proj : IsOpenMap (proj : Cover I X → X))
  Move := Move I X
  move m := (move m : OpenPartialHomeomorph (Cover I X) (Cover I X))
  contMDiffOn_move m := (Remodel.diffeomorph c (Cover I X)).symm.contMDiff.comp_contMDiffOn
    ((contMDiffOn_move (I := I) (X := X) m).comp
      (Remodel.diffeomorph c (Cover I X)).contMDiff.contMDiffOn fun _ hy => hy)
  contMDiffOn_move_symm m := (Remodel.diffeomorph c (Cover I X)).symm.contMDiff.comp_contMDiffOn
    ((contMDiffOn_move_symm (I := I) (X := X) m).comp
      (Remodel.diffeomorph c (Cover I X)).contMDiff.contMDiffOn fun _ hy => hy)
  proj_move m _ hy := proj_move (I := I) (X := X) m hy
  regular := (regular : Set (Cover I X))
  isOpen_regular := (isOpen_regular : IsOpen (regular : Set (Cover I X)))
  move_mem_regular_iff m _ hy := move_mem_regular_iff (I := I) (X := X) m hy
  null_compl_regular y := by
    borelize E
    refine c.addHaar_eq_zero (measure_mono_null ?_ (null_compl_regular (I := I) (X := X) y))
    rintro z ⟨hz, hz'⟩
    have h1 := mem_target_remodel c (Cover I X) y hz
    exact ⟨h1.1, fun h2 => hz' (h1.2 ▸ h2)⟩
  exists_orbit := exists_orbit (I := I) (X := X)
  lift := (lift : X → Cover I X)
  proj_lift := proj_lift (I := I) (X := X)
  measurable_lift {m h} := @measurable_lift _ _ _ _ _ _ I X _ _ m h
  base := (base : Cover I X → Move I X)
  measurableSet_base := measurableSet_base (I := I) (X := X)
  lift_mem_source := lift_mem_source (I := I) (X := X)
  move_base := move_base (I := I) (X := X)
  base_lift := base_lift (I := I) (X := X)

variable {X} {n : ℕ} {T : MetricFrame I X n}

private theorem mfderiv_diffeomorph_gauge (k : T.cover.Index) (i : Fin n)
    (y : Remodel c (Cover I X)) : mfderiv I' I (Remodel.diffeomorph c (Cover I X)) y
      ((T.cover.pull (Remodel.diffeomorph c (Cover I X)).isLocalDiffeomorph).gauge k i y) =
      T.cover.gauge k i (Remodel.diffeomorph c (Cover I X) y) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun a _ => (map_smul _ _ _).trans
    (congrArg (fun v : TangentSpace I (Remodel.diffeomorph c (Cover I X) y) =>
      T.cover.turn k (Remodel.diffeomorph c (Cover I X) y) i a • v)
      (T.cover.mfderiv_frame_pull _ a y)))

/-- The same metric. -/
def MetricFrame.remodel (T : MetricFrame I X n) : MetricFrame I' (Remodel c X) n where
  cover := T.cover.pull (Remodel.diffeomorph c (Cover I X)).isLocalDiffeomorph
  carry := T.carry
  mem_source_carry hy hk := T.mem_source_carry hy hk
  mfderiv_gauge {m k y} i hy hk := by
    let D := Remodel.diffeomorph c (Cover I X)
    have h1 := mfderiv_comp y (D.isLocalDiffeomorph.mdifferentiable (by simp)
      (move (I := I') (X := Remodel c X) m y))
      (((contMDiffOn_move (I := I') (X := Remodel c X) m).contMDiffAt
        ((move m).open_source.mem_nhds hy)).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp y (((contMDiffOn_move (I := I) (X := X) m).contMDiffAt
      ((move m).open_source.mem_nhds hy)).mdifferentiableAt (by simp))
      (D.isLocalDiffeomorph.mdifferentiable (by simp) y)
    refine (D.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp)
      (move (I := I') (X := Remodel c X) m y)).injective ?_
    refine (congrArg (fun L : E' →L[ℝ] E => L ((T.cover.pull D.isLocalDiffeomorph).gauge k i y))
      (h1.symm.trans h2)).trans ?_
    exact (congrArg (mfderiv I I (move (I := I) (X := X) m) (D y))
      (mfderiv_diffeomorph_gauge c k i y)).trans ((T.mfderiv_gauge i hy hk).trans
        (mfderiv_diffeomorph_gauge c (T.carry m k) i _).symm)
  turn_carry h hk := T.turn_carry h hk

/-- The same bundle. -/
def QuaternionBundle.remodel (F : QuaternionBundle T) : QuaternionBundle (T.remodel c) where
  cover := F.cover.pull (Remodel.diffeomorph c (Cover I X)).isLocalDiffeomorph
  turn_carry h hk := F.turn_carry h hk
  form_carry i h hk := F.form_carry i h hk
  turn_mul := F.turn_mul
  form_mul := F.form_mul

/-- **The identity** identifies the bundle with the same bundle over the other model. -/
theorem QuaternionBundle.isIdentification_remodel (F : QuaternionBundle T) :
    F.toMetricBundle.IsIdentification (F.remodel c).toMetricBundle
      (OpenPartialHomeomorph.refl X : OpenPartialHomeomorph X (Remodel c X)) := fun _ _ => by
  let D := Remodel.diffeomorph c (Cover I X)
  refine ⟨(OpenPartialHomeomorph.refl (Cover I X) :
    OpenPartialHomeomorph (Cover I X) (Remodel c (Cover I X))), .of_cover ⟨
      D.symm.contMDiff.contMDiffOn, D.contMDiff.contMDiffOn, mem_univ _, rfl, fun _ => mem_univ _,
      fun _ => rfl, fun _ => Iff.rfl⟩ ?_⟩
  exact (F.cover.isIdentification_pull D.isLocalDiffeomorph
    (e := (OpenPartialHomeomorph.refl (Cover I X) :
      OpenPartialHomeomorph (Remodel c (Cover I X)) (Cover I X))) fun _ _ => rfl).symm

end FurtherProofs.Orbifold
