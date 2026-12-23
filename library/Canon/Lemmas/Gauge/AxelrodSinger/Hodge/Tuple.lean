/-
Forms with values in the adjoint bundle as families of tuples of real forms.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Extension
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Frames
import Canon.Lemmas.Manifold.HodgeDecomposition.Flat.Operator
import Canon.Lemmas.Manifold.HodgeDecomposition.Flat.Readings

/-!
# Forms with values in the adjoint bundle in orthonormal parallel frames

A form with values in the adjoint bundle is given by the coordinates of its readings in the
sections of the frames: a tuple of real forms of one degree at every point. Conversely such
tuples give an equivariant family, and smooth forms correspond to smooth tuples.

## Main definitions

* `Gauge.AxelrodSinger.AdjointFrames.toTuple`: the coordinates of a form.
* `Gauge.AxelrodSinger.AdjointFrames.fromTuple`: the form with given coordinates.

## Main results

* `Gauge.AxelrodSinger.AdjointFrames.isSmoothTuple_toTuple`,
  `Gauge.AxelrodSinger.AdjointFrames.isAdjointForm_fromTuple`: smoothness both ways.
* `Gauge.AxelrodSinger.AdjointFrames.fromTuple_toTuple`,
  `Gauge.AxelrodSinger.AdjointFrames.toTuple_fromTuple`: they are inverse.
-/

open MulOpposite Set Filter Module Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}

namespace AdjointFrames

variable (F : AdjointFrames Θ B) {k : ℕ} {c x : M}

/-- The element of the group that gives a point from the section of its image. -/
def fibreElement (p : P.E) : G :=
  open Classical in
  if h : ∃ a : G, op a • F.sec (P.proj p) (P.proj p) = p then h.choose else 1

omit [FiniteDimensional ℝ E] in
/-- The element gives the point. -/
theorem fibreElement_smul (p : P.E) :
    op (F.fibreElement p) • F.sec (P.proj p) (P.proj p) = p := by
  have h : ∃ a : G, op a • F.sec (P.proj p) (P.proj p) = p :=
    P.exists_smul_eq ((F.isParallel _).2.2 _ (F.mem _)).1
  rw [fibreElement, dif_pos h]
  exact h.choose_spec

/-- The coordinates of a form in the sections of the frames. -/
def toTuple (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) :
    ∀ x : M, Fin (finrank ℝ E) → FormsAt 3 x :=
  fun x a => formSingle k
    (fun y => (F.coordinate a).compContinuousAlternatingMap (sectionForm η (F.sec x) y)) x

/-- The form with given coordinates, on the base, with values in the Lie algebra. -/
def valueForm (k : ℕ) (s : ∀ x : M, Fin (finrank ℝ E) → FormsAt 3 x) (x : M) :
    TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] E :=
  ∑ a, (ContinuousLinearMap.toSpanSingleton ℝ (F.basis a)).compContinuousAlternatingMap (s x a k)

/-- The equivariant family with given coordinates in the sections of the frames. -/
def fromTuple (k : ℕ) (s : ∀ x : M, Fin (finrank ℝ E) → FormsAt 3 x) (p : P.E) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E :=
  (adjointMap I (F.fibreElement p)⁻¹).compContinuousAlternatingMap
    (baseValue (F.valueForm k s) (P.proj p))

omit [FiniteDimensional ℝ E] in
/-- The values of the form on the base with given coordinates. -/
theorem baseValue_valueForm_apply (s : ∀ x : M, Fin (finrank ℝ E) → FormsAt 3 x) (x : M)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    baseValue (F.valueForm k s) x v = ∑ a, s x a k v • F.basis a := by
  refine (ContinuousAlternatingMap.sum_apply _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
  rfl

/-- The coordinates along the section at `c` are those of the reading in that section. -/
theorem act_toTuple {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (he : IsEquivariantFamily I η) (hx : x ∈ F.dom c) (a : Fin (finrank ℝ E)) :
    F.flatFrames.act c x (F.toTuple η x) a = formSingle k
      (fun y => (F.coordinate a).compContinuousAlternatingMap (sectionForm η (F.sec c) y)) x := by
  funext q
  rw [FlatFrames.act_apply]
  simp only [toTuple, formSingle, Finset.sum_apply, Pi.smul_apply]
  rcases eq_or_ne q k with rfl | hq
  · simp only [Pi.single_eq_same]
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h := F.coordinate_sec (η := fun p => η p v) (fun b p => he b p v) hx a
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, sectionForm]
    exact h.symm
  · simp [Pi.single_eq_of_ne hq]

/-- The coordinates of a smooth form are smooth. -/
theorem isSmoothTuple_toTuple [T2Space M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (o : Manifold.Orientation (𝓡 3) M)
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η) :
    IsSmoothTuple F.flatFrames (F.toTuple η) := by
  intro x a
  have h : ContDiffOn ℝ ∞ (formInChartB (𝓡 3) x fun y =>
      (F.coordinate a).compContinuousAlternatingMap (sectionForm η (F.sec x) y))
      ((extChartAt (𝓡 3) x).target ∩ (extChartAt (𝓡 3) x).symm ⁻¹' F.dom x) := by
    rw [formInChartB_comp_continuousLinearMap]
    exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (EuclideanSpace ℝ (Fin 3)) E ℝ
      (Fin k) (F.coordinate a)).contDiff.comp_contDiffOn (hη.2 _ _ (F.isParallel x) x)
  obtain ⟨t, ht, hst⟩ := hasSmoothGerm_formSingle g o (mem_extChartAt_source x)
    ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      (F.isParallel x).1)
    ⟨mem_extChartAt_target x, by rw [mem_preimage, extChartAt_to_inv]; exact F.mem x⟩
    inter_subset_left h
  refine ⟨t, ht, ?_⟩
  filter_upwards [hst, (F.isParallel x).1.mem_nhds (F.mem x)] with y hy hyd
  exact (F.act_toTuple hη.1 hyd a).trans hy

omit [FiniteDimensional ℝ E] in
/-- The value of the family with given coordinates on the section at `c`. -/
theorem fromTuple_sec (s : ∀ x : M, Fin (finrank ℝ E) → FormsAt 3 x) (hx : x ∈ F.dom c) :
    sectionForm (F.fromTuple k s) (F.sec c) x =
      F.valueForm k (fun y => F.flatFrames.act c y (s y)) x := by
  refine ContinuousAlternatingMap.ext fun (v : Fin k → EuclideanSpace ℝ (Fin 3)) => ?_
  show adjointMap I (F.fibreElement (F.sec c x))⁻¹
    (baseValue (F.valueForm k s) (P.proj (F.sec c x)) v) = _
  have hp := ((F.isParallel c).2.2 x hx).1
  have hb := F.fibreElement_smul (F.sec c x)
  rw [hp] at hb ⊢
  have he : F.fibreElement (F.sec c x) = (F.element c x)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right (P.smul_left_injective (F.sec c x) ?_)
    show op (F.element c x * F.fibreElement (F.sec c x)) • F.sec c x = op (1 : G) • F.sec c x
    rw [op_mul, mul_smul, ← F.sec_eq_smul hx, hb, op_one, one_smul]
  rw [he, inv_inv]
  change adjointMap I (F.element c x) (baseValue (F.valueForm k s) x v) =
    baseValue (F.valueForm k fun y => F.flatFrames.act c y (s y)) x v
  rw [baseValue_valueForm_apply, baseValue_valueForm_apply, map_sum]
  have hsum : ∀ a, F.flatFrames.act c x (s x) a k v =
      ∑ b, F.flatFrames.change c x a b * s x b k v := fun a => by
    rw [FlatFrames.act_apply, Finset.sum_apply]
    exact ContinuousAlternatingMap.sum_apply _ _
  simp only [map_smul, hsum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_lhs => rw [← F.basis.sum_repr (adjointMap I (F.element c x) (F.basis b))]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, mul_comm]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The family with given coordinates is equivariant. -/
theorem isEquivariantFamily_fromTuple (s : ∀ x : M, Fin (finrank ℝ E) → FormsAt 3 x) :
    IsEquivariantFamily I (F.fromTuple k s) := fun a p v => by
  have he : F.fibreElement (op a • p) = F.fibreElement p * a := by
    refine P.smul_left_injective (F.sec (P.proj p) (P.proj p)) ?_
    have h := F.fibreElement_smul (op a • p)
    rw [P.proj_smul] at h
    show op (F.fibreElement (op a • p)) • _ = op (F.fibreElement p * a) • _
    rw [h, op_mul, mul_smul, F.fibreElement_smul]
  show adjointMap I (F.fibreElement (op a • p))⁻¹ (baseValue _ (P.proj (op a • p)) v) = _
  rw [he, P.proj_smul, mul_inv_rev, adjointMap_mul_apply]
  rfl

omit [FiniteDimensional ℝ E] in
/-- **Smooth coordinates give a smooth form.** -/
theorem isAdjointForm_fromTuple {s : ∀ x : M, Fin (finrank ℝ E) → FormsAt 3 x}
    (hs : IsSmoothTuple F.flatFrames s) : IsAdjointForm Θ (F.fromTuple k s) := by
  refine isAdjointForm_of_cover (F.isEquivariantFamily_fromTuple s) fun W t _ x _ =>
    ⟨F.dom x, F.sec x, F.isParallel x, F.mem x, ?_⟩
  choose u hu hsu using hs x
  set β : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] E :=
    F.valueForm k fun y a => u a y with hβ
  have hev := Manifold.formInChart_eventuallyEq_of_eventuallyEq
    (η := sectionForm (F.fromTuple k s) (F.sec x)) (η' := β) x (mem_extChartAt_target x)
    (by rw [extChartAt_to_inv]
        filter_upwards [(F.isParallel x).1.mem_nhds (F.mem x), eventually_all.2 hsu] with y hy hyu
        rw [F.fromTuple_sec s hy]
        simp only [hβ, valueForm]
        exact Finset.sum_congr rfl fun a _ => by rw [hyu a])
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ hev (hev.self_of_nhdsWithin (mem_range_self _))
  have hterm : ∀ a, ContDiffWithinAt ℝ ∞ (formInChartB (𝓡 3) x fun y =>
      (ContinuousLinearMap.toSpanSingleton ℝ (F.basis a)).compContinuousAlternatingMap (u a y k))
      (range (𝓡 3)) (extChartAt (𝓡 3) x x) := fun a => by
    rw [formInChartB_comp_continuousLinearMap]
    exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (EuclideanSpace ℝ (Fin 3)) ℝ E
      (Fin k) _).contDiff.comp_contDiffWithinAt
        (((hu a k x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds
          (mem_extChartAt_target x))).contDiffWithinAt)
  refine (ContDiffWithinAt.sum (s := Finset.univ) fun a _ => hterm a).congr (fun z _ => ?_) ?_
  all_goals
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [hβ, valueForm, formInChart_apply, ContinuousAlternatingMap.sum_apply]
    exact ContinuousAlternatingMap.sum_apply _ _

/-- The form with the coordinates of an equivariant family is that family. -/
theorem fromTuple_toTuple {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (he : IsEquivariantFamily I η) : F.fromTuple k (F.toTuple η) = η := funext fun p =>
  ContinuousAlternatingMap.ext fun v => by
    have h := he (F.fibreElement p) (F.sec (P.proj p) (P.proj p)) v
    rw [F.fibreElement_smul] at h
    rw [h]
    show adjointMap I _ (baseValue _ _ v) = adjointMap I _ _
    congr 1
    rw [baseValue_valueForm_apply]
    simp only [toTuple, formSingle, Pi.single_eq_same]
    exact F.basis.sum_repr _

/-- The coordinates of the form with given coordinates. -/
theorem toTuple_fromTuple (s : ∀ x : M, Fin (finrank ℝ E) → FormsAt 3 x) (a : Fin (finrank ℝ E)) :
    F.toTuple (F.fromTuple k s) x a = Pi.single k (s x a k) := by
  simp only [toTuple, formSingle, F.fromTuple_sec s (F.mem x)]
  congr 1
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [valueForm, coordinate, ContinuousAlternatingMap.sum_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, LinearMap.coe_toContinuousLinearMap',
    Basis.coord_apply, map_sum, map_smul, Basis.repr_self]
  simp [Finsupp.single_apply]
  exact congrArg (fun w : Fin (finrank ℝ E) → FormsAt 3 x => w a k v) (F.flatFrames.act_self x (s x))

end AdjointFrames

end Gauge.AxelrodSinger

end
