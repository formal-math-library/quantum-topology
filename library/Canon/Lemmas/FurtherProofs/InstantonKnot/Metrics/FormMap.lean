/-
One-forms with values in isomorphic bundles, for two Riemannian metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Polar

/-!
# One-forms in other frames

Let a manifold carry two Riemannian metrics and isomorphic bundles.  A one-form with values in the
first bundle has other components in the frames of the second metric, and its values are carried to
the second bundle.

## Main definition

* `FurtherProofs.InstantonKnot.formMap A U`: the change of one-forms at a point.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsCovered.isSmooth_formMap`: smooth one-forms go to
  smooth ones.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {n : ℕ} {V W Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The matrix `A` acting on the components of a one-form, and the linear map `U` on its values. -/
def formMap (A : Matrix (Fin n) (Fin n) ℝ) (U : V →L[ℝ] W) :
    (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => W :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => W).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => ∑ l, A i l • U ∘L PiLp.proj 2 (fun _ : Fin n => V) l

theorem formMap_apply (A : Matrix (Fin n) (Fin n) ℝ) (U : V →L[ℝ] W) (a : PiLp 2 fun _ : Fin n => V)
    (i : Fin n) : formMap A U a i = ∑ l, A i l • U (a l) := by
  simp [formMap]

theorem formMap_formMap (A B : Matrix (Fin n) (Fin n) ℝ) (U : W →L[ℝ] Z) (U' : V →L[ℝ] W)
    (a : PiLp 2 fun _ : Fin n => V) :
    formMap A U (formMap B U' a) = formMap (A * B) (U ∘L U') a := by
  ext i : 1
  simp only [formMap_apply, map_sum, map_smul, sum_mul_smul, ContinuousLinearMap.comp_apply]

@[simp]
theorem formMap_one_id : formMap (1 : Matrix (Fin n) (Fin n) ℝ) (.id ℝ V) = .id ℝ _ := by
  ext a i
  simp [formMap_apply, Matrix.one_apply]

/-- The size of the change of a one-form. -/
theorem norm_formMap_le {A : Matrix (Fin n) (Fin n) ℝ} {U : V →L[ℝ] W} {C C' : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j, |A i j| ≤ C) (hU : ‖U‖ ≤ C') : ‖formMap A U‖ ≤ √n * (n * (C * C')) := by
  have hC' : 0 ≤ C' := (norm_nonneg U).trans hU
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  rw [mul_assoc]
  refine MetricBundle.norm_le_of_forall (by positivity) fun i => ?_
  rw [formMap_apply]
  refine (norm_sum_le_of_le (n := fun _ => C * (C' * ‖a‖)) _ fun j _ => ?_).trans_eq
    (by simp; ring)
  rw [norm_smul]
  exact mul_le_mul (hA i j) ((U.le_of_opNorm_le hU _).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le a j) hC')) (norm_nonneg _) hC

/-- The one-form with one component. -/
private def slot (n : ℕ) (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (i : Fin n) :
    W →L[ℝ] PiLp 2 fun _ : Fin n => W :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => W).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin n => W) i

private theorem slot_apply (i j : Fin n) (w : W) : slot n W i w j = if j = i then w else 0 := by
  simp [slot]

/-- Fields of linear maps to one-forms are measurable if their components are. -/
theorem stronglyMeasurable_toForm {X : Type*} [MeasurableSpace X]
    {Q : X → V →L[ℝ] PiLp 2 fun _ : Fin n => W}
    {R : Fin n → X → V →L[ℝ] W} (hR : ∀ i, StronglyMeasurable (R i))
    (h : ∀ x a i, Q x a i = R i x a) : StronglyMeasurable Q := by
  have h1 : Q = fun x => ∑ i, slot n W i ∘L R i x := by
    funext x
    ext a j
    simp [h, slot_apply, WithLp.ofLp_sum]
  rw [h1]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (ContinuousLinearMap.compL ℝ V W _ (slot n W i)).continuous.comp_stronglyMeasurable (hR i)

/-- The change of one-forms is measurable. -/
theorem stronglyMeasurable_formMap {X : Type*} [MeasurableSpace X]
    {A : X → Matrix (Fin n) (Fin n) ℝ}
    {U : X → V →L[ℝ] W} (hA : ∀ i j, StronglyMeasurable fun x => A x i j)
    (hU : StronglyMeasurable U) : StronglyMeasurable fun x => formMap (A x) (U x) := by
  refine stronglyMeasurable_toForm (R := fun i x =>
    ∑ l, A x i l • U x ∘L PiLp.proj 2 (fun _ : Fin n => V) l) (fun i => ?_) fun x a i => by
      rw [formMap_apply]
      simp
  exact Finset.stronglyMeasurable_fun_sum _ fun l _ => (hA i l).smul
    ((ContinuousLinearMap.compL ℝ (PiLp 2 fun _ : Fin n => V) V W).flip
      (PiLp.proj 2 (fun _ : Fin n => V) l) |>.continuous.comp_stronglyMeasurable hU)

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T T' : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {U : M → V ≃ₗᵢ[ℝ] V} {S : M → Matrix (Fin n) (Fin n) ℝ}

omit [CompleteSpace E] in
/-- Isomorphisms of bundles are measurable. -/
theorem MetricBundle.IsCovered.stronglyMeasurable [MeasurableSpace M] [BorelSpace M]
    (hU : F.IsCovered F' (.refl M) U) : StronglyMeasurable fun x => (U x : V →L[ℝ] V) := by
  let b := stdOrthonormalBasis ℝ V
  have h1 : (fun x => (U x : V →L[ℝ] V)) =
      fun x => ∑ j, (innerSL ℝ (b j)).smulRight (U x (b j)) := by
    funext x
    ext v
    conv_lhs => rw [← b.sum_repr' v]
    simp
  rw [h1]
  refine Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
  obtain ⟨w, hw, h2⟩ := measurable_of_isCovered hU (b j)
  have h3 : (fun x => U x (b j)) = w := funext fun x => (h2 x (mem_univ x)).symm
  borelize V
  rw [← BorelSpace.measurable_eq (α := M)] at hw
  exact (ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (b j))).continuous.comp_stronglyMeasurable
    (h3 ▸ hw.stronglyMeasurable)

/-- **Smooth one-forms for two metrics** and isomorphic bundles. -/
theorem MetricBundle.IsCovered.isSmooth_formMap (hU : F.IsCovered F' (.refl M) U)
    (hS : ∀ i x, T'.frame i x = ∑ l, S x i l • T.frame l x) {a : M → PiLp 2 fun _ : Fin n => V}
    (ha : F.forms.IsSmooth a) : F'.forms.IsSmooth fun x => formMap (S x) (U x) (a x) := by
  refine isSmooth_iff.2 fun x => ?_
  have hk := T.mem_source_index x
  have hm := T'.mem_source_index x
  set k := T.index x
  set m := T'.index x
  have h1 : ∀ᶠ y in 𝓝 x, T'.pushMatrix T (.refl M) k m y =
      T'.turn m y * S y * (T.turn k y).transpose := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with y hy
    refine MetricFrame.pushMatrix_eq m hy fun i => ?_
    refine Eq.trans ?_ (hS i y)
    exact congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y => L (T'.frame i y)) mfderiv_id
  have h2 (i q : Fin n) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y => T'.pushMatrix T (.refl M) k m y i q) x :=
    (MetricFrame.contMDiffOn_pushMatrix contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn
      k m i q).contMDiffAt (((OpenPartialHomeomorph.refl M).isOpen_inter_preimage_symm
        (T'.isOpen_source m)).inter (T.isOpen_source k) |>.mem_nhds ⟨⟨mem_univ x, hm⟩, hk⟩)
  have h3 : ContMDiffAt I 𝓘(ℝ, PiLp 2 fun _ : Fin n => V) ∞ (fun y => WithLp.toLp 2 fun i =>
      ∑ q, T'.pushMatrix T (.refl M) k m y i q • F.readMap F' (.refl M) U m k y
        (F.forms.read k a y q)) x := by
    refine (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp _
      (contMDiffAt_pi_space.2 fun i => contMDiffAt_finsetSum fun q _ => (h2 i q).smul
        ((hU m k x (mem_univ x) hm hk).clm_apply ?_))
    exact (PiLp.proj 2 (fun _ : Fin n => V) q :
      (PiLp 2 fun _ : Fin n => V) →L[ℝ] V).contMDiff.contMDiffAt.comp _ (ha.contMDiffAt hk)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [h1] with y hy
  ext i : 1
  have h4 (q : Fin n) : F.readMap F' (.refl M) U m k y (F.forms.read k a y q) =
      ∑ l, T.turn k y q l • F'.turn m y (U y (a y l)) := by
    have h5 : F.forms.read k a y q = ∑ l, T.turn k y q l • F.turn k y (a y l) := rfl
    rw [h5, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul]
    exact congrArg (fun v => T.turn k y q l • F'.turn m y (U y v)) ((F.turn k y).symm_apply_apply _)
  have h6 : F'.forms.read m (fun x => formMap (S x) (U x) (a x)) y i =
      ∑ j, T'.turn m y i j • F'.turn m y (formMap (S y) (U y) (a y) j) := rfl
  refine h6.trans ?_
  show _ = ∑ q, T'.pushMatrix T (.refl M) k m y i q • F.readMap F' (.refl M) U m k y
    (F.forms.read k a y q)
  simp only [hy, h4]
  rw [← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem k y), mul_one,
    sum_mul_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [formMap_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ => map_smul _ _ _

end FurtherProofs.InstantonKnot
