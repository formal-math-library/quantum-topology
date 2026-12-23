/-
Metrics and bundles pulled back along local diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union

/-!
# Pull-backs

A metric and a bundle with a connection are pulled back along a local diffeomorphism, for example to
an open submanifold or to a covering.  Where the map is injective it is an identification.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.pull`,
  `FurtherProofs.InstantonKnot.MetricBundle.pull`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.pull`: the pull-backs.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.isIdentification_pull`.
-/

open scoped Manifold ContDiff Topology MeasureTheory
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {j : N → M}

omit [IsManifold I ∞ M] [CompleteSpace E'] [IsManifold I' ∞ N] in
private theorem isInvertible_mfderiv (hj : IsLocalDiffeomorph I' I ∞ j) (x : N) :
    (mfderiv I' I j x).IsInvertible :=
  ⟨hj.mfderivToContinuousLinearEquiv (by simp) x, rfl⟩

/-- A smooth frame pulled back along a local diffeomorphism. -/
theorem isLocalFrameOn_mpullback (hj : IsLocalDiffeomorph I' I ∞ j)
    {e : Fin n → (y : M) → TangentSpace I y} {u : Set M} (he : IsLocalFrameOn I E ∞ e u) :
    IsLocalFrameOn I' E' ∞ (fun i => VectorField.mpullback I' I j (e i)) (j ⁻¹' u) := by
  have h1 (x : N) : ((fun i => VectorField.mpullback I' I j (e i) x) : Fin n → TangentSpace I' x) =
      (hj.mfderivToContinuousLinearEquiv (by simp) x).symm ∘ (e · (j x)) := by
    funext i
    exact congrArg (fun L : TangentSpace I (j x) →L[ℝ] TangentSpace I' x => L (e i (j x)))
      (ContinuousLinearMap.inverse_equiv (hj.mfderivToContinuousLinearEquiv (by simp) x))
  refine ⟨fun {x} hx => ?_, fun {x} hx => ?_, fun i => ?_⟩
  · rw [h1]
    exact (he.linearIndependent hx).map'
      (hj.mfderivToContinuousLinearEquiv (by simp) x).symm.toLinearEquiv.toLinearMap
      (LinearEquiv.ker _)
  · rw [h1, range_comp]
    have h2 := Submodule.map_span
      (hj.mfderivToContinuousLinearEquiv (by simp) x).symm.toLinearEquiv.toLinearMap
      (range (e · (j x)))
    rw [top_le_iff.1 (he.generating hx), Submodule.map_top, LinearEquiv.range] at h2
    exact h2.le
  · exact (he.contMDiffOn i).mpullback_vectorField_preimage hj.contMDiff
      (fun x _ => isInvertible_mfderiv hj x) (by simp)

/-- The metric pulled back along a local diffeomorphism. -/
def MetricFrame.pull (T : MetricFrame I M n) (hj : IsLocalDiffeomorph I' I ∞ j) :
    MetricFrame I' N n where
  frame i := VectorField.mpullback I' I j (T.frame i)
  Index := T.Index
  countable_index := T.countable_index
  source k := j ⁻¹' T.source k
  isOpen_source k := (T.isOpen_source k).preimage hj.contMDiff.continuous
  exists_mem_source x := T.exists_mem_source (j x)
  turn k x := T.turn k (j x)
  turn_mem k x := T.turn_mem k (j x)
  measurable_turn k a b := by
    borelize N
    borelize M
    exact (T.measurable_turn k a b).comp hj.contMDiff.continuous.measurable
  isLocalFrameOn k := by
    refine (isLocalFrameOn_mpullback hj (T.isLocalFrameOn k)).congr fun i x _ => ?_
    rw [VectorField.mpullback_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

variable {T : MetricFrame I M n} (hj : IsLocalDiffeomorph I' I ∞ j)

namespace MetricFrame

theorem mfderiv_frame_pull (i : Fin n) (x : N) :
    mfderiv I' I j x ((T.pull hj).frame i x) = T.frame i (j x) :=
  (isInvertible_mfderiv hj x).self_apply_inverse _

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V} {x : N}

/-- Derivatives along the frames agree. -/
theorem frameDeriv_pull (i : Fin n) (hf : MDifferentiableAt I 𝓘(ℝ, V) f (j x)) :
    frameDeriv (T.pull hj).frame i (fun y => f (j y)) x = frameDeriv T.frame i f (j x) := by
  have h1 := mfderiv_comp x hf (hj.mdifferentiable (by simp) x)
  refine (congrArg (fun L : TangentSpace I' x →L[ℝ] V => L ((T.pull hj).frame i x)) h1).trans ?_
  exact congrArg (mfderiv I 𝓘(ℝ, V) f (j x)) (T.mfderiv_frame_pull hj i x)

/-- Where the local diffeomorphism is injective, it is an identification. -/
theorem isIdentification_pull {e : OpenPartialHomeomorph N M} (he : EqOn e j e.source) :
    (T.pull hj).IsIdentification T e where
  contMDiffOn := hj.contMDiff.contMDiffOn.congr he
  contMDiffOn_symm y hy := by
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ e.source, e x = y := ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
    have h1 : ContMDiffAt I I' ∞ (hj x).localInverse (e x) := by
      rw [he hx]
      exact (hj x).localInverse_contMDiffAt
    refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have h2 : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have h := (e.continuousAt_symm hy).tendsto
      rwa [e.left_inv hx] at h
    filter_upwards [e.open_target.mem_nhds hy, h2.eventually (hj x).localInverse_eventuallyEq_left]
      with z hz hz'
    exact Eq.trans (show e.symm z = _ from hz'.symm)
      (congrArg (hj x).localInverse ((he (e.map_target hz)).symm.trans (e.right_inv hz)))
  mfderiv_frame i x hx := by
    have h1 : e =ᶠ[𝓝 x] j := he.eventuallyEq_of_mem (e.open_source.mem_nhds hx)
    rw [h1.mfderiv_eq, he hx]
    exact T.mfderiv_frame_pull hj i x

end MetricFrame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The bundle pulled back along a local diffeomorphism. -/
def MetricBundle.pull (F : MetricBundle T V) (hj : IsLocalDiffeomorph I' I ∞ j) :
    MetricBundle (T.pull hj) V where
  turn k x := F.turn k (j x)
  measurable_turn k p := by
    borelize N M V
    exact (F.measurable_turn k p).comp hj.contMDiff.continuous.measurable
  contMDiffOn_turn k l p := (F.contMDiffOn_turn k l p).comp hj.contMDiff.contMDiffOn fun _ hx => hx
  form k i x := F.form k i (j x)
  contMDiffOn_form k i p := (F.contMDiffOn_form k i p).comp hj.contMDiff.contMDiffOn fun _ hx => hx
  inner_form k i x := F.inner_form k i (j x)
  turn_form k l i x p hk hl := by
    rw [T.frameDeriv_pull hj i (f := fun y => F.turn k y ((F.turn l y).symm p))
      (((F.contMDiffOn_turn k l p).contMDiffAt (((T.isOpen_source k).inter
        (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩)).mdifferentiableAt (by simp))]
    exact F.turn_form k l i (j x) p hk hl

/-- Where the local diffeomorphism is injective, it identifies the bundles. -/
theorem MetricBundle.isIdentification_pull [FiniteDimensional ℝ V] (F : MetricBundle T V)
    {e : OpenPartialHomeomorph N M} (he : EqOn e j e.source) :
    (F.pull hj).IsIdentification F e :=
  isIdentification_of_gauge (T.isIdentification_pull hj he) id
    (fun _ _ hx hk => (he hx).symm ▸ hk) (fun k _ hx => congrArg (F.turn k) (he hx))
    fun k i _ hx => congrArg (F.form k i) (he hx)

open scoped Quaternion in
/-- The bundle of quaternion algebras pulled back along a local diffeomorphism. -/
def QuaternionBundle.pull (F : QuaternionBundle T) (hj : IsLocalDiffeomorph I' I ∞ j) :
    QuaternionBundle (T.pull hj) where
  __ := F.toMetricBundle.pull hj
  turn_mul k x := F.turn_mul k (j x)
  form_mul k i x := F.form_mul k i (j x)

end FurtherProofs.InstantonKnot
