/-
Forms of an invariant bundle on the manifold over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Bundle

/-!
# Forms of an invariant bundle

An invariant bundle on the manifold over an orbifold is a bundle over the orbifold, whose fibre at a
point is that over the chosen point.  So sections and one-forms over the orbifold are those of the
invariant bundle, in other frames.  Their covariant derivatives, exterior derivatives and
divergences and the curvatures of connections agree.

## Main definitions

* `FurtherProofs.Orbifold.pullSection`, `FurtherProofs.Orbifold.pullForm`: the sections and the
  one-forms of an invariant bundle which belong to those over the orbifold.

## Main results

* `FurtherProofs.Orbifold.IsInvariant.isBundleMap`: the change of frames.
* `FurtherProofs.Orbifold.IsInvariant.isSmooth_forms_quaternionBundle`: smooth one-forms.
* `FurtherProofs.Orbifold.IsInvariant.pullForm_covForm`,
  `FurtherProofs.Orbifold.IsInvariant.covExtDeriv_quaternionBundle`,
  `FurtherProofs.Orbifold.IsInvariant.covDivergence_quaternionBundle`,
  `FurtherProofs.Orbifold.IsInvariant.curvature_quaternionBundle`: their derivatives.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap formMap_apply formMap_apply_eq sum_mul_smul
  transpose_mul_of_mem)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace InvariantMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : InstantonKnot.MetricFrame I (Cover I X) n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The section of an invariant bundle which belongs to a section over the orbifold. -/
def pullSection (U : Move I X → Cover I X → V ≃ₗᵢ[ℝ] V) (f : X → V) (y : Cover I X) : V :=
  U (base y) (lift (proj y)) (f (proj y))

/-- The one-form with values in an invariant bundle which belongs to one over the orbifold. -/
def pullForm (hT : ∀ m : Move I X, T.IsIsometry T (move m))
    (U : Move I X → Cover I X → V ≃ₗᵢ[ℝ] V) (a : X → PiLp 2 fun _ : Fin n => V) (y : Cover I X) :
    PiLp 2 fun _ : Fin n => V :=
  WithLp.toLp 2 fun i => U (base y) (lift (proj y)) (∑ l, spin hT (base y) y l i • a (proj y) l)

/-- The matrices of the changes of frames are orthogonal. -/
private theorem spin_mul_transpose (hT : ∀ m : Move I X, T.IsIsometry T (move m)) (y : Cover I X) :
    spin hT (base y) y * (spin hT (base y) y)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (spin_mem hT (base y) y)).1

/-- A one-form of an invariant bundle in the frames over the orbifold. -/
theorem formMap_pullForm (hT : ∀ m : Move I X, T.IsIsometry T (move m))
    (U : Move I X → Cover I X → V ≃ₗᵢ[ℝ] V) (a : X → PiLp 2 fun _ : Fin n => V) (y : Cover I X) :
    formMap (spin hT (base y) y) ((U (base y) (lift (proj y))).symm : V →L[ℝ] V)
      (pullForm hT U a y) = a (proj y) := by
  refine PiLp.ext fun i => (formMap_apply _ _ _ i).trans ?_
  simp only [pullForm, LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.symm_apply_apply]
  refine (sum_mul_smul (spin hT (base y) y) (spin hT (base y) y)ᵀ _ i).symm.trans ?_
  rw [spin_mul_transpose]
  simp [Matrix.one_apply]

/-- A one-form over the orbifold in the frames of the invariant bundle. -/
theorem pullForm_eq_formMap (hT : ∀ m : Move I X, T.IsIsometry T (move m))
    (U : Move I X → Cover I X → V ≃ₗᵢ[ℝ] V) (a : X → PiLp 2 fun _ : Fin n => V) (y : Cover I X) :
    pullForm hT U a y = formMap (spin hT (base y) y)⁻¹ (U (base y) (lift (proj y)) : V →L[ℝ] V)
      (a (proj y)) := by
  rw [Matrix.inv_eq_right_inv (spin_mul_transpose hT y)]
  exact PiLp.ext fun i => (formMap_apply_eq (spin hT (base y) y)ᵀ _ (a (proj y)) i).symm

/-- The changes of frames keep the orientation. -/
theorem isPositive_coverFrame (hT : ∀ m : Move I X, T.IsIsometry T (move m)) :
    (coverFrame hT).IsPositive T (.refl (Cover I X)) :=
  ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun y _ => ⟨spin hT (base y) y, by
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (spin_mem hT _ y)).2]
    exact one_pos, fun i => congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y =>
      L ((coverFrame hT).frame i y)) mfderiv_id⟩⟩

namespace IsInvariant

variable {hT : ∀ m : Move I X, T.IsIsometry T (move m)} {F : InstantonKnot.QuaternionBundle T}
  {U : Move I X → Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : IsInvariant hT F.toMetricBundle U)
  (hmul : ∀ m y p q, U m y (p * q) = U m y p * U m y q) {f : X → ℍ[ℝ]}
  {a b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : X}

include hU in
theorem pullSection_lift (f : X → ℍ[ℝ]) (x : X) : pullSection U f (lift x : Cover I X) = f x := by
  rw [pullSection, proj_lift, hU.apply_lift]

include hU in
theorem pullForm_lift (a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : X) :
    pullForm hT U a (lift x : Cover I X) = a x := by
  rw [pullForm, proj_lift, spin_base_lift]
  simp only [hU.apply_lift]
  exact PiLp.ext fun i => by simp [Matrix.one_apply]

/-- The bundle on the manifold over the orbifold is the invariant bundle in other frames. -/
theorem isBundleMap : (hU.quaternionBundle hmul).onCover.IsBundleMap F (.refl (Cover I X))
    (fun y => U (base y) (lift (proj y))) (fun y => spin hT (base y) y) 0 where
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  mfderiv_frame {y} i _ := congrArg
    (fun L : TangentSpace I y →L[ℝ] TangentSpace I y => L ((coverFrame hT).frame i y)) mfderiv_id
  map_mul y := hmul _ _
  isCovered := InstantonKnot.MetricBundle.isCovered_of_forall fun φ y _ hφ =>
    hU.isSmoothAt_cover.2 hφ
  re_eq_zero _ _ := rfl
  deriv_comp {y φ} i _ hφ := (hU.deriv_cover hφ i).trans (by simp [Ring.lie_def])

theorem isSmooth_quaternionBundle :
    (hU.quaternionBundle hmul).IsSmooth f ↔ F.IsSmooth (pullSection U f) :=
  hU.isSmooth_metricBundle

theorem isSmooth_forms_quaternionBundle :
    (hU.quaternionBundle hmul).forms.IsSmooth a ↔ F.forms.IsSmooth (pullForm hT U a) := by
  have h := hU.isBundleMap hmul
  refine ⟨fun ha => InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => ?_,
    fun ha => InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => ?_⟩
  · exact ((h.symm (isPositive_coverFrame hT)).isSmoothAt_form (mem_univ y)
      (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt ha y)).congr_of_eventuallyEq
        (.of_forall fun z => pullForm_eq_formMap hT U a z)
  · exact (h.isSmoothAt_form (mem_univ y) (ha.isSmoothAt y)).congr_of_eventuallyEq
      (.of_forall fun z => (formMap_pullForm hT U a z).symm)

/-- **Covariant divergences.** -/
theorem covDivergence_quaternionBundle (hb : (hU.quaternionBundle hmul).forms.IsSmooth b) (x : X) :
    (hU.quaternionBundle hmul).covDivergence a b x =
      F.covDivergence (pullForm hT U a) (pullForm hT U b) (lift x) := by
  have h := (hU.isBundleMap hmul).divergence_eq (fun y _ => spin_mem hT _ y) (mem_univ (lift x))
    (((hU.isSmooth_forms_quaternionBundle hmul).1 hb).isDiffAt (lift x))
  rw [QuaternionBundle.covDivergence, InstantonKnot.QuaternionBundle.covDivergence,
    hU.pullForm_lift, hU.pullForm_lift]
  refine congrArg (· + _) ((congrArg (fun A => (hU.quaternionBundle hmul).onCover.divergence A
    (lift x)) (funext fun y => formMap_pullForm hT U b y)).symm.trans (h.trans ?_))
  rw [proj_lift, sub_eq_iff_eq_add, LinearIsometryEquiv.symm_apply_eq, hU.apply_lift]
  simp [Ring.lie_def]

variable [I.Boundaryless]

/-- **Covariant derivatives.** -/
theorem pullForm_covForm (hf : (hU.quaternionBundle hmul).IsSmooth f) :
    pullForm hT U ((hU.quaternionBundle hmul).covForm a f) =
      F.covForm (pullForm hT U a) (pullSection U f) := by
  refine funext fun y => PiLp.ext fun i => ?_
  set B := spin hT (base y) y
  set W := U (base y) (lift (proj y))
  have h1 (l : Fin n) : (hU.quaternionBundle hmul).covForm a f (proj y) l =
      W.symm (∑ j, B l j • F.deriv j (pullSection U f) y) + ⁅a (proj y) l, f (proj y)⁆ := by
    have h2 := hU.deriv_cover (((hU.isSmooth_quaternionBundle hmul).1 hf).isDiffAt y) l
    have h3 : (fun z => (U (base z) (lift (proj z))).symm (pullSection U f z)) = f ∘ proj :=
      funext fun z => LinearIsometryEquiv.symm_apply_apply _ _
    rw [h3] at h2
    exact congrArg (· + ⁅a (proj y) l, f (proj y)⁆)
      ((congrFun (MetricBundle.IsSmooth.deriv_comp_proj hf l) y).trans h2)
  show W (∑ l, B l i • (hU.quaternionBundle hmul).covForm a f (proj y) l) =
    F.deriv i (pullSection U f) y + ⁅W (∑ l, B l i • a (proj y) l), W (f (proj y))⁆
  simp only [h1, smul_add, Finset.sum_add_distrib, map_add]
  congr 1
  · rw [map_sum]
    simp only [map_smul, LinearIsometryEquiv.apply_symm_apply]
    refine (sum_mul_smul Bᵀ B (fun j => F.deriv j (pullSection U f) y) i).symm.trans ?_
    rw [transpose_mul_of_mem (spin_mem hT _ y)]
    simp [Matrix.one_apply]
  · simp only [Ring.lie_def, ← hmul, ← map_sub, W]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub,
      Finset.sum_sub_distrib]

/-- **Curvatures.** -/
theorem curvature_quaternionBundle (ha : (hU.quaternionBundle hmul).forms.IsSmooth a)
    (i j : Fin n) (x : X) : (hU.quaternionBundle hmul).curvature a i j x =
      F.curvature (pullForm hT U a) i j (lift x) := by
  have h := (hU.isBundleMap hmul).curvature_eq (fun y _ => spin_mem hT _ y) (mem_univ (lift x))
    (((hU.isSmooth_forms_quaternionBundle hmul).1 ha).isDiffAt (lift x)) i j
  refine (congrArg (fun A => (hU.quaternionBundle hmul).onCover.curvature A i j (lift x))
    (funext fun y => (add_zero _).trans (formMap_pullForm hT U a y))).symm.trans (h.trans ?_)
  rw [spin_base_lift, proj_lift, LinearIsometryEquiv.symm_apply_eq, hU.apply_lift]
  simp [Matrix.one_apply]

/-- **Covariant exterior derivatives.** -/
theorem covExtDeriv_quaternionBundle (hb : (hU.quaternionBundle hmul).forms.IsSmooth b)
    (i j : Fin n) (x : X) : (hU.quaternionBundle hmul).covExtDeriv a b i j x =
      F.covExtDeriv (pullForm hT U a) (pullForm hT U b) i j (lift x) := by
  have h1 := hU.curvature_quaternionBundle hmul hb i j x
  have h2 := hU.curvature_quaternionBundle hmul MetricBundle.isSmooth_zero i j x
  have h3 : pullForm hT U (0 : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) = 0 :=
    funext fun y => PiLp.ext fun i => by simp [pullForm]
  rw [h3] at h2
  rw [QuaternionBundle.curvature_eq (hb.isDiffAt x), InstantonKnot.QuaternionBundle.curvature_eq
    (((hU.isSmooth_forms_quaternionBundle hmul).1 hb).isDiffAt (lift x)), h2, hU.pullForm_lift,
    add_left_inj, add_right_inj] at h1
  rw [QuaternionBundle.covExtDeriv, InstantonKnot.QuaternionBundle.covExtDeriv, h1,
    hU.pullForm_lift, hU.pullForm_lift]

end IsInvariant

end FurtherProofs.Orbifold
