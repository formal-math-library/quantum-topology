/-
Maps of bundles over isometries of four-orbifolds carry the deformation operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Transfer
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapCurvature

/-!
# Maps of bundles and the deformation operator

Let an isomorphism of two bundles of quaternion algebras be given over an isometry of orbifolds.
Then the linearised equations of anti-self-duality with gauge fixing correspond in dimension four.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.covExtDeriv_eq`: covariant exterior
  derivatives.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.deformation_eq`: the linearised equations.
-/

open scoped Manifold ContDiff Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap formMap_apply formMap_apply_eq sum_lie_formMap)
open FurtherProofs.PropertyP (valueTurn)

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X}
  {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : X'}

/-- **Covariant exterior derivatives correspond.** -/
theorem covExtDeriv_eq {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {B : X' → Matrix (Fin n) (Fin n) ℝ}
    {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {A a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F'.IsBundleMap F j U B b)
    (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (hx : x ∈ j.source)
    (hA : F.forms.IsDiffAt A (j x)) (ha : F.forms.IsDiffAt a (j x)) (i m : Fin n) :
    F'.covExtDeriv (fun y => formMap (B y) (U y).symm (A (j y)) + b y)
        (fun y => formMap (B y) (U y).symm (a (j y))) i m x =
      (U x).symm (∑ k, ∑ l, (B x i k * B x m l) • F.covExtDeriv A a k l (j x)) := by
  have hA' : F'.forms.IsDiffAt (fun y => formMap (B y) (U y).symm (A (j y)) + b y) x :=
    (h.isFibreMap_forms.isDiffAt hx hA).add (h.isSmoothAt_shift hx).isDiffAt
  have ha' := h.isFibreMap_forms.isDiffAt hx ha
  have h1 := h.curvature_eq hB hx (hA.add ha) i m
  have h2 : (fun y => formMap (B y) ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j y) + a (j y)) + b y) =
      fun y => (formMap (B y) (U y).symm (A (j y)) + b y) + formMap (B y) (U y).symm (a (j y)) :=
    funext fun y => (congrArg (· + _) (map_add _ _ _)).trans (add_right_comm _ _ _)
  have h3 (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
    (U x).injective (by simp [h.map_mul])
  have h4 : ⁅formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a (j x)) i,
      formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a (j x)) m⁆ =
      (U x).symm (∑ k, ∑ l, (B x i k * B x m l) • ⁅a (j x) k, a (j x) l⁆) := by
    rw [formMap_apply_eq, formMap_apply_eq, Ring.lie_def, ← h3, ← h3, ← map_sub]
    congr 1
    simp only [Ring.lie_def, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul_sum,
      smul_mul_smul_comm]
    congr 1
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [h2, curvature_add hA' ha', h.curvature_eq hB hx hA, h4] at h1
  simp only [curvature_add hA ha, smul_add, Finset.sum_add_distrib, map_add] at h1
  exact add_left_cancel (add_right_cancel h1)

variable {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {B : X' → Matrix (Fin 4) (Fin 4) ℝ}
  {b : X' → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {A a : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- **The deformation operators correspond.** -/
theorem deformation_eq (h : F'.IsBundleMap F j U B b)
    (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hx : x ∈ j.source)
    (hA : F.forms.IsDiffAt A (j x)) (ha : F.forms.IsDiffAt a (j x)) :
    F'.deformation (fun y => formMap (B y) (U y).symm (A (j y)) + b y)
        (fun y => formMap (B y) (U y).symm (a (j y))) x =
      formMap (valueTurn (B x)) (U x).symm (F.deformation A a (j x)) := by
  refine PiLp.ext fun i => ?_
  rw [formMap_apply_eq]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [deformation_apply_zero, h.divergence_eq hB hx ha]
    refine Eq.trans ?_ (congrArg (U x).symm (PropertyP.formTurn_valueTurn_zero _ _)).symm
    have h3 (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
      (U x).injective (by simp [h.map_mul])
    rw [deformation_apply_zero, map_add,
      ← sum_lie_formMap (Matrix.mem_specialOrthogonalGroup_iff.1 (hB x hx)).1 h3]
    have h4 (p q r : ℍ[ℝ]) : ⁅p + q, r⁆ = ⁅p, r⁆ + ⁅q, r⁆ := by
      rw [Ring.lie_def, Ring.lie_def, Ring.lie_def, add_mul, mul_add]
      abel
    simp only [PiLp.add_apply, h4, Finset.sum_add_distrib]
    abel
  · rw [deformation_apply_succ]
    refine Eq.trans ?_ (congrArg (U x).symm (PropertyP.formTurn_valueTurn_succ _ _ i)).symm
    refine Eq.trans ?_ (congrArg (U x).symm (PropertyP.selfDual_rotated_eq (hB x hx)
      (F := fun p q => F.covExtDeriv A a p q (j x)) (fun p q => ?_) i))
    · simp only [PropertyP.selfDual, h.covExtDeriv_eq hB hx hA ha, PropertyP.rotated, map_add]
    · simp only [covExtDeriv, MetricBundle.extDeriv]
      abel

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
