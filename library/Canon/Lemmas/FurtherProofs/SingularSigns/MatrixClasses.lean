/-
Fields of matrices on classes of sections over a part of the cylinder over the three-sphere.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.NormFrames

/-!
# Fields of matrices on classes of sections

Over an open part of `ℝ × S³` a smooth field of matrices acts on the components of sections, and so
on the classes of measurable sections.  The transposed matrices keep the smooth sections with
compact support.  So forms which integrate against such sections are carried to such forms.

## Main definition

* `SingularInstanton.SobolevData.matrixClass S M`: the action of the matrices `M` on classes of
  sections.  Its values vanish outside the part.

## Main results

* `SingularInstanton.SobolevData.IsSmoothPart.comp_matrixClass_mem`: the forms are kept.
* `SingularInstanton.SobolevData.matrixClass_eq`,
  `SingularInstanton.SobolevData.toClass_applyMatrix`: the action on sections over the part and on
  smooth sections with compact support.
-/

open scoped Quaternion Matrix RealInnerProductSpace
open MeasureTheory Set

noncomputable section

namespace SingularInstanton.SobolevData

open FurtherProofs.InstantonKnot (IsSmoothOver)

/-- The matrix `A` on the components of a value. -/
private def turn (A : Matrix (Fin 4) (Fin 4) ℝ) (z : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) :=
  (A 0 0 • z.1 + ∑ l : Fin 3, A 0 l.succ • z.2 l,
    fun k => A k.succ 0 • z.1 + ∑ l : Fin 3, A k.succ l.succ • z.2 l)

private theorem continuous_turn :
    Continuous fun z : (Fin 4 → Fin 4 → ℝ) × ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) => turn z.1 z.2 := by
  unfold turn
  fun_prop

private theorem turn_zero (A : Matrix (Fin 4) (Fin 4) ℝ) : turn A 0 = 0 := by
  simp [turn, Prod.ext_iff, funext_iff]

private theorem valueInner_turn (A : Matrix (Fin 4) (Fin 4) ℝ) (y z : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    valueInner (turn Aᵀ y) z = valueInner y (turn A z) := by
  simp only [valueInner, turn, Matrix.transpose_apply, inner_add_left, inner_add_right, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  ring

variable {S : SobolevData} {M : Gram4}

/-- **A field of matrices on classes of sections**.  Its values vanish outside the open part. -/
def matrixClass (S : SobolevData) (M : Gram4) : SectionClass → SectionClass :=
  mapClass fun u t => restrict (S.slice t) (applyMatrix (M t) (u t))

private theorem valueAt_restrict (u : SectionClass) (p : ℝ × EuclideanSpace ℝ (Fin 4)) :
    valueAt (fun t => restrict (S.slice t) (applyMatrix (M t) (ofClass u t))) p =
      S.part.indicator (fun p => turn (M p.1 (toQuaternion p.2)) (u p)) p := by
  by_cases hp : p ∈ S.part
  · rw [indicator_of_mem hp, ← valueAt_ofClass]
    exact Prod.ext (indicator_of_mem (s := S.slice p.1) hp _)
      (funext fun a => indicator_of_mem (s := S.slice p.1) hp _)
  · rw [indicator_of_notMem hp]
    exact Prod.ext (indicator_of_notMem (s := S.slice p.1) hp _)
      (funext fun a => indicator_of_notMem (s := S.slice p.1) hp _)

/-- On sections over the open part the matrices are applied to a representative. -/
theorem matrixClass_eq {u : SectionClass} (hu : S.IsSupported u) :
    S.matrixClass M u = mapClass (fun u t => applyMatrix (M t) (u t)) u := by
  refine toClass_congr ?_
  filter_upwards [hu] with p hp
  rw [valueAt_restrict]
  refine Eq.trans ?_ (congrArg (turn (M p.1 (toQuaternion p.2))) (valueAt_ofClass u p).symm)
  by_cases hV : p ∈ S.part
  · exact indicator_of_mem hV _
  · rw [hp hV, turn_zero]
    exact indicator_of_notMem hV _

/-- The matrices on the class of a smooth section with compact support. -/
theorem toClass_applyMatrix {φ : PairPath} (hφ : φ ∈ S.testSections) :
    toClass (fun t => applyMatrix (M t) (φ t)) =
      mapClass (fun u t => applyMatrix (M t) (u t)) (toClass φ) := by
  refine toClass_congr ?_
  filter_upwards [valueAt_ofClass_toClass (aestronglyMeasurable_of_test hφ)] with p hp
  exact congrArg (turn (M p.1 (toQuaternion p.2))) hp.symm

namespace IsSmoothPart

variable (h : S.IsSmoothPart) (hM : ∀ i j, IsSmoothOver S.slice fun t x => M t x i j)
include h hM

private theorem aestronglyMeasurable (u : SectionClass) : AEStronglyMeasurable
    (valueAt fun t => restrict (S.slice t) (applyMatrix (M t) (ofClass u t))) cylinderMeasure := by
  have h1 : AEStronglyMeasurable (fun (p : ℝ × EuclideanSpace ℝ (Fin 4)) i j =>
      M p.1 (toQuaternion p.2) i j) (cylinderMeasure.restrict S.part) :=
    ContinuousOn.aestronglyMeasurable (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      h.continuousOn (hM i j)) h.measurableSet
  have h2 := continuous_turn.comp_aestronglyMeasurable
    (h1.prodMk (u.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
  exact ((aestronglyMeasurable_indicator_iff h.measurableSet).2 h2).congr
    (.of_forall fun p => (valueAt_restrict u p).symm)

/-- **The forms** which integrate against smooth sections with compact support are kept. -/
theorem comp_matrixClass_mem {q : SectionClass → ℝ} (hq : q ∈ S.forms) :
    (fun u => q (S.matrixClass M u)) ∈ S.forms := by
  obtain ⟨_, ⟨η, hη, rfl⟩, rfl⟩ := hq
  refine ⟨_, ⟨_, applyMatrix_mem_testSections h.isOpen (C := fun t x => (M t x)ᵀ)
    (fun i j => hM j i) hη, rfl⟩, funext fun u => ?_⟩
  refine (integralAgainst_eq _ _).trans (Eq.trans ?_ (integralAgainst_eq _ _).symm)
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toClass (h.aestronglyMeasurable hM u)] with p hp
  have h1 : valueAt (ofClass (S.matrixClass M u)) p =
      S.part.indicator (fun p => turn (M p.1 (toQuaternion p.2)) (u p)) p :=
    (valueAt_ofClass _ p).trans (hp.trans (valueAt_restrict u p))
  rw [h1, valueAt_ofClass]
  by_cases hV : p ∈ S.part
  · rw [indicator_of_mem hV]
    exact (valueInner_turn _ _ _).symm
  · obtain ⟨-, -, -, K, -, hKV, h0⟩ := hη
    have h2 := h0 p.1 (toQuaternion p.2) fun h3 => hV (hKV _ h3)
    rw [indicator_of_notMem hV]
    simp [valueAt, valueInner, applyMatrix, h2.1, h2.2]

end IsSmoothPart

end SingularInstanton.SobolevData
