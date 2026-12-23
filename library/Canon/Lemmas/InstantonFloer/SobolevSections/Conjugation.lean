/-
Gauge transformations on the classes of sections over the cylinder.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Closable

/-!
# Conjugation of classes of sections

Conjugation by a measurable field of unit quaternions is a linear automorphism of the classes of
measurable sections.

## Main definitions

* `SingularInstanton.IsUnitField`: the measurable fields of unit quaternions.
* `SingularInstanton.IsUnitField.conj`: conjugation by such a field on classes.
-/

open scoped Quaternion RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace SingularInstanton

/-- The inverse of a unit quaternion is its conjugate. -/
theorem inv_eq_star {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q⁻¹ = star q := by
  rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hq, one_mul, inv_one, one_smul]

/-- The scalar product of two quaternions conjugated by a unit quaternion. -/
theorem inner_conj {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (x y : ℍ[ℝ]) :
    ⟪q⁻¹ * x * q, q⁻¹ * y * q⟫ = ⟪x, y⟫ := by
  have h : ∀ z : ℍ[ℝ], ‖q⁻¹ * z * q‖ = ‖z‖ := fun z => by simp [norm_inv, hq]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← add_mul, ← mul_add, h, h, h]

/-- The scalar product with a quaternion conjugated by a unit quaternion. -/
theorem inner_conj_right {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (x y : ℍ[ℝ]) :
    ⟪x, q⁻¹ * y * q⟫ = ⟪q * x * q⁻¹, y⟫ := by
  have h0 : q ≠ 0 := fun h => by simp [h] at hq
  have e : x = q⁻¹ * (q * x * q⁻¹) * q := by simp [mul_assoc, h0]
  conv_lhs => rw [e]
  exact inner_conj hq _ _

/-- A measurable field of unit quaternions on the sphere. -/
structure IsUnitField (g : ℍ[ℝ] → ℍ[ℝ]) : Prop where
  norm_eq_one : ∀ x, ‖g x‖ = 1
  measurable : AEStronglyMeasurable
    (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => g (toQuaternion p.2)) cylinderMeasure

/-- The pointwise inner product with a conjugate. -/
theorem valueInner_gaugeConj_right {g : ℍ[ℝ] → ℍ[ℝ]} {η u : PairPath}
    {p : ℝ × EuclideanSpace ℝ (Fin 4)} (hg : ‖g (toQuaternion p.2)‖ = 1) :
    valueInner (valueAt η p) (valueAt (gaugeConj g u) p) =
      valueInner (valueAt (gaugeConj g⁻¹ η) p) (valueAt u p) := by
  simp only [valueInner, valueAt, gaugeConj, inner_conj_right hg, Pi.inv_apply, inv_inv]

namespace IsUnitField

variable {g : ℍ[ℝ] → ℍ[ℝ]} (hg : IsUnitField g)
include hg

theorem ne_zero (x : ℍ[ℝ]) : g x ≠ 0 := fun h => by simpa [h] using hg.norm_eq_one x

protected theorem inv : IsUnitField g⁻¹ where
  norm_eq_one x := by rw [Pi.inv_apply, norm_inv, hg.norm_eq_one, inv_one]
  measurable := by
    have e : (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => g⁻¹ (toQuaternion p.2)) =
        fun p => star (g (toQuaternion p.2)) :=
      funext fun p => inv_eq_star (hg.norm_eq_one _)
    rw [e]
    exact hg.measurable.star

/-- Conjugation keeps measurable paths. -/
theorem measurable_gaugeConj {u : PairPath}
    (hu : AEStronglyMeasurable (valueAt u) cylinderMeasure) :
    AEStronglyMeasurable (valueAt (gaugeConj g u)) cylinderMeasure := by
  have hF : Continuous fun q : ℍ[ℝ] × ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) =>
      (star q.1 * q.2.1 * q.1, fun a => star q.1 * q.2.2 a * q.1) := by fun_prop
  have e : valueAt (gaugeConj g u) = fun p => (star (g (toQuaternion p.2)) * (valueAt u p).1 *
      g (toQuaternion p.2), fun a => star (g (toQuaternion p.2)) * (valueAt u p).2 a *
        g (toQuaternion p.2)) := by
    funext p
    simp only [valueAt, gaugeConj, inv_eq_star (hg.norm_eq_one _)]
  have h := hF.comp_aestronglyMeasurable (hg.measurable.prodMk hu)
  rw [e]
  simpa only using h

/-- Conjugation by the inverse undoes conjugation. -/
theorem gaugeConj_inv_gaugeConj (u : PairPath) :
    gaugeConj g⁻¹ (gaugeConj g u) = u ∧ gaugeConj g (gaugeConj g⁻¹ u) = u := by
  have h := hg.ne_zero
  constructor <;> funext t <;> refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    <;> simp [gaugeConj, mul_assoc, h x]

omit hg in
/-- The class of a conjugate depends on the class. -/
theorem toClass_gaugeConj_congr {u w : PairPath} (h : valueAt u =ᵐ[cylinderMeasure] valueAt w) :
    toClass (gaugeConj g u) = toClass (gaugeConj g w) := by
  refine toClass_congr (h.mono fun p hp => ?_)
  have h1 := congrArg Prod.fst hp
  have h2 := fun a => congrFun (congrArg Prod.snd hp) a
  simp only [valueAt] at h1 h2
  simp only [valueAt, gaugeConj, h1, h2]

theorem isLinearMap_mapClass : IsLinearMap ℝ (mapClass (gaugeConj g)) := by
  have hm : ∀ u : SectionClass, AEStronglyMeasurable (valueAt (ofClass u)) cylinderMeasure :=
    fun u => u.aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun p => (valueAt_ofClass u p).symm)
  have key : ∀ (u w : SectionClass) (c : ℝ), mapClass (gaugeConj g) (u + c • w) =
      mapClass (gaugeConj g) u + c • mapClass (gaugeConj g) w := by
    intro u w c
    rw [mapClass, mapClass, mapClass, ← toClass_add_smul (hg.measurable_gaugeConj (hm u))
      (hg.measurable_gaugeConj (hm w))]
    have e : gaugeConj g (ofClass u) + c • gaugeConj g (ofClass w) =
        gaugeConj g (ofClass u + c • ofClass w) := by
      funext t
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
        simp [gaugeConj, mul_add, add_mul]
    rw [e]
    refine toClass_gaugeConj_congr ?_
    filter_upwards [AEEqFun.coeFn_add u (c • w), AEEqFun.coeFn_smul c w] with p h3 h4
    rw [valueAt_ofClass, h3, Pi.add_apply, h4, Pi.smul_apply, valueAt_add, valueAt_smul,
      Pi.add_apply, Pi.smul_apply, valueAt_ofClass, valueAt_ofClass]
  have h0 : mapClass (gaugeConj g) 0 = 0 := by
    have e := key 0 0 1
    rw [one_smul ℝ (0 : SectionClass), one_smul ℝ (mapClass (gaugeConj g) 0), add_zero] at e
    exact left_eq_add.1 e
  constructor
  · intro u w
    have e := key u w 1
    rwa [one_smul ℝ w, one_smul ℝ (mapClass (gaugeConj g) w)] at e
  · intro c u
    have e := key 0 u c
    rwa [zero_add, h0, zero_add] at e

/-- Conjugation on classes. -/
def conj : SectionClass →ₗ[ℝ] SectionClass := IsLinearMap.mk' _ hg.isLinearMap_mapClass

omit hg in
theorem conj_congr {h : ℍ[ℝ] → ℍ[ℝ]} (hg : IsUnitField g) (hh : IsUnitField h) (e : g = h) :
    hg.conj = hh.conj := by
  subst e
  rfl

/-- The class of a conjugate is the conjugate of the class. -/
theorem conj_toClass (u : PairPath) : hg.conj (toClass u) = toClass (gaugeConj g u) := by
  by_cases hu : AEStronglyMeasurable (valueAt u) cylinderMeasure
  · exact toClass_gaugeConj_congr (valueAt_ofClass_toClass hu)
  · have hc : ¬ AEStronglyMeasurable (valueAt (gaugeConj g u)) cylinderMeasure := fun h => hu <| by
      have e := hg.inv.measurable_gaugeConj h
      rwa [(hg.gaugeConj_inv_gaugeConj u).1] at e
    rw [toClass, toClass, dif_neg hu, dif_neg hc, map_zero]

/-- The values of the conjugate of a class. -/
theorem valueAt_conj (u : SectionClass) :
    valueAt (ofClass (hg.conj u)) =ᵐ[cylinderMeasure] valueAt (gaugeConj g (ofClass u)) := by
  have e : hg.conj u = toClass (gaugeConj g (ofClass u)) := by
    rw [← hg.conj_toClass, toClass_ofClass]
  rw [e]
  refine valueAt_ofClass_toClass (hg.measurable_gaugeConj ?_)
  exact u.aestronglyMeasurable.congr
    (Filter.Eventually.of_forall fun p => (valueAt_ofClass u p).symm)

theorem conj_inv_conj (u : SectionClass) :
    hg.inv.conj (hg.conj u) = u ∧ hg.conj (hg.inv.conj u) = u := by
  constructor <;> conv_lhs => rw [← toClass_ofClass u, conj_toClass, conj_toClass]
  · rw [(hg.gaugeConj_inv_gaugeConj _).1, toClass_ofClass]
  · rw [(hg.gaugeConj_inv_gaugeConj _).2, toClass_ofClass]

/-- The integral against a section over the cylinder after conjugation. -/
theorem integralAgainst_gaugeConj (η u : PairPath) :
    integralAgainst η (gaugeConj g u) = integralAgainst (gaugeConj g⁻¹ η) u :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ =>
    valueInner_gaugeConj_right (hg.norm_eq_one _))

end IsUnitField

end SingularInstanton
