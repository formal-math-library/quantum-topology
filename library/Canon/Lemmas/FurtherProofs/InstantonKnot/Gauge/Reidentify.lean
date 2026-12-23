/-
The same bundle with other identifications of the fibres.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedForms

/-!
# Other identifications of the fibres

The fibres of a metric bundle are identified with one space.  Isometries of this space which depend
on the point, and need not be continuous, change the identifications, but not the bundle: the smooth
sections and their covariant derivatives stay the same.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.reidentify`: the bundle with other identifications.
* `FurtherProofs.InstantonKnot.QuaternionBundle.conjugated`: conjugation by a section of norm one.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.deriv_reidentify`,
  `FurtherProofs.InstantonKnot.MetricBundle.forms_deriv_reidentify`: the covariant derivatives.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace twistForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The same bundle with other identifications of the fibres. -/
def reidentify (F : MetricBundle T V) (U : M → V ≃ₗᵢ[ℝ] V)
    (hU : ∀ k p, @Measurable M V (borel M) (borel V) fun x => F.turn k x ((U x).symm p)) :
    MetricBundle T V where
  turn k x := (U x).symm.trans (F.turn k x)
  measurable_turn := hU
  contMDiffOn_turn k l p := (F.contMDiffOn_turn k l p).congr fun x _ => by simp
  form := F.form
  contMDiffOn_form := F.contMDiffOn_form
  inner_form := F.inner_form
  turn_form k l i x p hk hl := by simpa using F.turn_form k l i x p hk hl

variable {F : MetricBundle T V} {U : M → V ≃ₗᵢ[ℝ] V}
  (hU : ∀ k p, @Measurable M V (borel M) (borel V) fun x => F.turn k x ((U x).symm p))

theorem read_reidentify (k : T.Index) (f : M → V) :
    (F.reidentify U hU).read k (fun x => U x (f x)) = F.read k f :=
  funext fun x => congrArg (F.turn k x) ((U x).symm_apply_apply (f x))

/-- The smooth sections are the same. -/
theorem isSmoothAt_reidentify {f : M → V} {x : M} :
    (F.reidentify U hU).IsSmoothAt (fun x => U x (f x)) x ↔ F.IsSmoothAt f x := by
  rw [IsSmoothAt, read_reidentify]
  rfl

/-- The covariant derivatives are the same. -/
theorem deriv_reidentify (i : Fin n) (f : M → V) (x : M) :
    (F.reidentify U hU).deriv i (fun y => U y (f y)) x = U x (F.deriv i f x) := by
  have h : (F.reidentify U hU).deriv i (fun y => U y (f y)) x =
      U x ((F.turn (T.index x) x).symm (frameDeriv T.frame i
        ((F.reidentify U hU).read (T.index x) fun y => U y (f y)) x + F.form (T.index x) i x
          ((F.reidentify U hU).read (T.index x) (fun y => U y (f y)) x))) := rfl
  rw [h, read_reidentify]
  rfl

variable [CompleteSpace E] [FiniteDimensional ℝ V]

/-- One-forms in a gauge. -/
theorem forms_read_reidentify (k : T.Index) (a : M → PiLp 2 fun _ : Fin n => V) :
    (F.reidentify U hU).forms.read k (fun x => WithLp.toLp 2 fun i => U x (a x i)) =
      F.forms.read k a :=
  funext fun x => PiLp.ext fun i => by
    refine (forms_turn_apply _ k x _ i).trans (Eq.trans ?_ (F.forms_turn_apply k x _ i).symm)
    exact Finset.sum_congr rfl fun j _ => congrArg (fun v => T.turn k x i j • F.turn k x v)
      ((U x).symm_apply_apply (a x j))

theorem forms_isSmooth_reidentify {a : M → PiLp 2 fun _ : Fin n => V} :
    (F.reidentify U hU).forms.IsSmooth (fun x => WithLp.toLp 2 fun i => U x (a x i)) ↔
      F.forms.IsSmooth a :=
  forall_congr' fun k => by rw [forms_read_reidentify]

/-- The covariant derivatives of one-forms are the same. -/
theorem forms_deriv_reidentify (i : Fin n) (a : M → PiLp 2 fun _ : Fin n => V) (x : M) :
    (F.reidentify U hU).forms.deriv i (fun y => WithLp.toLp 2 fun i => U y (a y i)) x =
      WithLp.toLp 2 fun j => U x (F.forms.deriv i a x j) := by
  refine ((F.reidentify U hU).forms.turn (T.index x) x).injective ?_
  have h (b : PiLp 2 fun _ : Fin n => V) : (F.reidentify U hU).forms.turn (T.index x) x
      (WithLp.toLp 2 fun j => U x (b j)) = F.forms.turn (T.index x) x b :=
    congrFun (forms_read_reidentify hU (T.index x) fun _ => b) x
  rw [h, deriv, deriv, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    forms_read_reidentify]
  rfl

end MetricBundle

/-- Conjugation respects products. -/
theorem conjugation_symm_mul {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (a b : ℍ[ℝ]) :
    (Official.conjugation q hq).symm (a * b) =
      (Official.conjugation q hq).symm a * (Official.conjugation q hq).symm b := by
  show star q * (a * b) * q = star q * a * q * (star q * b * q)
  have h : q * star q = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq, mul_one,
      Quaternion.coe_one]
  simp only [mul_assoc]
  rw [← mul_assoc q, h, one_mul]

namespace QuaternionBundle

variable [MeasurableSpace M] [BorelSpace M]

/-- The same bundle of quaternion algebras, where the identifications of the fibres with the
quaternions are changed by conjugation with `v`. -/
def conjugated (F : QuaternionBundle T) {v : M → ℍ[ℝ]} (hv : ∀ x, ‖v x‖ = 1)
    (hm : StronglyMeasurable v) : QuaternionBundle T where
  toMetricBundle := F.reidentify (fun x => Official.conjugation (v x) (hv x)) fun k p => by
    have h1 : StronglyMeasurable fun x => F.turn k x (star (v x) * p * v x) :=
      F.stronglyMeasurable_turn k (((continuous_star.comp_stronglyMeasurable hm).mul
        stronglyMeasurable_const).mul hm)
    borelize ℍ[ℝ]
    rw [← BorelSpace.measurable_eq (α := M)]
    exact h1.measurable
  turn_mul k x p q :=
    (congrArg (F.turn k x) (conjugation_symm_mul (hv x) p q)).trans (F.turn_mul k x _ _)
  form_mul := F.form_mul

variable {F : QuaternionBundle T} {v : M → ℍ[ℝ]} (hv : ∀ x, ‖v x‖ = 1) (hm : StronglyMeasurable v)

include hv in
omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem conjugation_apply (x : M) (p : ℍ[ℝ]) :
    Official.conjugation (v x) (hv x) p = v x * p * (v x)⁻¹ := by
  have h : (v x)⁻¹ = star (v x) := inv_eq_of_mul_eq_one_right <| by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hv, mul_one,
      Quaternion.coe_one]
  rw [h]
  rfl

/-- The smooth sections are the same. -/
theorem isSmoothAt_conjugated {f : M → ℍ[ℝ]} {x : M} :
    (F.conjugated hv hm).IsSmoothAt (fun y => v y * f y * (v y)⁻¹) x ↔ F.IsSmoothAt f x := by
  simp only [← conjugation_apply hv]
  exact MetricBundle.isSmoothAt_reidentify _

/-- The covariant derivatives are the same. -/
theorem deriv_conjugated (i : Fin n) (f : M → ℍ[ℝ]) (x : M) :
    (F.conjugated hv hm).deriv i (fun y => v y * f y * (v y)⁻¹) x =
      v x * F.deriv i f x * (v x)⁻¹ := by
  simp only [← conjugation_apply hv]
  exact MetricBundle.deriv_reidentify _ i f x

section Forms

variable [FiniteDimensional ℝ E] {T : MetricFrame I M 4} {F : QuaternionBundle T}

include hv in
omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem twistForm_eq (x : M) (a : FormSpace) : twistForm v x a =
    WithLp.toLp 2 fun i => Official.conjugation (v x) (hv x) (a i) :=
  PiLp.ext fun i => (conjugation_apply hv x (a i)).symm

/-- The smooth one-forms are the same. -/
theorem forms_isSmooth_conjugated {a : M → FormSpace} :
    (F.conjugated hv hm).forms.IsSmooth (fun x => twistForm v x (a x)) ↔ F.forms.IsSmooth a := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  simp only [twistForm_eq hv]
  exact MetricBundle.forms_isSmooth_reidentify _

/-- The covariant derivatives of one-forms are the same. -/
theorem forms_deriv_conjugated (i : Fin 4) (a : M → FormSpace) (x : M) :
    (F.conjugated hv hm).forms.deriv i (fun y => twistForm v y (a y)) x =
      twistForm v x (F.forms.deriv i a x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  simp only [twistForm_eq hv]
  exact MetricBundle.forms_deriv_reidentify _ i a x

end Forms

end QuaternionBundle

end FurtherProofs.InstantonKnot
