/-
The symbol of the linearised equation and conjugation with unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Conjugation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovingMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Stretch

/-!
# Conjugation and the symbol

A gauge transformation acts on the one-forms by conjugation.  The symbol of the linearised equation
commutes with it, and the derivative of a conjugate has a further term of order zero, the bracket
with a one-form.

## Main definition

* `FurtherProofs.InstantonKnot.bracketMap`: the brackets of a one-form with quaternions.

## Main result

* `FurtherProofs.InstantonKnot.metricSymbol_conjugate`: the symbol commutes with conjugation.
-/

open scoped Quaternion NNReal
open FurtherProofs.PropertyP (bracketWith twistForm_apply)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} {u : M → ℍ[ℝ]} {x : M}

private theorem changeForm_conjugate (m : Matrix (Fin 4) (Fin 4) ℝ) (a : ImaginaryForm 4) :
    changeForm m (conjugate u x a) = conjugate u x (changeForm m a) :=
  toForm.injective <| PiLp.ext fun i => by
    rw [toForm_changeForm, toForm_conjugate, toForm_conjugate, twistForm_apply, toForm_changeForm,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [twistForm_apply, mul_smul_comm, smul_mul_assoc]

private theorem imaginarySymbol_conjugate (k : Fin 4) (a : ImaginaryForm 4) :
    imaginarySymbol k (conjugate u x a) = conjugate u x (imaginarySymbol k a) :=
  toForm.injective <| by
    rw [toForm_imaginarySymbol, toForm_conjugate, toForm_conjugate, toForm_imaginarySymbol,
      valueSymbol_quaternion]
    exact PropertyP.deformationSymbol_mapForm _ _ _

/-- The symbol of the linearised equation commutes with conjugation. -/
theorem metricSymbol_conjugate (m : Matrix (Fin 4) (Fin 4) ℝ)
    (b : PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) :
    metricSymbol m (WithLp.toLp 2 fun i => conjugate u x (b i)) =
      conjugate u x (metricSymbol m b) := by
  have h (b : PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) : metricSymbol m b =
      ∑ k, imaginarySymbol k (∑ j, m k j • changeForm m (b j)) :=
    (symbolMap_apply imaginarySymbol _).trans <| Finset.sum_congr rfl fun k _ =>
      congrArg (imaginarySymbol k) (MetricBundle.gradientMap_apply m (changeForm m) b k)
  rw [h, h, map_sum]
  refine Finset.sum_congr rfl fun k _ => Eq.trans (congrArg (imaginarySymbol k) ?_)
    (imaginarySymbol_conjugate k _)
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (map_sum (conjugate u x) _ _).symm
  exact (congrArg (m k j • ·) (changeForm_conjugate m (b j))).trans (map_smul _ _ _).symm

omit x in
/-- Conjugation only depends on the quaternion at the point. -/
theorem conjugate_congr {M' : Type*} {u' : M' → ℍ[ℝ]} {x : M} {x' : M'}
    (h : u x = u' x') : conjugate u x = conjugate u' x' :=
  ContinuousLinearMap.ext fun a => toForm.injective <| PiLp.ext fun i => by
    rw [toForm_conjugate, toForm_conjugate, twistForm_apply, twistForm_apply, h]

/-- The brackets of a one-form with quaternions. -/
def bracketMap (c : Fin 4 → ℍ[ℝ]) (A : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) :
    ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 => ImaginaryForm 4 :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ImaginaryForm 4).symm ∘L .pi fun i =>
    imaginaryPart ∘L PropertyP.mapForm (bracketWith (c i)) ∘L toForm.toContinuousLinearMap ∘L A

/-- The brackets depend continuously on the quaternions. -/
theorem continuous_bracketMap :
    Continuous fun p : (Fin 4 → ℍ[ℝ]) × (ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) =>
      bracketMap p.1 p.2 := by
  refine continuous_clm_apply.2 fun a => (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 =>
    ImaginaryForm 4).symm.continuous.comp (continuous_pi fun i => imaginaryPart.continuous.comp
      ((PropertyP.isBoundedLinearMap_mapForm.continuous.comp ?_).clm_apply
        (toForm.continuous.comp (continuous_snd.clm_apply continuous_const))))
  exact ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.sub
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous).comp
      ((continuous_apply i).comp continuous_fst)

/-- The brackets of a one-form with quaternion values. -/
theorem toForm_bracketMap (c : Fin 4 → ℍ[ℝ])
    (A : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) (a : ImaginaryForm 4) (i : Fin 4) :
    toForm (bracketMap c A a i) = PropertyP.mapForm (bracketWith (c i)) (toForm (A a)) := by
  have h1 : bracketMap c A a i =
      imaginaryPart (PropertyP.mapForm (bracketWith (c i)) (toForm (A a))) := rfl
  rw [h1]
  refine toForm_imaginaryPart fun j => ?_
  rw [PropertyP.mapForm_apply, PropertyP.bracketWith_apply, Quaternion.re_sub,
    PropertyP.re_mul_comm, sub_self]

/-- The brackets with bounded quaternions are bounded. -/
theorem norm_bracketMap_le {c : Fin 4 → ℍ[ℝ]} {A : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}
    {C : ℝ≥0} (hc : ∀ i, ‖c i‖ ≤ C) (hA : ∀ a, ‖A a‖ = ‖a‖) :
    ‖bracketMap c A‖ ≤ √(4 : ℕ) * (2 * C) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  rw [mul_assoc]
  refine MetricBundle.norm_le_of_forall (by positivity) fun i => ?_
  have h4 : ‖bracketMap c A a i‖ = _ := (toForm.norm_map _).symm.trans
    (congrArg norm (toForm_bracketMap c A a i))
  refine h4.trans_le ((PropertyP.norm_mapForm_apply_le _ _).trans ?_)
  rw [toForm.norm_map, hA]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  rw [PropertyP.bracketWith_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul _ q, norm_mul q]
  nlinarith [mul_le_mul_of_nonneg_right (hc i) (norm_nonneg q)]

end FurtherProofs.InstantonKnot
