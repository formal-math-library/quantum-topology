/-
Equivalences of bundles over orbifolds move one-forms and the values of the equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.LpRelation
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Transfer

/-!
# Jets and values under equivalences over orbifolds

Let an equivalence carry a problem to its image.  Then it moves the one-forms of class `L²_1` and
the square integrable values along the homeomorphism.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.value`: the values at a point
  which correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.coeFn_values`: square integrable
  values.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.jetValue_jets`: one-forms.
-/

open scoped Quaternion ENNReal
open MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm formMap imaginaryEquiv isClosed_setOf_ae_eq toForm
  toForm_imaginaryEquiv valueTurn_mul_transpose)

namespace QuaternionBundle.IsEquivalence.IsImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N] [I'.Boundaryless] [T2Space N]
  {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  {h : F'.IsEquivalence F j U K} {Λ Φ : Type*} {P : Problem F.theory Λ Φ}
  {P' : Problem F'.theory Λ Φ} (hP : h.IsImage P P') (l : Λ) (x : N)

/-- The values at a point which correspond. -/
def value : ImaginaryForm 4 ≃L[ℝ] ImaginaryForm 4 :=
  imaginaryEquiv ((Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _
    (valueTurn_mul_transpose (hP.turn_mem l x)))) (h.symm_mul x)

theorem toForm_value (a : ImaginaryForm 4) : toForm (hP.value l x a) =
    formMap (valueTurn (h.turn (P'.metric l) (P.metric l) x)) (U x).symm (toForm a) :=
  toForm_imaginaryEquiv _ _ a

variable [NormedAddCommGroup Λ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
  (hc' : ∀ x, Continuous fun l => (P'.metric l).toFun x)

theorem coeFn_values (l : Λ) (f : Lp (ImaginaryForm 4) 2 T.volume) :
    (hP.transfer hc hc').values l f =ᵐ[T'.volume] fun x => hP.value l x (f (j x)) := by
  filter_upwards [(hP.transfer hc hc').coeFn_values l f] with x hx
  exact toForm.injective (hx.trans (hP.toForm_value l x _).symm)

/-- The values of the one-forms of class `L²_1` which correspond. -/
theorem jetValue_jets (J : F.imaginaryForms.jets) :
    F'.imaginaryForms.jetValue ((hP.transfer hc hc').jets J) =ᵐ[T'.volume]
      fun x => h.variation x (F.imaginaryForms.jetValue J (j x)) := by
  set S := hP.transfer hc hc'
  refine MetricBundle.jets_induction (P := fun J => F'.imaginaryForms.jetValue (S.jets J)
    =ᵐ[T'.volume] fun x => h.variation x (F.imaginaryForms.jetValue J (j x)))
    (isClosed_setOf_ae_eq F.imaginaryForms.jetValue (F'.imaginaryForms.jetValue ∘L
      S.jets.toContinuousLinearMap) (fun s => (h.ae_iff (· ∈ s)).2)
        fun x => (h.variation x).toContinuousLinearMap) (fun J w _ hJ => ?_) J
  filter_upwards [((S.isJet_iff J w).2 hJ).fst_ae_eq, (h.ae_iff _).2 hJ.fst_ae_eq] with x h1 h2
  exact h1.trans (congrArg _ h2.symm)

end QuaternionBundle.IsEquivalence.IsImage

end FurtherProofs.Orbifold
