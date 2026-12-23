/-
Linearised equations over four-orbifolds with a parallel self-dual two-form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductBracket
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormProduct
import Canon.Lemmas.FurtherProofs.Orbifold.PointIndex.FarOut
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoForms

/-!
# Parallel self-dual two-forms

A parallel self-dual two-form of length one is a parallel complex structure of the one-forms.  It
commutes with the linearised anti-self-dual equation at every connection, if there is no
perturbation.

## Main result

* `FurtherProofs.Orbifold.Family.operator_comp_jetStructure`: **complex linear equations.**
-/

open scoped Manifold NNReal Quaternion
open MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm fieldForm formBracket_formProduct formProduct imaginaryProduct
  toForm toForm_imaginaryProduct valueSymbol_formProduct)
open MetricBundle (trivial)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}

/-- The deformation operator commutes with the product with a parallel self-dual two-form. -/
private theorem QuaternionBundle.deformation_formProduct {w : M → PiLp 2 fun _ : Fin 4 => ℝ}
    (hw : (trivial T ℝ).values.IsSmooth w) (h0 : (trivial T ℝ).values.gradient w = 0)
    {a : M → FormSpace} (ha : F.forms.IsSmooth a) (x : M) :
    F.deformation A (fun y => formProduct ℍ[ℝ] (w y) (a y)) x =
      formProduct ℍ[ℝ] (w x) (F.deformation A a x) := by
  have h1 (k : Fin 4) : F.forms.deriv k (fun y => formProduct ℍ[ℝ] (w y) (a y)) x =
      formProduct ℍ[ℝ] (w x) (F.forms.deriv k a x) := by
    have h1 : (trivial T ℝ).values.deriv k w x = 0 := by
      rw [← MetricBundle.gradient_apply, h0]
      rfl
    refine (F.toMetricBundle.isParallelPairing_formProduct.deriv (hw.isDiffAt x) (ha.isDiffAt x)
      k).trans ?_
    rw [h1, LinearMap.map_zero₂, zero_add]
  simp only [deformation_eq, h1, valueSymbol_formProduct, formBracket_formProduct, map_add, map_sum]

namespace Family

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {l : Λ} (hl : P.metric l = 1) (hP : P.term l = 0) (hA : F.theory.IsField A)
  {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
include hl hP hA hC

/-- **The linearised equation** without a perturbation. -/
theorem toForm_operator {J : F.imaginaryForms.jets} {a : M → ImaginaryForm 4}
    (hJ : F.imaginaryForms.IsJet J.1 a) : ∀ᵐ x ∂T.volume,
      toForm (P.operator l A J x) = F.deformation A (fun y => toForm (a y)) x := by
  obtain ⟨L, hL, h⟩ := P.exists_operator_eq l hA hC
  have h1 : P.operator l A J = (0 : Perturbation F).sliceDeriv hA.1 hA.2 hC 0 J :=
    (h J).trans (linearization_apply_zero (fun _ => by rw [hl]; rfl) hP.symm hA.1 hL hA.2 hC J)
  rw [h1]
  filter_upwards [Perturbation.toForm_sliceDeriv (P := 0) hA.1 hA.2 hC hJ] with x hx
  exact hx.trans (add_zero _)

/-- **The linearised equation is complex linear** for a parallel self-dual two-form, without a
perturbation. -/
theorem operator_comp_jetStructure {w : F.TwoForm}
    (hw : (trivial T ℝ).values.IsSmooth fun x => fieldForm (w.toFun x))
    (h0 : (trivial T ℝ).values.gradient (fun x => fieldForm (w.toFun x)) = 0) :
    P.operator l A ∘L w.jetStructure = w.lpStructure ∘L P.operator l A := by
  ext1 J
  refine MetricBundle.jets_induction
    (P := fun J => P.operator l A (w.jetStructure J) = w.lpStructure (P.operator l A J))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J a hc hJ => ?_) J
  have ha := (QuaternionBundle.isConnection_toForm hJ.isSmooth).1
  have hb : F.imaginaryForms.IsSmooth fun x => imaginaryProduct (fieldForm (w.toFun x)) (a x) :=
    QuaternionBundle.isParallel_imaginaryPart.isSmooth
      (F.toMetricBundle.isParallelPairing_formProduct.isSmooth hw ha)
  obtain ⟨K, hK⟩ := hb.exists_isJet (hc.mono fun x hx h => hx (by simp [h]))
  have h2 : w.jetStructure J = -K := by
    refine F.imaginaryForms.injective_jetValue ?_
    rw [w.jetValue_jetStructure, map_neg]
    refine Lp.ext ?_
    filter_upwards [w.coeFn_lpStructure (F.imaginaryForms.jetValue J), hJ.fst_ae_eq, hK.fst_ae_eq,
      Lp.coeFn_neg (F.imaginaryForms.jetValue K)] with x h3 h4 h5 h6
    rw [h3, h6, Pi.neg_apply]
    exact congrArg Neg.neg ((congrArg _ h4).trans h5.symm)
  rw [h2, map_neg]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_neg (P.operator l A K), toForm_operator hl hP hA hC hK,
    toForm_operator hl hP hA hC hJ, w.coeFn_lpStructure (P.operator l A J)] with x h3 h4 h5 h6
  refine h3.trans (Eq.trans ?_ h6.symm)
  refine congrArg Neg.neg (toForm.injective ?_)
  rw [h4, toForm_imaginaryProduct, h5, ← QuaternionBundle.deformation_formProduct hw h0 ha]
  exact congrArg (F.deformation A · x) (funext fun y => toForm_imaginaryProduct _ _)

end Family

end FurtherProofs.Orbifold
