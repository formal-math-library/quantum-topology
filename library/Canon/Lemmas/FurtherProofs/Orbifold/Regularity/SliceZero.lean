/-
Zeros of class `L²_1` of the equation with gauge fixing are smooth, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.LocalJetMap
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel

/-!
# Smooth zeros over orbifolds

Near a bounded connection the perturbed equation of anti-self-duality with gauge fixing is a map on
the one-forms of class `L²_1`.  If its value at a form is smooth, then so is the form.

## Main results

* `FurtherProofs.Orbifold.Perturbation.isTerm_jetMap`: the perturbation at forms of class
  `L²_1`.
* `FurtherProofs.Orbifold.Perturbation.exists_isJet_of_sliceMap`: smoothness.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryBracket imaginaryPart
  imaginaryPart_toForm imaginarySymbol toForm toForm_imaginaryBracket toForm_imaginaryPart
  toForm_imaginarySymbol valueSymbol)
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {A : X → FormSpace} {C : ℝ≥0}

/-- Convergent sequences of functions. -/
private theorem convergesInMean_of_tendsto {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {f : ℕ → Lp V 2 μ} {g : Lp V 2 μ} (h : Tendsto f atTop (𝓝 g)) :
    ConvergesInMean 2 μ (fun n => f n) g :=
  ⟨fun n => Lp.memLp (f n), Lp.memLp g, (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h⟩

/-- The deformation operator at forms of class `L²_1`. -/
theorem QuaternionBundle.toForm_deformationOperator_apply (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (J : F.imaginaryForms.jets) : ∀ᵐ x ∂T.volume,
      toForm (F.deformationOperator hA hb J x) =
        ∑ i, valueSymbol ℍ[ℝ] i (toForm (F.imaginaryForms.jetGradient J x i)) +
          formBracket (A x) (toForm (F.imaginaryForms.jetValue J x)) := by
  have key {Y : X → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4} (hY : MemLp Y ∞ T.volume)
      (h : ∀ x, Y x = imaginaryBracket (imaginaryPart (A x))) : ∀ᵐ x ∂T.volume,
        toForm (F.imaginaryForms.diracOperator imaginarySymbol (fieldMulL T.volume Y hY) J x) =
          ∑ i, valueSymbol ℍ[ℝ] i (toForm (F.imaginaryForms.jetGradient J x i)) +
            formBracket (A x) (toForm (F.imaginaryForms.jetValue J x)) := by
    rw [MetricBundle.diracOperator_eq_add]
    filter_upwards [Lp.coeFn_add (F.imaginaryForms.diracOperator imaginarySymbol 0 J)
        (fieldMulL T.volume Y hY (F.imaginaryForms.jetValue J)),
      MetricBundle.coeFn_diracOperator_zero (γ := imaginarySymbol) J,
      coeFn_fieldMulL hY (F.imaginaryForms.jetValue J)] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, map_add, map_sum, h, toForm_imaginaryBracket,
      toForm_imaginaryPart (hA.2 x)]
    simp only [toForm_imaginarySymbol]
  exact key _ fun _ => rfl

namespace Perturbation

variable {P : Perturbation F}

/-- **The term of a perturbation at forms of class `L²_1`.** -/
theorem isTerm_jetMap [T2Space X] [I.Boundaryless] (hA : F.IsConnection A)
    (hC : F.imaginaryForms.IsEmbedded C) (J : F.imaginaryForms.jets) :
    P.IsTerm (A + fun x => toForm (F.imaginaryForms.jetValue J x))
      (P.toFun A + fun x => toForm (P.jetMap hA hC J x)) := by
  obtain ⟨K, hK, hlim⟩ := mem_closure_iff_seq_limit.1
    (MetricBundle.denseRange_smoothJet (F := F.imaginaryForms) J)
  choose w hw using hK
  have hJ (n : ℕ) : F.imaginaryForms.IsJet (K n).1 (w n).1 :=
    hw n ▸ MetricBundle.isJet_smoothJet (w n)
  have hB (n : ℕ) : F.IsConnection (A + fun x => toForm ((w n).1 x)) :=
    hA.add (QuaternionBundle.isConnection_toForm (hJ n).isSmooth)
  have h1 := (convergesInMean_of_tendsto ((F.imaginaryForms.jetValue.continuous.tendsto J).comp
    hlim)).clm toForm.toContinuousLinearMap
  have h2 := (convergesInMean_of_tendsto (((hasFDerivAt_jetMap (P := P) hA hC
    J).continuousAt.tendsto).comp hlim)).clm toForm.toContinuousLinearMap
  refine ⟨_, hB, fun L hL => (ConvergesInMean.const (hA.1.memLp_restrict 2 hL)).add
    ((h1.congr (fun n => ?_) (ae_eq_refl _)).convergesLocally L hL), fun L hL =>
      ((ConvergesInMean.const ((P.isSmooth hA).memLp_restrict 2 hL)).add
        (h2.convergesLocally L hL)).congr (fun n => ae_restrict_of_ae ?_) (ae_eq_refl _)⟩
  · filter_upwards [(hJ n).fst_ae_eq] with x hx
    exact congrArg toForm hx
  · filter_upwards [toForm_jetMap (P := P) hA hC (hJ n)] with x hx
    exact (congrArg (P.toFun A x + ·) hx).trans (add_sub_cancel _ _)

/-- **Zeros of the equation with gauge fixing are smooth**, also for smooth right sides. -/
theorem exists_isJet_of_sliceMap [T2Space X] [I.Boundaryless] (hE : finrank ℝ E = 4)
    (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) {J : F.imaginaryForms.jets}
    {h : X → FormSpace} (hh : F.values.IsSmooth h)
    (hJ : ∀ᵐ x ∂T.volume, toForm (P.sliceMap hA hb hC J x) = h x) :
    ∃ w, F.imaginaryForms.IsJet J.1 w ∧ ∀ x, F.deformation A (fun y => toForm (w y)) x +
      (1 / 2 : ℝ) • formBracket (toForm (w x)) (toForm (w x)) +
        P.toFun (A + fun y => toForm (w y)) x = P.toFun A x + h x := by
  set a : X → FormSpace := fun x => toForm (F.imaginaryForms.jetValue J x)
  have hloc := IsParallel.isLocalJet (L := (toForm (n := 4)).toContinuousLinearMap)
    QuaternionBundle.isParallel_toForm (MetricBundle.isLocalJet_jet J)
  have heq : ∀ᵐ x ∂T.volume,
      ∑ i, valueSymbol ℍ[ℝ] i (toForm (F.imaginaryForms.jetGradient J x i)) +
        formBracket (A x) (a x) + (1 / 2 : ℝ) • formBracket (a x) (a x) +
          (P.toFun A + fun x => toForm (P.jetMap hA hC J x)) x = (P.toFun A + h) x := by
    filter_upwards [hJ, Lp.coeFn_add (F.deformationOperator hA hb J + (1 / 2 : ℝ) •
        MetricBundle.jetProduct hC imaginaryBracket J J) (P.jetMap hA hC J),
      Lp.coeFn_add (F.deformationOperator hA hb J) ((1 / 2 : ℝ) •
        MetricBundle.jetProduct hC imaginaryBracket J J),
      Lp.coeFn_smul (1 / 2 : ℝ) (MetricBundle.jetProduct hC imaginaryBracket J J),
      MetricBundle.coeFn_jetProduct hC imaginaryBracket J J,
      QuaternionBundle.toForm_deformationOperator_apply hA hb J] with x h1 h2 h3 h4 h5 h6
    rw [show P.sliceMap hA hb hC J x = _ from h2, Pi.add_apply, h3, Pi.add_apply, h4, Pi.smul_apply,
      h5, map_add, map_add, map_smul, h6, toForm_imaginaryBracket] at h1
    rw [Pi.add_apply, Pi.add_apply, ← h1, add_left_comm]
  obtain ⟨b, hb', hab, hb0⟩ := QuaternionBundle.exists_isConnection_of_isTerm hE hA hloc
    (isTerm_jetMap hA hC J) ((P.isSmooth hA).add hh) heq
  have h1 : F.imaginaryForms.jetValue J =ᵐ[T.volume] fun x => imaginaryPart (b x) :=
    hab.mono fun x hx => (imaginaryPart_toForm _).symm.trans (congrArg imaginaryPart hx)
  have h2 : b = fun x => toForm (imaginaryPart (b x)) :=
    funext fun x => (toForm_imaginaryPart (hb'.2 x)).symm
  refine ⟨_, ⟨hb'.isSmooth_imaginaryPart, h1, ((MetricBundle.isLocalJet_jet J).congr h1
    (ae_eq_refl _)).ae_eq hb'.isSmooth_imaginaryPart.isLocalJet⟩, fun x => ?_⟩
  rw [← h2, toForm_imaginaryPart (hb'.2 x)]
  exact hb0 x

end Perturbation

end FurtherProofs.Orbifold
