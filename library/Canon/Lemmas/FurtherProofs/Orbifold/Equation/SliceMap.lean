/-
The equation of anti-self-duality on one-forms of class `L²_1`, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Embedded
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.PerturbationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Operator

/-!
# The equation on forms of class `L²_1` over orbifolds

Near a bounded connection `A` the perturbed equation of anti-self-duality with gauge fixing is the
deformation operator plus half of the bracket of the form with itself plus the variation of the
perturbation.  The three parts are defined on one-forms of class `L²_1` with values in `L²`, and the
sum is differentiable with a Lipschitz derivative.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.deformationOperator`: the deformation operator on
  forms of class `L²_1`.
* `FurtherProofs.Orbifold.Perturbation.sliceMap`: the equation on forms of class `L²_1`,
  without the constant term.
* `FurtherProofs.Orbifold.Perturbation.sliceDeriv`: its derivative.

## Main results

* `FurtherProofs.Orbifold.Perturbation.toForm_sliceMap`: the values at smooth forms.
* `FurtherProofs.Orbifold.Perturbation.hasFDerivAt_sliceMap`: the derivative.
* `FurtherProofs.Orbifold.Perturbation.norm_sliceDeriv_sub_le`: its Lipschitz constant.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold
open FurtherProofs.InstantonKnot
  (ImaginaryForm imaginaryBracket imaginaryPart imaginarySymbol toForm toForm_imaginaryBracket
  toForm_imaginaryPart toForm_imaginarySymbol)
open FurtherProofs.PropertyP (FormSpace formBracket)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}
  {w : M → ImaginaryForm 4} {J J' : F.imaginaryForms.jets}

namespace QuaternionBundle

/-- The bracket with a bounded connection is a bounded field. -/
private theorem memLp_top_imaginaryBracket (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) :
    MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume := by
  obtain ⟨K, hK⟩ := hb
  refine memLp_top_of_bound ((imaginaryBracket ∘L imaginaryPart).continuous.comp_stronglyMeasurable
    hA.1.stronglyMeasurable).aestronglyMeasurable (‖imaginaryBracket ∘L imaginaryPart‖ * K)
      (ae_of_all _ fun x => ?_)
  exact ((imaginaryBracket ∘L imaginaryPart).le_opNorm _).trans (by gcongr; exact hK x)

/-- **The deformation operator** of a bounded connection on one-forms of class `L²_1`. -/
def deformationOperator (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) :
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  F.imaginaryForms.diracOperator imaginarySymbol
    (fieldMulL T.volume _ (memLp_top_imaginaryBracket hA hb))

/-- The values at smooth forms. -/
theorem toForm_deformationOperator (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (h : F.imaginaryForms.IsJet J.1 w) : ∀ᵐ x ∂T.volume,
      toForm (F.deformationOperator hA hb J x) = F.deformation A (fun y => toForm (w y)) x := by
  rw [deformationOperator, MetricBundle.diracOperator_eq_add]
  filter_upwards [Lp.coeFn_add (F.imaginaryForms.diracOperator imaginarySymbol 0 J) (fieldMulL
    T.volume _ (memLp_top_imaginaryBracket hA hb) (F.imaginaryForms.jetValue J)),
    h.coeFn_diracOperator imaginarySymbol, coeFn_fieldMulL (memLp_top_imaginaryBracket hA hb)
      (F.imaginaryForms.jetValue J), h.fst_ae_eq] with x h1 h2 h3 h4
  have h5 (i : Fin 4) := isParallel_toForm.deriv (h.isSmooth.isDiffAt x) i
  rw [h1, Pi.add_apply, h2, h3, deformation_eq, map_add, map_sum, toForm_imaginaryBracket,
    toForm_imaginaryPart (hA.2 x), show F.imaginaryForms.jetValue J x = w x from h4]
  simp only [toForm_imaginarySymbol]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => congrArg _ (h5 i).symm)

end QuaternionBundle

namespace Perturbation

/-- The derivative of a map with a linear and a quadratic part. -/
private theorem hasFDerivAt_add_bilinear {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) {R : X → Y}
    {R' : X →L[ℝ] Y} {x : X} (hR : HasFDerivAt R R' x) :
    HasFDerivAt (fun x => D x + (1 / 2 : ℝ) • B x x + R x)
      (D + (1 / 2 : ℝ) • (B x + B.flip x) + R') x := by
  have h1 := B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  refine ((D.hasFDerivAt.add (h1.const_smul (1 / 2 : ℝ))).add hR).congr_fderiv ?_
  ext v
  simp

variable (P : Perturbation F) {C : ℝ≥0} (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
  (hC : F.imaginaryForms.IsEmbedded C)

/-- **The equation on forms of class `L²_1`** near the connection `A`, without the constant
term. -/
def sliceMap (J : F.imaginaryForms.jets) : Lp (ImaginaryForm 4) 2 T.volume :=
  F.deformationOperator hA hb J +
    (1 / 2 : ℝ) • MetricBundle.jetProduct hC imaginaryBracket J J + P.jetMap hA hC J

/-- The derivative of the equation. -/
def sliceDeriv (J : F.imaginaryForms.jets) :
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  F.deformationOperator hA hb + (1 / 2 : ℝ) • (MetricBundle.jetProduct hC imaginaryBracket J +
    (MetricBundle.jetProduct hC imaginaryBracket).flip J) + P.jetDeriv hA hC J

variable {P}

/-- **The values at smooth forms.** -/
theorem toForm_sliceMap (h : F.imaginaryForms.IsJet J.1 w) : ∀ᵐ x ∂T.volume,
    toForm (P.sliceMap hA hb hC J x) = F.deformation A (fun y => toForm (w y)) x +
      (1 / 2 : ℝ) • formBracket (toForm (w x)) (toForm (w x)) +
        (P.toFun (A + fun y => toForm (w y)) x - P.toFun A x) := by
  set D := F.deformationOperator hA hb J
  set B := MetricBundle.jetProduct hC imaginaryBracket J J
  set R := P.jetMap hA hC J
  filter_upwards [Lp.coeFn_add (D + (1 / 2 : ℝ) • B) R, Lp.coeFn_add D ((1 / 2 : ℝ) • B),
    Lp.coeFn_smul (1 / 2 : ℝ) B, QuaternionBundle.toForm_deformationOperator hA hb h,
    MetricBundle.coeFn_jetProduct hC imaginaryBracket J J, toForm_jetMap hA hC h, h.fst_ae_eq]
    with x h1 h2 h3 h4 h5 h6 h7
  rw [show P.sliceMap hA hb hC J x = _ from h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply,
    map_add, map_add, map_smul, h4, h5, h6, toForm_imaginaryBracket,
    show F.imaginaryForms.jetValue J x = w x from h7]

/-- **The equation is differentiable.** -/
theorem hasFDerivAt_sliceMap (J : F.imaginaryForms.jets) :
    HasFDerivAt (P.sliceMap hA hb hC) (P.sliceDeriv hA hb hC J) J :=
  hasFDerivAt_add_bilinear _ _ (hasFDerivAt_jetMap hA hC J)

variable (P C) in
/-- The Lipschitz constant of the derivative of the equation. -/
def sliceBound : ℝ≥0 := 32 * C ^ 2 + P.jetBound C

private theorem norm_imaginaryBracket_le : ‖imaginaryBracket‖ ≤ 32 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num) fun a b => by
    rw [← toForm.norm_map, toForm_imaginaryBracket, ← toForm.norm_map a, ← toForm.norm_map b,
      mul_assoc]
    exact PropertyP.norm_formBracket_le _ _

/-- **The derivative is Lipschitz**, with a constant which only depends on the perturbation and the
embedding in `L⁴`. -/
theorem norm_sliceDeriv_sub_le (J J' : F.imaginaryForms.jets) :
    ‖P.sliceDeriv hA hb hC J - P.sliceDeriv hA hb hC J'‖ ≤ P.sliceBound C * ‖J - J'‖ := by
  set B := MetricBundle.jetProduct hC imaginaryBracket
  have hB : ‖B‖ ≤ 32 * C ^ 2 := (MetricBundle.norm_jetProduct_le hC _).trans
    (mul_le_mul_of_nonneg_right norm_imaginaryBracket_le (sq_nonneg _))
  have h1 : P.sliceDeriv hA hb hC J - P.sliceDeriv hA hb hC J' =
      (1 / 2 : ℝ) • (B (J - J') + B.flip (J - J')) +
        (P.jetDeriv hA hC J - P.jetDeriv hA hC J') := by
    simp only [sliceDeriv, map_sub]
    module
  have h2 : ‖B (J - J')‖ ≤ 32 * C ^ 2 * ‖J - J'‖ :=
    (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have h3 : ‖B.flip (J - J')‖ ≤ 32 * C ^ 2 * ‖J - J'‖ :=
    (B.flip.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (B.opNorm_flip.trans_le hB) (norm_nonneg _))
  rw [h1]
  refine (norm_add_le_of_le (r₁ := 32 * C ^ 2 * ‖J - J'‖) ?_
    (norm_jetDeriv_sub_le hA hC J J')).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le_of_le h2 h3]
  · simp only [sliceBound, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
    ring

end Perturbation

end FurtherProofs.Orbifold
