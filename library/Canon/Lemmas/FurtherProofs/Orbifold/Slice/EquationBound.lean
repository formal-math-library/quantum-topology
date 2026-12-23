/-
The perturbed equation of anti-self-duality depends continuously on the connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Inequality
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Intertwining

/-!
# The equation as a map of Sobolev spaces

The left hand side of the perturbed equation of anti-self-duality maps bounded connections of class
`L²_1` to `L²`, with a Lipschitz constant which only depends on the bound.

## Main result

* `FurtherProofs.Orbifold.Perturbation.exists_eLpNorm_equation_sub_le`
-/

open scoped Quaternion ENNReal NNReal
open MeasureTheory
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (valueSymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A a : M → FormSpace}

/-- The self-dual curvature of a sum of connections. -/
private theorem enorm_selfDualForm_sub_le (hA : F.IsConnection A) (ha : F.IsConnection a) {R : ℝ≥0}
    (hR : ∀ x, ‖A x‖ ≤ R) (hR' : ∀ x, ‖a x‖ ≤ R) (x : M) :
    ‖selfDualForm (F.selfDualCurvature (A + a)) x - selfDualForm (F.selfDualCurvature A) x‖ₑ ≤
      (4 + 34 * R : ℝ≥0) * F.forms.orderSize 1 a x := by
  set D := F.deformation A a x + (1 / 2 : ℝ) • PropertyP.formBracket (a x) (a x)
  have h1 : ‖selfDualForm (F.selfDualCurvature (A + a)) x -
      selfDualForm (F.selfDualCurvature A) x‖ ≤ ‖D‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    refine Fin.cases ?_ (fun i => le_of_eq ?_) i
    · simp [selfDualForm]
    · have h2 : F.selfDualCurvature (A + a) i x = _ :=
        QuaternionBundle.selfDualCurvature_add (hA.1.isDiffAt x) (ha.1.isDiffAt x) i
      simp only [selfDualForm, PiLp.sub_apply, Fin.cons_succ, h2, D, PiLp.add_apply,
        PiLp.smul_apply]
      congr 2
      abel
  have h2 : ‖∑ k, valueSymbol ℍ[ℝ] k (F.forms.deriv k a x)‖ ≤ 4 * ‖F.forms.gradient a x‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖F.forms.gradient a x‖
      fun k _ => ?_).trans_eq (by simp))
    exact (LinearIsometryEquiv.norm_map _ _).trans_le (PiLp.norm_apply_le (F.forms.gradient a x) k)
  have h3 : ‖D‖ ≤ 4 * ‖F.forms.gradient a x‖ + 34 * R * ‖a x‖ := by
    have h4 := PropertyP.norm_half_formBracket_self_le (a x)
    have h5 := PropertyP.norm_formBracket_le (A x) (a x)
    have h6 : ‖A x‖ * ‖a x‖ ≤ R * ‖a x‖ := by gcongr; exact hR x
    have h7 : ‖a x‖ ^ 2 ≤ R * ‖a x‖ := by rw [sq]; gcongr; exact hR' x
    simp only [D, QuaternionBundle.deformation_eq]
    exact (norm_add₃_le ..).trans (by linarith)
  rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero]
  simp only [enorm_eq_nnnorm]
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  refine (h1.trans h3).trans ?_
  have h4 := norm_nonneg (a x)
  have h5 := mul_nonneg R.coe_nonneg (norm_nonneg (F.forms.gradient a x))
  linarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The equation is Lipschitz** on bounded sets, from `L²_1` to `L²`. -/
theorem Perturbation.exists_eLpNorm_equation_sub_le (P : Perturbation F) (R : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ A a : M → FormSpace, F.IsConnection A → F.IsConnection a → (∀ x, ‖A x‖ ≤ R) →
      (∀ x, ‖a x‖ ≤ R) → eLpNorm (P.equation (A + a) - P.equation A) 2 T.volume ≤
        C * eLpNorm (F.forms.orderSize 1 a) 2 T.volume := by
  refine ⟨4 + 34 * R + P.majorant.bound, fun A a hA ha hR hR' => ?_⟩
  have h1 : F.IsConnection (A + a) := hA.add ha
  have h2 : eLpNorm (P.toFun (A + a) - P.toFun A) 2 T.volume ≤
      P.majorant.bound * eLpNorm (F.forms.orderSize 1 a) 2 T.volume := by
    have h3 := P.intertwinesUpTo A (A + a) 1 hA h1 QuaternionBundle.isSmooth_one
    have h4 : P.intertwiningError A (A + a) 1 = P.toFun (A + a) - P.toFun A := by
      funext x
      ext i : 1
      simp [Perturbation.intertwiningError]
    have h5 : F.defect A (A + a) 1 = -a := by
      funext x
      ext i : 1
      simp [QuaternionBundle.defect, show F.deriv i 1 x = 0 from QuaternionBundle.deriv_one]
    rw [h4, h5, eLpNorm_neg] at h3
    refine h3.trans (mul_le_mul' le_rfl (eLpNorm_mono_enorm fun x => ?_))
    exact (F.forms.enorm_le_orderSize 1 a x).trans_eq (enorm_eq_self _).symm
  have h3 : P.equation (A + a) - P.equation A = (selfDualForm (F.selfDualCurvature (A + a)) -
      selfDualForm (F.selfDualCurvature A)) + (P.toFun (A + a) - P.toFun A) := by
    simp only [Perturbation.equation]
    abel
  rw [h3]
  have h4 {B : M → FormSpace} (hB : F.IsConnection B) :=
    (F.isSmooth_selfDualCurvature hB.1).stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  have h5 {B : M → FormSpace} (hB : F.IsConnection B) :=
    (P.isSmooth hB).stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  refine (eLpNorm_add_le ((h4 h1).sub (h4 hA)) ((h5 h1).sub (h5 hA)) one_le_two).trans ?_
  rw [ENNReal.coe_add, add_mul]
  exact add_le_add (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun x =>
    (enorm_selfDualForm_sub_le hA ha hR hR' x).trans_eq (by rw [enorm_eq_self])) 2) h2

end FurtherProofs.Orbifold
