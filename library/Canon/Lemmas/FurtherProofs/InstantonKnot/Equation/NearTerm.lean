/-
The linearised equation of anti-self-duality for nearby perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.ValueDeriv

/-!
# The linearised equation for nearby perturbations

The linearised equations at one connection for two perturbations differ by the difference of the
derivatives of the perturbations.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.norm_sliceDeriv_sub_le_of_deriv`: the bound.
-/

open scoped Manifold ContDiff ENNReal NNReal
open MeasureTheory Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {P Q : Perturbation F} {A : M → FormSpace} {C k : ℝ≥0}

/-- **The linearised equation for nearby perturbations.** -/
theorem norm_sliceDeriv_sub_le_of_deriv (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) (h : ∀ a, F.IsConnection a →
      eLpNorm (P.deriv A a - Q.deriv A a) 2 T.volume ≤ k * eLpNorm a 2 T.volume) :
    ‖P.sliceDeriv hA hb hC 0 - Q.sliceDeriv hA hb hC 0‖ ≤ k := by
  set L := P.sliceDeriv hA hb hC 0 - Q.sliceDeriv hA hb hC 0
  refine L.opNorm_le_bound k.2 fun K => MetricBundle.jets_induction
    (isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)) (fun K v _ hK => ?_) K
  have h1 : L K =
      P.valueDeriv hA hC (F.imaginaryForms.jetValue K) -
        Q.valueDeriv hA hC (F.imaginaryForms.jetValue K) := by
    rw [valueDeriv_jetValue, valueDeriv_jetValue]
    simp [L, sliceDeriv]
  have h2 : ‖L K‖ₑ ≤ k * ‖K‖ₑ := by
    rw [h1, Lp.enorm_def]
    refine (eLpNorm_congr_norm_ae ?_).trans_le ((h _
      (QuaternionBundle.isConnection_toForm hK.isSmooth)).trans (mul_le_mul_right ?_ _))
    · filter_upwards [Lp.coeFn_sub (P.valueDeriv hA hC (F.imaginaryForms.jetValue K))
        (Q.valueDeriv hA hC (F.imaginaryForms.jetValue K)), toForm_valueDeriv (P := P) hA hC hK,
        toForm_valueDeriv (P := Q) hA hC hK] with x e1 e2 e3
      rw [e1, Pi.sub_apply, ← toForm.norm_map, map_sub, e2, e3, Pi.sub_apply]
    · have h3 : eLpNorm (fun x => toForm (v x)) 2 T.volume = ‖F.imaginaryForms.jetValue K‖ₑ := by
        rw [Lp.enorm_def]
        refine eLpNorm_congr_norm_ae ?_
        filter_upwards [hK.fst_ae_eq] with x hx
        rw [toForm.norm_map, ← hx]
        rfl
      rw [h3]
      exact WithLp.enorm_fst_le _ K.1
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h2
  exact h2

end FurtherProofs.InstantonKnot.Perturbation
