/-
The configuration space series over a real algebra from the series over the real numbers.
-/
import Canon.Jacobi.KnotCorrectedSeries
import Canon.Lemmas.Jacobi.Invariance.Isotopy
import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.BaseChange

/-!
# The series over a real algebra

The series of configuration space integrals, the anomaly and the corrected series over a field
`k` that is a real algebra are the images of those over `ℝ` under the change of coefficients,
which respects the connected sum.  In particular the corrected series over `k` is an invariant of
isotopy.

## Main results

* `Jacobi.ofReal_component_anomalyCorrectedSeries`
* `Jacobi.anomalyCorrectedSeries_congr_of_isotopicB`
-/

open scoped Manifold
open GradedCompletion

noncomputable section

namespace Jacobi

open SkeinStructure.LoopExpansion (baseChange baseChange_of)

variable (k : Type*) [Field k] [CharZero k] [Algebra ℝ k]

/-- The change of coefficients from `ℝ` to `k` of the algebra `A(S¹)`: the class of a diagram
goes to the class of the same diagram. -/
def closedOfReal : ClosedSpace ℝ →+* ClosedSpace k where
  toFun := baseChange (algebraMap ℝ k) (fun _ : Unit => SiteKind.circle)
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by rw [ClosedSpace.one_def, ClosedSpace.one_def, baseChange_of]
  map_mul' x y := by
    induction x using TangleSpace.induction_on with
    | h0 => simp
    | hadd x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
    | hsmul r x hx =>
      simp only [ClosedSpace.mul_def, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply] at hx ⊢
      rw [hx]
    | hof D =>
      induction y using TangleSpace.induction_on with
      | h0 => simp
      | hadd y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
      | hsmul r y hy =>
        simp only [ClosedSpace.mul_def, map_smulₛₗ, RingHom.id_apply] at hy ⊢
        rw [hy]
      | hof E => simp only [ClosedSpace.of_mul_of, baseChange_of]

/-- The change of coefficients on multiples. -/
theorem closedOfReal_smul (r : ℝ) (x : ClosedSpace ℝ) :
    closedOfReal k (r • x) = algebraMap ℝ k r • closedOfReal k x :=
  map_smulₛₗ (baseChange (algebraMap ℝ k) (fun _ : Unit => SiteKind.circle)) r x

/-- The class of a named diagram goes to the class of the same diagram. -/
theorem closedOfReal_closedClass {t s : ℕ} (D : Diagram (Fin t) (Fin s)) :
    closedOfReal k (D.closedClass ℝ) = D.closedClass k := by
  classical
  unfold Diagram.closedClass
  split_ifs with h
  · exact baseChange_of _ _ _
  · exact map_zero _

/-- The terms of the series of a curve over `k` are the images of those over `ℝ`. -/
theorem closedOfReal_knotConfigurationTerm (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    closedOfReal k (knotConfigurationTerm ℝ γ n) = knotConfigurationTerm k γ n := by
  simp only [knotConfigurationTerm, map_sum, closedOfReal_smul, map_inv₀, map_natCast]
  refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
  refine ((closedOfReal k).toAddMonoidHom.map_finsum_mem _ (Set.toFinite _)).trans
    (finsum_mem_congr rfl fun D _ => ?_)
  change closedOfReal k _ = _
  rw [closedOfReal_smul, closedOfReal_closedClass, Algebra.algebraMap_self, RingHom.id_apply]

/-- The terms of the anomaly over `k` are the images of those over `ℝ`. -/
theorem closedOfReal_bottTaubesAnomalyTerm (n : ℕ) :
    closedOfReal k (bottTaubesAnomalyTerm ℝ n) = bottTaubesAnomalyTerm k n := by
  simp only [bottTaubesAnomalyTerm, anomalyPart, map_sum, closedOfReal_smul, map_inv₀,
    map_natCast]
  refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
  refine ((closedOfReal k).toAddMonoidHom.map_finsum_mem _ (Set.toFinite _)).trans
    (finsum_mem_congr rfl fun D _ => ?_)
  change closedOfReal k _ = _
  rw [closedOfReal_smul, closedOfReal_closedClass, Algebra.algebraMap_self, RingHom.id_apply]

/-- The terms of the series of a knot over `k` are the images of those over `ℝ`. -/
theorem closedOfReal_component_knotConfigurationSeries
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    closedOfReal k (component _ n (knotConfigurationSeries ℝ K)) =
      component _ n (knotConfigurationSeries k K) := by
  simp only [component_apply, knotConfigurationSeries, PowerSeries.coeff_mk,
    closedOfReal_knotConfigurationTerm]

/-- The terms of a power go to the terms of the power. -/
theorem closedOfReal_component_pow
    {x : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle)}
    {y : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle)}
    (h : ∀ n, closedOfReal k (component _ n x) = component _ n y) (j n : ℕ) :
    closedOfReal k (component _ n (x ^ j)) = component _ n (y ^ j) := by
  induction j generalizing n with
  | zero =>
    simp only [pow_zero, component_one, apply_ite (closedOfReal k), map_one, map_zero]
  | succ j ih =>
    simp only [pow_succ, GradedCompletion.component_mul, map_sum, map_mul, ih, h]

/-- The terms of the exponential of a multiple of the anomaly over `k` are the images of those
over `ℝ`. -/
theorem closedOfReal_component_exp_smul_bottTaubesAnomaly (c : ℝ) (n : ℕ) :
    closedOfReal k (component _ n (exp (c • bottTaubesAnomaly ℝ))) =
      component _ n (exp (algebraMap ℝ k c • bottTaubesAnomaly k)) := by
  have h : ∀ d, closedOfReal k (component _ d (c • bottTaubesAnomaly ℝ)) =
      component _ d (algebraMap ℝ k c • bottTaubesAnomaly k) := fun d => by
    simp only [map_smul, closedOfReal_smul, component_apply, bottTaubesAnomaly,
      PowerSeries.coeff_mk, closedOfReal_bottTaubesAnomalyTerm]
  simp only [component_apply, GradedCompletion.exp, PowerSeries.coeff_mk, map_sum,
    closedOfReal_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp := closedOfReal_component_pow k h j n
  simp only [component_apply, SubmonoidClass.coe_pow] at hp
  rw [hp]
  congr 1
  simp [map_inv₀]

/-- **The corrected series over `k` is the image of the one over `ℝ`.** -/
theorem ofReal_component_anomalyCorrectedSeries
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    closedOfReal k (component _ n (anomalyCorrectedSeries ℝ K)) =
      component _ n (anomalyCorrectedSeries k K) := by
  simp only [anomalyCorrectedSeries, correctByAnomaly, GradedCompletion.component_mul, map_sum,
    map_mul, closedOfReal_component_knotConfigurationSeries, Algebra.algebraMap_self,
    RingHom.id_apply, closedOfReal_component_exp_smul_bottTaubesAnomaly]

/-- **The corrected series over a real algebra takes one value on isotopic knots.** -/
theorem anomalyCorrectedSeries_congr_of_isotopicB
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : anomalyCorrectedSeries k K = anomalyCorrectedSeries k K' := by
  refine GradedCompletion.ext fun n => ?_
  have he : anomalyCorrectedSeries ℝ K = anomalyCorrectedSeries ℝ K' :=
    Invariance.correctByAnomaly_eq_of_flow (Invariance.knotConfigurationSeries_eq_exp_mul h)
  rw [← ofReal_component_anomalyCorrectedSeries, he, ofReal_component_anomalyCorrectedSeries]

end Jacobi

end
