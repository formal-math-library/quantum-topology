/-
Heisenberg evolutions of a constant Hamiltonian and their averages in time.
-/
import Canon.Lemmas.LatticeDynamics.LocalNet
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Heisenberg evolution and its smearing by a weight in time

For a self-adjoint element `H` of a C⋆-algebra, `heisenberg H t a` is `e^{itH} a e^{-itH}` and
`smearedEvolution W H a` is its integral against an integrable weight `W`, the form of the
generator of the spectral flow.

* `LatticeDynamics.heisenberg_eq_conj`: the evolution is the conjugation by a propagator.
* `LatticeDynamics.norm_smearedEvolution_le`: the bound by the integral of the weight.
* `LatticeDynamics.continuous_smearedEvolution`: continuity in the data.
-/

open MeasureTheory

namespace LatticeDynamics

variable {A : Type*} [CStarAlgebra A]

/-- The propagator `e^{-itH}` of a constant Hamiltonian. -/
noncomputable def expPropagator (H : A) (t : ℝ) : A :=
  NormedSpace.exp (-((Complex.I * (t : ℂ)) • H))

/-- The Heisenberg evolution `e^{itH} a e^{-itH}`. -/
noncomputable def heisenberg (H : A) (t : ℝ) (a : A) : A :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * a * NormedSpace.exp (-((Complex.I * (t : ℂ)) • H))

/-- The Heisenberg evolution averaged against a weight in time. -/
noncomputable def smearedEvolution (W : ℝ → ℝ) (H a : A) : A := ∫ t, W t • heisenberg H t a

/-- The propagator starts at the unit. -/
@[simp]
theorem expPropagator_zero (H : A) : expPropagator H 0 = 1 := by simp [expPropagator]

/-- The adjoint of the propagator. -/
theorem star_expPropagator {H : A} (hH : IsSelfAdjoint H) (t : ℝ) :
    star (expPropagator H t) = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
  rw [expPropagator, NormedSpace.star_exp]
  congr 1
  simp [star_smul, hH.star_eq]

/-- The evolution is conjugation by the propagator. -/
theorem heisenberg_eq_conj {H : A} (hH : IsSelfAdjoint H) (t : ℝ) (a : A) :
    heisenberg H t a = star (expPropagator H t) * a * expPropagator H t := by
  rw [star_expPropagator hH]; rfl

/-- The propagator of a self-adjoint Hamiltonian is unitary. -/
theorem expPropagator_mem_unitary {H : A} (hH : IsSelfAdjoint H) (t : ℝ) :
    expPropagator H t ∈ unitary A := by
  rw [Unitary.mem_iff, star_expPropagator hH, expPropagator]
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  constructor <;> rw [← NormedSpace.exp_add_of_commute] <;> simp [Commute.refl]

/-- The propagator solves `U' = -i H U`. -/
theorem hasDerivAt_expPropagator (H : A) (t : ℝ) :
    HasDerivAt (expPropagator H) (generatorField (fun _ => H) t (expPropagator H t)) t := by
  have h : expPropagator H = fun s : ℝ => NormedSpace.exp (s • -(Complex.I • H)) := by
    funext s
    rw [expPropagator, ← Complex.coe_smul, smul_neg, smul_smul, mul_comm]
  rw [h]
  refine (hasDerivAt_exp_smul_const' (-(Complex.I • H)) t).congr_deriv ?_
  simp [generatorField]

/-- The evolution does not increase the norm. -/
theorem norm_heisenberg_le {H : A} (hH : IsSelfAdjoint H) (t : ℝ) (a : A) :
    ‖heisenberg H t a‖ ≤ ‖a‖ := by
  rw [heisenberg_eq_conj hH]
  exact norm_star_mul_mul_le (expPropagator_mem_unitary hH t) a

/-- The evolution of a self-adjoint element is self-adjoint. -/
theorem isSelfAdjoint_heisenberg {H : A} (hH : IsSelfAdjoint H) (t : ℝ) {a : A}
    (ha : IsSelfAdjoint a) : IsSelfAdjoint (heisenberg H t a) := by
  rw [heisenberg_eq_conj hH]
  exact ha.conjugate' _

/-- The evolution is continuous in the Hamiltonian, the time and the element. -/
theorem continuous_heisenberg {α : Type*} [TopologicalSpace α] {H a : α → A} {t : α → ℝ}
    (hH : Continuous H) (ht : Continuous t) (ha : Continuous a) :
    Continuous fun x => heisenberg (H x) (t x) (a x) := by
  have h : Continuous fun x => (Complex.I * (t x : ℂ)) • H x :=
    (continuous_const.mul (Complex.continuous_ofReal.comp ht)).smul hH
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  exact ((NormedSpace.exp_continuous.comp h).mul ha).mul (NormedSpace.exp_continuous.comp h.neg)

/-- The weighted evolution is integrable in time. -/
theorem integrable_heisenberg {W : ℝ → ℝ} (hW : Integrable W) {H : A} (hH : IsSelfAdjoint H)
    (a : A) : Integrable fun t => W t • heisenberg H t a :=
  hW.smul_bdd ‖a‖ (continuous_heisenberg continuous_const continuous_id
    continuous_const).aestronglyMeasurable (.of_forall fun t => norm_heisenberg_le hH t a)

/-- The averaged evolution is bounded by the integral of the weight. -/
theorem norm_smearedEvolution_le {W : ℝ → ℝ} (hW : Integrable W) {H : A} (hH : IsSelfAdjoint H)
    (a : A) : ‖smearedEvolution W H a‖ ≤ (∫ t, |W t|) * ‖a‖ := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hW.norm).mul_const _) (.of_forall fun t => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_heisenberg_le hH t a) (norm_nonneg _)

/-- The averaged evolution of a self-adjoint element is self-adjoint. -/
theorem isSelfAdjoint_smearedEvolution (W : ℝ → ℝ) {H : A} (hH : IsSelfAdjoint H) {a : A}
    (ha : IsSelfAdjoint a) : IsSelfAdjoint (smearedEvolution W H a) := by
  rw [isSelfAdjoint_iff, smearedEvolution, ← starL'_apply ℝ,
    ← ContinuousLinearEquiv.integral_comp_comm]
  exact integral_congr_ae (.of_forall fun t => by
    simp [starL'_apply, (isSelfAdjoint_heisenberg hH t ha).star_eq])

/-- The averaged evolution of a sum is the sum of the averaged evolutions. -/
theorem smearedEvolution_sum {ι : Type*} (s : Finset ι) {W : ℝ → ℝ} (hW : Integrable W) {H : A}
    (hH : IsSelfAdjoint H) (a : ι → A) :
    smearedEvolution W H (∑ i ∈ s, a i) = ∑ i ∈ s, smearedEvolution W H (a i) := by
  simp only [smearedEvolution]
  rw [← integral_finsetSum s fun i _ => integrable_heisenberg hW hH (a i)]
  simp [heisenberg, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]

/-- The averaged evolution is continuous in the Hamiltonian and the element. -/
theorem continuous_smearedEvolution {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {W : ℝ → ℝ} (hW : Integrable W) {H a : α → A} (hH : Continuous H)
    (hsa : ∀ x, IsSelfAdjoint (H x)) (ha : Continuous a) :
    Continuous fun x => smearedEvolution W (H x) (a x) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  refine continuousAt_of_dominated (bound := fun t => |W t| * (‖a x₀‖ + 1))
    (.of_forall fun x => (integrable_heisenberg hW (hsa x) (a x)).aestronglyMeasurable) ?_
    ((hW.norm).mul_const _) (.of_forall fun t =>
      ((continuous_heisenberg hH continuous_const ha).const_smul (W t)).continuousAt)
  filter_upwards [ha.norm.continuousAt.eventually (eventually_le_nhds (lt_add_one ‖a x₀‖))]
    with x hx
  refine .of_forall fun t => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_heisenberg_le (hsa x) t _).trans hx) (norm_nonneg _)

/-- An evolution with Hamiltonian and element in a closed star subalgebra stays in it. -/
theorem heisenberg_mem {S : StarSubalgebra ℂ A} (hS : IsClosed (S : Set A)) {H a : A} (hH : H ∈ S)
    (ha : a ∈ S) (t : ℝ) : heisenberg H t a ∈ S := by
  have hexp : ∀ x ∈ S, NormedSpace.exp x ∈ S := fun x hx => by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact hS.mem_of_tendsto (NormedSpace.expSeries_summable' (𝕂 := ℂ) x).hasSum
      (.of_forall fun s => sum_mem fun n _ => SMulMemClass.smul_mem _ (pow_mem hx n))
  exact mul_mem (mul_mem (hexp _ (SMulMemClass.smul_mem _ hH)) ha)
    (hexp _ (neg_mem (SMulMemClass.smul_mem _ hH)))

end LatticeDynamics
