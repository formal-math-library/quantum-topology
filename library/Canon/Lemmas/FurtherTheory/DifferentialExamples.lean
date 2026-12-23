/-
Groups of scalar matrices for the tests of differentials of representations.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.Gauge.ScalarMonoids
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Gauge.Serre
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Lie.Classical

/-!
# The circle and the positive rationals as groups of scalar matrices

* `FurtherTheory.positiveRational` with `FurtherTheory.parityTwo`: a group with Lie algebra zero
  and a discontinuous character of it.
* `FurtherTheory.circlePow m`: the `m`-th power as a representation of `U(1)`.
* `FurtherTheory.slInclusion`: the inclusion of `sl₂` in the matrices, which identifies it with the
  complexified Lie algebra of `SU(2)`.
-/

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace FurtherTheory

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The inclusion of `sl₂` in the `2 × 2` matrices. -/
def slInclusion : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule.subtype

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The inclusion of `sl₂` sends an element to its matrix. -/
theorem slInclusion_apply (x : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) : slInclusion x = x.val :=
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The inclusion of `sl₂` takes brackets to commutators. -/
theorem slInclusion_lie (x y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    slInclusion ⁅x, y⁆ = slInclusion x * slInclusion y - slInclusion y * slInclusion x :=
  Ring.lie_def x.1 y.1

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- `sl₂` is the complex span of the Lie algebra of `SU(2)`. -/
theorem range_slInclusion : LinearMap.range slInclusion =
    Submodule.span ℂ (Gauge.lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) := by
  ext M
  rw [Gauge.mem_span_lieAlgebra_specialUnitaryGroup_two, slInclusion, Submodule.range_subtype]
  rfl

/-- The Lie algebra of `SU(2)` meets `i` times itself in zero. -/
theorem I_smul_eq_zero_su2 (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X ∈ Gauge.lieAlgebra (specialUnitaryGroup (Fin 2) ℂ))
    (hIX : (RCLike.I : ℂ) • X ∈ Gauge.lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) :
    (RCLike.I : ℂ) • X = 0 := by
  have h1 := ((Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).1 hX).1
  have h2 := ((Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).1 hIX).1
  rw [Matrix.conjTranspose_smul, h1, RCLike.star_def, RCLike.conj_I, neg_smul_neg] at h2
  ext i j
  have h3 := congrFun (congrFun h2 i) j
  rw [Matrix.neg_apply] at h3
  exact self_eq_neg.1 h3

/-- The positive rational numbers as `1 × 1` matrices. -/
def positiveRational : Submonoid (Matrix (Fin 1) (Fin 1) ℂ) where
  carrier := {M | ∃ c : ℚ, 0 < c ∧ M = (c : ℂ) • 1}
  one_mem' := ⟨1, one_pos, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨c * d, mul_pos hc hd, by simp [smul_smul, mul_comm]⟩

/-- The sign `(-1) ^ v₂(c)` on the positive rationals `c`. -/
def parityTwo : positiveRational →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun g := (-1 : ℂ) ^ padicValRat 2 g.2.choose • 1
  map_one' := by
    have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0)
      (1 : positiveRational).2.choose_spec.2
    simp at h
    have hc : (1 : positiveRational).2.choose = 1 := by exact_mod_cast h.symm
    rw [hc]
    simp
  map_mul' a b := by
    have := Fact.mk Nat.prime_two
    have h : ((a * b).2.choose : ℂ) = a.2.choose * b.2.choose := by
      have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) (a * b).2.choose_spec.2
      have ha := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) a.2.choose_spec.2
      have hb := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) b.2.choose_spec.2
      simp [Matrix.mul_apply] at h1 ha hb
      rw [← h1, ha, hb]
    rw [show (a * b).2.choose = a.2.choose * b.2.choose by exact_mod_cast h,
      padicValRat.mul a.2.choose_spec.1.ne' b.2.choose_spec.1.ne', zpow_add₀ (by norm_num)]
    simp [smul_smul, mul_comm]

/-- Every positive rational has its inverse among them. -/
theorem positiveRational_exists_inv :
    ∀ g ∈ positiveRational, ∃ h ∈ positiveRational, h * g = 1 ∧ g * h = 1 := by
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨((c⁻¹ : ℚ) : ℂ) • 1, ⟨c⁻¹, inv_pos.2 hc, rfl⟩, ?_, ?_⟩ <;>
    simp [smul_smul, hc.ne']

/-- The Lie algebra of the positive rationals is zero: a curve in a countable set is constant. -/
theorem lieAlgebra_positiveRational : Gauge.lieAlgebra positiveRational = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨fun t => by
    rw [smul_zero, NormedSpace.exp_zero]; exact one_mem _, fun X hX => ?_⟩
  let f : ℝ → ℝ := fun t => (NormedSpace.exp (t • X) 0 0).re
  have hf : Continuous f := by
    have h : Continuous fun t : ℝ => NormedSpace.exp (t • X) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const X t).continuousAt
    exact Complex.continuous_re.comp (h.matrix_elem 0 0)
  have hc : (Set.range f).Countable := by
    refine (Set.countable_range fun c : ℚ => (c : ℝ)).mono ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, -, hc⟩ := hX t
    exact ⟨c, by simp [f, hc]⟩
  have hsub : (Set.range f).Subsingleton :=
    hc.isTotallyDisconnected _ subset_rfl (isPreconnected_range hf)
  have hone : ∀ t : ℝ, NormedSpace.exp (t • X) = 1 := fun t => by
    obtain ⟨c, -, hc⟩ := hX t
    have h1 : (c : ℝ) = 1 := by
      have h := hsub (Set.mem_range_self t) (Set.mem_range_self 0)
      simpa [f, hc] using h
    rw [hc, show c = 1 by exact_mod_cast h1]
    simp
  have h := hasDerivAt_exp_smul_const X (0 : ℝ)
  rw [funext hone] at h
  simpa using h.unique (hasDerivAt_const _ _)

/-- The parity sign is discontinuous: rationals with odd `2`-adic valuation tend to `1`. -/
theorem not_continuous_parityTwo : ¬ Continuous parityTwo := by
  intro hcont
  have := Fact.mk Nat.prime_two
  let q : ℕ → ℚ := fun j => 1 + 1 / 2 ^ (2 * j + 1)
  have hq : ∀ j, 0 < q j := fun j => by positivity
  let g : ℕ → positiveRational := fun j => ⟨(q j : ℂ) • 1, q j, hq j, rfl⟩
  have hg : Filter.Tendsto g Filter.atTop (nhds 1) := by
    refine tendsto_subtype_rng.2 ?_
    have h2 : Filter.Tendsto (fun j : ℕ => ((q j : ℚ) : ℝ)) Filter.atTop (nhds 1) := by
      have h := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).comp
        (Filter.tendsto_atTop_mono (fun j => by omega : ∀ j : ℕ, j ≤ 2 * j + 1)
          Filter.tendsto_id)).inv_tendsto_atTop
      simpa [q, Function.comp_def] using h.const_add (1 : ℝ)
    simpa [g] using ((Complex.continuous_ofReal.tendsto 1).comp h2).smul_const
      (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hv : ∀ j, parityTwo (g j) = -1 := fun j => by
    have hc : (g j).2.choose = q j := by
      have key : ∀ c : ℚ, (g j : Matrix (Fin 1) (Fin 1) ℂ) = (c : ℂ) • 1 → c = q j := fun c h => by
        have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
        simp [g] at h
        exact h.symm
      exact key _ (g j).2.choose_spec.2
    have hval : padicValRat 2 (q j) = -((2 * j + 1 : ℕ) : ℤ) := by
      have e : q j = ((2 ^ (2 * j + 1) + 1 : ℕ) : ℚ) / ((2 ^ (2 * j + 1) : ℕ) : ℚ) := by
        simp [q]
        field_simp
      rw [e, padicValRat.div (by positivity) (by positivity), padicValRat.of_nat,
          padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (by simp [Nat.pow_succ, Nat.dvd_add_right]),
        padicValNat.prime_pow]
      simp
    have e1 : ((-1 : ℂ) ^ (-((2 * j + 1 : ℕ) : ℤ))) = -1 := by
      rw [_root_.zpow_neg, zpow_natCast, Odd.neg_one_pow ⟨j, rfl⟩, inv_neg, inv_one]
    show (-1 : ℂ) ^ padicValRat 2 (g j).2.choose • (1 : Matrix (Fin 1) (Fin 1) ℂ) = -1
    rw [hc, hval, e1, neg_one_smul]
  have h := tendsto_nhds_unique ((hcont.tendsto 1).comp hg)
    (tendsto_const_nhds.congr fun j => (hv j).symm)
  rw [map_one] at h
  have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
  norm_num at h0

/-- The `m`-th power on `U(1)`. -/
def circlePow (m : ℕ) : unitaryGroup (Fin 1) ℂ →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun g := (g : Matrix (Fin 1) (Fin 1) ℂ) ^ m
  map_one' := by simp
  map_mul' a b := by
    have h : Commute (a : Matrix (Fin 1) (Fin 1) ℂ) b := by
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply, mul_comm]
    exact h.mul_pow m

/-- The complex span of the Lie algebra of `U(1)` is every `1 × 1` matrix. -/
theorem span_lieAlgebra_circle :
    Submodule.span ℂ (Gauge.lieAlgebra (unitaryGroup (Fin 1) ℂ)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun M => ?_
  have hI : (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∈
      Gauge.lieAlgebra (unitaryGroup (Fin 1) ℂ) :=
    (Gauge.mem_lieAlgebra_unitaryGroup_iff _).2 (by simp)
  convert Submodule.smul_mem _ (-Complex.I * M 0 0) (Submodule.subset_span hI) using 1
  ext i j
  fin_cases i
  fin_cases j
  simp
  linear_combination (M 0 0) * Complex.I_sq

end FurtherTheory

end
