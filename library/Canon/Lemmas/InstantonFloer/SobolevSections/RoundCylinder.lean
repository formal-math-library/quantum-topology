/-
Solutions over the round cylinder `ℝ × S³` that are not regular points of dimension zero.
-/
import Canon.Lemmas.InstantonFloer.CobordismNorms
import Canon.Lemmas.InstantonFloer.SobolevSections.Adjoints
import Canon.Lemmas.InstantonFloer.SobolevSections.Comparison
import Canon.Lemmas.InstantonFloer.StandardCylinder
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Two solutions over the round cylinder

Over the whole cylinder `ℝ × S³` with the round metric the trivial connection solves the
anti-self-duality equations, and its linearised operator is not onto: the parallel sections are in
the cokernel.  The standard instanton solves them too, and its linearised operator is not injective,
since it can be translated.

## Main results

* `SingularInstanton.RoundCylinder.not_surjOn_zero`: the operator of the trivial connection.
* `SingularInstanton.RoundCylinder.not_injOn_standard`: the operator of the standard instanton.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology ENNReal
open Metric MeasureTheory Filter

noncomputable section

namespace SingularInstanton

namespace RoundCylinder

open SphereCylinder StandardCylinder SobolevData
open RampInstanton (ramp ramp_pos contDiff_ramp hasDerivAt_ramp)

/-- The data of the weighted spaces over the round cylinder. -/
abbrev data : SobolevData where
  slice := slices
  density _ _ := Real.sqrt (1 : Matrix (Fin 4) (Fin 4) ℝ).det
  density_nonneg _ _ := Real.sqrt_nonneg _
  norm := formNorm fun _ _ => 1
  isPointwiseNorm_norm := exists_formNorm_eq _
  valueNorm := selfDualNorm fun _ _ => 1
  isPointwiseNorm_valueNorm := exists_selfDualNorm_eq _

/-- The square of the pointwise norms, with the factor `1` for forms and `2` for values. -/
theorem energy_eq (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)) :
    data.energy data.norm u p = ‖(valueAt u p).1‖ ^ 2 + 1 * ∑ a, ‖(valueAt u p).2 a‖ ^ 2 ∧
      data.energy data.valueNorm u p =
        ‖(valueAt u p).1‖ ^ 2 + 2 * ∑ a, ‖(valueAt u p).2 a‖ ^ 2 := by
  constructor
  · simp only [energy, formNorm, valueAt, Matrix.det_one, Real.sqrt_one, one_mul]
    rw [Real.sq_sqrt]
    · simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm]
    · simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm]
      positivity
  · simp only [energy, selfDualNorm, valueAt, Matrix.det_one, Real.sqrt_one,
      one_mul]
    rw [Real.sq_sqrt]
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
      positivity

/-- A norm whose square is a positive combination of the squares of the components is quadratic. -/
theorem isQuadratic_of_energy_eq {S : SobolevData} {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {c : ℝ}
    (hc : 0 < c) (h : ∀ u p, S.energy N u p =
      ‖(valueAt u p).1‖ ^ 2 + c * ∑ a, ‖(valueAt u p).2 a‖ ^ 2) : S.IsQuadratic N where
  congr := fun {u w p} e => by rw [h, h, e]
  zero := fun p => by
    rw [h]
    simp [valueAt]
  nonneg := fun u p _ => by
    rw [h]
    positivity
  add_le := fun u w p _ => by
    have key : ∀ v v' : ℍ[ℝ], ‖v + v'‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖v'‖ ^ 2 := fun v v' => by
      nlinarith [norm_add_le v v', norm_nonneg (v + v'), norm_nonneg v, norm_nonneg v',
        sq_nonneg (‖v‖ - ‖v'‖)]
    have h1 := key (valueAt u p).1 (valueAt w p).1
    have h2 : ∑ a, ‖(valueAt u p).2 a + (valueAt w p).2 a‖ ^ 2 ≤
        2 * ∑ a, ‖(valueAt u p).2 a‖ ^ 2 + 2 * ∑ a, ‖(valueAt w p).2 a‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => key _ _
    rw [h, h, h, valueAt_add]
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    nlinarith
  smul := fun r u p _ => by
    rw [h, h, valueAt_smul]
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, ← Finset.mul_sum]
    ring
  aemeasurable := fun u _ => by
    simp only [funext fun p => h (ofClass u) p, valueAt_ofClass]
    have hu := u.aestronglyMeasurable
    exact (hu.fst.norm.aemeasurable.pow_const 2).add (AEMeasurable.const_mul
      (Finset.aemeasurable_fun_sum Finset.univ fun a _ => AEMeasurable.pow_const
        ((continuous_apply a).comp_aestronglyMeasurable hu.snd).norm.aemeasurable 2) c)
  bounds := fun K _ _ => ⟨min 1 c, lt_min one_pos hc, 1 + 3 * c, fun u p _ => by
    have h1 : ‖(valueAt u p).1‖ ≤ ‖valueAt u p‖ := norm_fst_le _
    have h2 : ∀ a, ‖(valueAt u p).2 a‖ ≤ ‖valueAt u p‖ := fun a =>
      (norm_le_pi_norm _ a).trans (norm_snd_le _)
    have h3 : ∑ a, ‖(valueAt u p).2 a‖ ^ 2 ≤ 3 * ‖valueAt u p‖ ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h2 a) 2).trans ?_
      simp
    have h4 : ‖valueAt u p‖ ^ 2 ≤
        ‖(valueAt u p).1‖ ^ 2 + ∑ a, ‖(valueAt u p).2 a‖ ^ 2 := by
      have h0 : 0 ≤ ∑ a, ‖(valueAt u p).2 a‖ ^ 2 := by positivity
      rcases le_total ‖(valueAt u p).1‖ ‖(valueAt u p).2‖ with e | e
      · rw [show ‖valueAt u p‖ = ‖(valueAt u p).2‖ from max_eq_right e]
        obtain ⟨a, ha⟩ : ∃ a, ‖(valueAt u p).2‖ = ‖(valueAt u p).2 a‖ := by
          obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
            fun a => ‖(valueAt u p).2 a‖₊
          exact ⟨a, by rw [Pi.norm_def, ha]; rfl⟩
        rw [ha]
        have := Finset.single_le_sum (f := fun a => ‖(valueAt u p).2 a‖ ^ 2)
          (fun a _ => by positivity) (Finset.mem_univ a)
        nlinarith [sq_nonneg ‖(valueAt u p).1‖]
      · rw [show ‖valueAt u p‖ = ‖(valueAt u p).1‖ from max_eq_left e]
        linarith
    rw [h]
    have h5 : 0 ≤ ∑ a, ‖(valueAt u p).2 a‖ ^ 2 := by positivity
    have h6 := sq_nonneg ‖(valueAt u p).1‖
    have h7 : ‖(valueAt u p).1‖ ^ 2 ≤ ‖valueAt u p‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    constructor
    · calc min 1 c * ‖valueAt u p‖ ^ 2
          ≤ min 1 c * (‖(valueAt u p).1‖ ^ 2 + ∑ a, ‖(valueAt u p).2 a‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (le_min zero_le_one hc.le)
        _ ≤ _ := by nlinarith [min_le_left 1 c, min_le_right 1 c]
    · nlinarith⟩

theorem isQuadratic_norm : data.IsQuadratic data.norm :=
  isQuadratic_of_energy_eq one_pos fun u p => (energy_eq u p).1

theorem isQuadratic_valueNorm : data.IsQuadratic data.valueNorm :=
  isQuadratic_of_energy_eq two_pos fun u p => (energy_eq u p).2

/-! ### Sections with a fixed value -/

/-- The section `g(t) v` with the fixed value `v`. -/
def constSection (g : ℝ → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : PairPath := fun t =>
  restrict (sphere 0 1) (fun _ => g t • v.1, fun a _ => g t • v.2 a)

variable {g k : ℝ → ℝ} {v : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])}

theorem constSection_apply (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (constSection g v t).1 x = g t • v.1 ∧ ∀ a, (constSection g v t).2 a x = g t • v.2 a := by
  simp [constSection, restrict, Set.indicator_of_mem (mem_sphere_zero_iff_norm.2 hx)]

theorem constSection_of_notMem (t : ℝ) {x : ℍ[ℝ]} (hx : x ∉ sphere (0 : ℍ[ℝ]) 1) :
    (constSection g v t).1 x = 0 ∧ ∀ a, (constSection g v t).2 a x = 0 :=
  ⟨Set.indicator_of_notMem hx _, fun _ => Set.indicator_of_notMem hx _⟩

theorem valueAt_constSection {p : ℝ × EuclideanSpace ℝ (Fin 4)} (hp : ‖toQuaternion p.2‖ = 1) :
    valueAt (constSection g v) p = g p.1 • v :=
  Prod.ext (constSection_apply p.1 hp).1 (funext (constSection_apply p.1 hp).2)

theorem aestronglyMeasurable_constSection (hg : Continuous g) :
    AEStronglyMeasurable (valueAt (constSection g v)) cylinderMeasure :=
  ((hg.comp continuous_fst).smul continuous_const).aestronglyMeasurable.congr
    (ae_norm_eq_one.mono fun _ hp => (valueAt_constSection hp).symm)

theorem constSection_add_smul (c : ℝ) :
    constSection g v + c • constSection k v = constSection (fun t => g t + c * k t) v := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    by_cases hx : x ∈ sphere (0 : ℍ[ℝ]) 1
  · simp [constSection, restrict, Set.indicator_of_mem hx, add_smul, mul_smul]
  · simp [constSection, restrict, Set.indicator_of_notMem hx]
  · simp [constSection, restrict, Set.indicator_of_mem hx, add_smul, mul_smul]
  · simp [constSection, restrict, Set.indicator_of_notMem hx]

/-- With a smooth function of compact support and an imaginary value it is a smooth section with
compact support. -/
theorem constSection_mem (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hv : v.1.re = 0 ∧ ∀ a, (v.2 a).re = 0) : constSection g v ∈ data.testSections := by
  have hn : ∀ {p : ℝ × ℍ[ℝ]}, p.2 ≠ 0 → ‖‖p.2‖⁻¹ • p.2‖ = 1 := fun hp => norm_inv_norm_smul hp
  refine ⟨((hg.comp contDiff_fst).smul (contDiff_const (c := v.1))).contDiffOn.congr
      fun p hp => (constSection_apply p.1 (hn hp)).1,
    fun a => ((hg.comp contDiff_fst).smul (contDiff_const (c := v.2 a))).contDiffOn.congr
      fun p hp => (constSection_apply p.1 (hn hp)).2 a, fun t x => ?_,
    tsupport g ×ˢ sphere 0 1, hc.isCompact.prod (isCompact_sphere _ _), fun p hp => hp.2,
    fun t x hx => ?_⟩
  · by_cases hx : x ∈ sphere (0 : ℍ[ℝ]) 1
    · obtain ⟨h1, h2⟩ := constSection_apply (g := g) (v := v) t (mem_sphere_zero_iff_norm.1 hx)
      simp [h1, h2, hv.1, hv.2]
    · obtain ⟨h1, h2⟩ := constSection_of_notMem (g := g) (v := v) t hx
      simp [h1, h2]
  · by_cases h : x ∈ sphere (0 : ℍ[ℝ]) 1
    · obtain ⟨h1, h2⟩ := constSection_apply (g := g) (v := v) t (mem_sphere_zero_iff_norm.1 h)
      have h0 : g t = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx ⟨h', h⟩
      simp [h1, h2, h0]
    · exact constSection_of_notMem t h

/-- Functions with a smaller absolute value give sections with a smaller norm. -/
theorem normSq_constSection_le {N : PairPath → ℝ → ℍ[ℝ] → ℝ} (hN : data.IsQuadratic N)
    (hg : Continuous g) (hk : Continuous k) {r : ℝ} (h : ∀ t, |g t| ≤ r * k t) (ε : ℝ) :
    data.normSq N ε (toClass (constSection g v)) ≤
      ENNReal.ofReal (r ^ 2) * data.normSq N ε (toClass (constSection k v)) := by
  rw [normSq_eq, normSq_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_norm_eq_one, coeFn_toClass (aestronglyMeasurable_constSection (v := v) hg),
    coeFn_toClass (aestronglyMeasurable_constSection (v := v) hk)] with p hp h1 h2
  have hs : toQuaternion p.2 ∈ data.slice p.1 := mem_sphere_zero_iff_norm.2 hp
  have key : ∀ {g : ℝ → ℝ}, toClass (constSection g v) p = valueAt (constSection g v) p →
      data.energy N (ofClass (toClass (constSection g v))) p =
        g p.1 ^ 2 * data.energy N (constSection (fun _ => 1) v) p := fun {g} h => by
    rw [← hN.smul _ _ _ hs]
    refine hN.congr ?_
    rw [valueAt_ofClass, h, valueAt_smul, Pi.smul_apply, valueAt_constSection hp,
      valueAt_constSection hp, one_smul]
  rw [key h1, key h2, ← ENNReal.ofReal_mul (sq_nonneg r)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : g p.1 ^ 2 ≤ r ^ 2 * k p.1 ^ 2 := by
    rw [← mul_pow, ← sq_abs (g p.1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h p.1) 2
  have h0 := hN.nonneg (constSection (fun _ => 1) v) p hs
  have := Real.exp_pos (2 * ε * p.1)
  calc Real.exp (2 * ε * p.1) * (g p.1 ^ 2 * data.energy N (constSection (fun _ => 1) v) p)
      ≤ Real.exp (2 * ε * p.1) *
          (r ^ 2 * k p.1 ^ 2 * data.energy N (constSection (fun _ => 1) v) p) := by gcongr
    _ = _ := by ring

/-- The section `(1 + t²)⁻¹ v` is square integrable. -/
theorem normSq_inv_lt_top {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {c : ℝ} (h : ∀ u p, data.energy N u p =
      ‖(valueAt u p).1‖ ^ 2 + c * ∑ a, ‖(valueAt u p).2 a‖ ^ 2) :
    data.normSq N 0 (toClass (constSection (fun t => (1 + t ^ 2)⁻¹) v)) < ⊤ := by
  have hk : Continuous fun t : ℝ => (1 + t ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t => by positivity
  set q : ℝ := ‖v.1‖ ^ 2 + c * ∑ a, ‖v.2 a‖ ^ 2
  have hi : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (1 + p.1 ^ 2)⁻¹ * |q|)
      cylinderMeasure := integrable_inv_one_add_sq.mul_prod (integrable_const |q|)
  rw [normSq_eq]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hi.lintegral_lt_top
  filter_upwards [ae_norm_eq_one, coeFn_toClass (aestronglyMeasurable_constSection (v := v) hk)]
    with p hp h1
  refine ENNReal.ofReal_le_ofReal ?_
  rw [h, valueAt_ofClass, h1, valueAt_constSection hp]
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum,
    mul_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs, sq_abs]
  have h2 : (1 + p.1 ^ 2)⁻¹ ^ 2 ≤ (1 + p.1 ^ 2)⁻¹ := by
    have h3 : (1 + p.1 ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg p.1])
    have h4 : 0 ≤ (1 + p.1 ^ 2)⁻¹ := by positivity
    nlinarith
  calc (1 + p.1 ^ 2)⁻¹ ^ 2 * ‖v.1‖ ^ 2 + c * ((1 + p.1 ^ 2)⁻¹ ^ 2 * ∑ a, ‖v.2 a‖ ^ 2)
      = (1 + p.1 ^ 2)⁻¹ ^ 2 * q := by ring
    _ ≤ (1 + p.1 ^ 2)⁻¹ ^ 2 * |q| := by gcongr; exact le_abs_self q
    _ ≤ (1 + p.1 ^ 2)⁻¹ * |q| := by gcongr

/-- Against a parallel section in the direction of the time the operator of the trivial connection
is the derivative in the time. -/
theorem integralAgainst_operator (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {φ : PairPath}
    (hφ : φ ∈ data.testSections) :
    integralAgainst (constSection g (imUnit 0, 0)) (cobordismOperator slices (fun _ _ => 1) 0 0 φ) =
      -integralAgainst (constSection (deriv g) (imUnit 0, 0)) φ := by
  have h1 : φ ∈ testPairs (sphere 0 1) := by
    rw [← testSections_cylinderData (sphere 0 1) 1]
    exact hφ
  set η : ℝ → ℍ[ℝ] → ℍ[ℝ] := fun t => (constSection g (imUnit 0, 0) t).1
  have hη : η ∈ testFunctions (sphere 0 1) := by
    have e := constSection_mem hg hc (v := (imUnit 0, 0)) ⟨re_imUnit 0, fun _ => rfl⟩
    rw [show data.testSections = _ from testSections_cylinderData (sphere 0 1) 1] at e
    exact e.1
  have e : ∀ (h : ℝ → ℝ) (u : PairPath), integralAgainst (constSection h (imUnit 0, 0)) u =
      pairing (fun t => (constSection h (imUnit 0, 0) t).1) fun t => (u t).1 := fun h u => by
    have hz : ∀ t a x, (constSection h (imUnit 0, 0) t).2 a x = 0 := fun t a x => by
      simp [constSection, restrict]
    simp [integralAgainst, pairing, valueAt, hz]
  have h2 := deriv_mem_testFunctions h1.1
  have h3 := fun k => frameDeriv_mem_testFunctions k (h1.2 k)
  have i1 := integrable_inner_testFunctions hη h2
  have i2 := fun k => integrable_inner_testFunctions hη (h3 k)
  have e1 : pairing η (fun t => (cobordismOperator slices (fun _ _ => 1) 0 0 φ t).1) =
      pairing η (fun t x => deriv (fun s => (φ s).1 x) t) +
        ∑ k, pairing η fun t => frameDeriv k ((φ t).2 k) := by
    simp only [pairing]
    rw [← integral_finsetSum _ fun a _ => i2 a,
      ← integral_add i1 (integrable_finsetSum _ fun a _ => i2 a)]
    refine integral_congr_ae (ae_norm_eq_one.mono fun p hp => ?_)
    have h := cobordismOperator_fst 0 0 φ p.1 hp
    simp only [h, inner_add_right, inner_sum]
    simp [Ring.lie_def]
  have e2 : ∀ k, pairing η (fun t => frameDeriv k ((φ t).2 k)) = 0 := fun k => by
    rw [pairing_frameDeriv k hη (h1.2 k), neg_eq_zero]
    refine (integral_congr_ae (ae_norm_eq_one.mono fun p hp => ?_)).trans (integral_zero _ _)
    have h := frameDeriv_congr_sphere k (f := η p.1) (g := fun _ => g p.1 • imUnit 0)
      (fun y hy => (constSection_apply p.1 hy).1) hp
    simp only [h, frameDeriv_const, inner_zero_left]
  rw [e, e, e1, Finset.sum_eq_zero fun k _ => e2 k, add_zero, pairing_deriv hη h1.1]
  refine congrArg Neg.neg (integral_congr_ae (ae_norm_eq_one.mono fun p hp => ?_))
  have h : deriv (fun s => η s (toQuaternion p.2)) p.1 = deriv g p.1 • imUnit 0 := by
    rw [show (fun s => η s (toQuaternion p.2)) = fun s => g s • imUnit 0 from
      funext fun s => (constSection_apply s hp).1]
    exact ((hg.differentiable (by simp) p.1).hasDerivAt.smul_const _).deriv
  simp only [h, (constSection_apply (g := deriv g) (v := (imUnit 0, 0)) p.1 hp).1]

/-- The operator of the trivial connection on the components of a section. -/
theorem cobordismOperator_zero_apply (u : PairPath) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (cobordismOperator slices (fun _ _ => 1) 0 0 u t).1 x =
        deriv (fun s => (u s).1 x) t + ∑ k, frameDeriv k ((u t).2 k) x ∧
      ∀ k, (cobordismOperator slices (fun _ _ => 1) 0 0 u t).2 k x =
        deriv (fun s => (u s).2 k x) t + (-frameDeriv k (u t).1 x +
          frameDeriv (k + 1) ((u t).2 (k + 2)) x - frameDeriv (k + 2) ((u t).2 (k + 1)) x -
            (2 : ℝ) • (u t).2 k x) := by
  refine ⟨by simp [cobordismOperator_fst 0 0 u t hx, Ring.lie_def], fun k => ?_⟩
  simp only [cobordismOperator, restrict, Set.indicator_of_mem (mem_sphere_zero_iff_norm.2 hx),
    PointCylinder.selfDualPart_round, electric, covDeriv, covCurl]
  simp [Ring.lie_def]
  module

/-- Without perturbation the operator of the trivial connection has an adjoint on the smooth
sections with compact support. -/
theorem hasPairAdjoint_zero :
    HasPairAdjoint (sphere 0 1) (cobordismOperator slices (fun _ _ => 1) 0 0) := by
  have congr : ∀ {R R' : PairPath → ℝ → ℍ[ℝ] → ℍ[ℝ]}, HasAdjoint (sphere 0 1) R →
      (∀ φ t x, ‖x‖ = 1 → R' φ t x = R φ t x) →
      (∀ φ t, ∀ x ∉ sphere (0 : ℍ[ℝ]) 1, R' φ t x = 0) → HasAdjoint (sphere 0 1) R' :=
    fun {R R'} h h1 h2 => h.congr fun φ hφ => funext fun t => funext fun x => by
      obtain ⟨-, -, K, -, hK, h0⟩ := h.mapsTo φ hφ
      by_cases hx : x ∈ sphere (0 : ℍ[ℝ]) 1
      · exact h1 φ t x (mem_sphere_zero_iff_norm.1 hx)
      · rw [h2 φ t x hx, h0 t x fun h => hx (hK _ h)]
  refine ⟨congr (HasAdjoint.fst.deriv.add (HasAdjoint.sum fun k => (HasAdjoint.snd k).frameDeriv k))
    (fun φ t x hx => (cobordismOperator_zero_apply φ t hx).1)
    fun φ t x hx => Set.indicator_of_notMem hx _, fun k => congr ((HasAdjoint.snd k).deriv.add
      ((((HasAdjoint.fst.frameDeriv k).smul (c := fun _ _ => -1) fun _ _ => contDiffAt_const).add
        ((HasAdjoint.snd (k + 2)).frameDeriv (k + 1))).sub
          ((HasAdjoint.snd (k + 1)).frameDeriv (k + 2)) |>.sub
            ((HasAdjoint.snd k).smul (c := fun _ _ => 2) fun _ _ => contDiffAt_const)))
    (fun φ t x hx => ?_) fun φ t x hx => Set.indicator_of_notMem hx _⟩
  simp [(cobordismOperator_zero_apply φ t hx).2]

/-- It carries smooth sections with compact support to such sections. -/
theorem cobordismOperator_zero_mem {φ : PairPath} (hφ : φ ∈ data.testSections) :
    cobordismOperator slices (fun _ _ => 1) 0 0 φ ∈ data.testSections := by
  have hpairs : data.testSections = testPairs (sphere 0 1) := testSections_cylinderData _ 1
  rw [hpairs] at hφ ⊢
  exact hasPairAdjoint_zero.mapsTo hφ

/-- The same holds for the closure of the operator. -/
theorem integralAgainst_image (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {ε : ℝ}
    {u w : SectionClass}
    (h : data.IsImage (cobordismOperator slices (fun _ _ => 1) 0 0) ε u w) :
    integralAgainst (constSection g (imUnit 0, 0)) (ofClass w) =
      -integralAgainst (constSection (deriv g) (imUnit 0, 0)) (ofClass u) := by
  obtain ⟨hu, hw, φ, hφ, h1, h2⟩ := h
  have hi : ((imUnit 0, 0) : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])).1.re = 0 ∧
      ∀ a, (((imUnit 0, 0) : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])).2 a).re = 0 := ⟨re_imUnit 0, fun _ => rfl⟩
  have e1 := tendsto_integralAgainst isQuadratic_valueNorm (constSection_mem hg hc hi) hw.2 h2
  have e2 := tendsto_integralAgainst isQuadratic_norm
    (constSection_mem (contDiff_infty_iff_deriv.1 hg).2 hc.deriv hi) hu.2 h1
  refine tendsto_nhds_unique e1 (e2.neg.congr fun n => ?_)
  rw [integralAgainst_congr _ (valueAt_ofClass_toClass (aestronglyMeasurable_of_test (hφ n))),
    integralAgainst_congr _ (valueAt_ofClass_toClass
      (aestronglyMeasurable_of_test (cobordismOperator_zero_mem (hφ n)))),
    integralAgainst_operator hg hc (hφ n)]

/-- A bump function of the time. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump function stretched by the factor `R`. -/
def wideBump (R t : ℝ) : ℝ := bump (t / R)

theorem contDiff_wideBump (R : ℝ) : ContDiff ℝ ∞ (wideBump R) :=
  bump.contDiff.comp (contDiff_id.div_const R)

theorem wideBump_eq_one {R t : ℝ} (hR : 0 < R) (ht : |t| ≤ R) : wideBump R t = 1 :=
  bump.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hR]
    exact (div_le_one hR).2 ht)

theorem wideBump_mem (R t : ℝ) : wideBump R t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bump.nonneg, bump.le_one⟩

theorem wideBump_eq_zero {R t : ℝ} (hR : 0 < R) (ht : 2 * R ≤ |t|) : wideBump R t = 0 :=
  bump.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hR]
    exact (le_div_iff₀ hR).2 ht)

theorem hasCompactSupport_wideBump {R : ℝ} (hR : 0 < R) : HasCompactSupport (wideBump R) :=
  HasCompactSupport.intro (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun t ht =>
    wideBump_eq_zero hR (by
      by_contra h
      exact ht (abs_le.1 (not_le.1 h).le))

/-- The derivative of a stretched bump function is small. -/
theorem deriv_wideBump (R t : ℝ) : deriv (wideBump R) t = deriv bump (t / R) / R := by
  have h : HasDerivAt (wideBump R) (deriv bump (t / R) * (1 / R)) t :=
    ((bump.contDiff (n := 1)).differentiable one_ne_zero (t / R)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const R)
  rw [h.deriv]
  ring

/-- The integral of the bump function over the cylinder is positive. -/
theorem integral_wideBump :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => wideBump 1 p.1) cylinderMeasure ∧
      0 < ∫ p, wideBump 1 p.1 ∂cylinderMeasure := by
  have hmc : Continuous (wideBump 1) := (contDiff_wideBump 1).continuous
  have hi : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => wideBump 1 p.1) cylinderMeasure :=
    ((hmc.integrable_of_hasCompactSupport (hasCompactSupport_wideBump one_pos)).mul_prod
      (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun p => mul_one _)
  refine ⟨hi, ?_⟩
  rw [integral_cylinderMeasure (F := fun t _ => wideBump 1 t) hi]
  simp only [sphereIntegral_const (wideBump 1 _)]
  rw [integral_mul_const]
  refine mul_pos (hmc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hasCompactSupport_wideBump one_pos) (fun t => (wideBump_mem 1 t).1) (x := 0) ?_)
    sphereIntegral_one_pos
  rw [wideBump_eq_one one_pos (by simp)]
  exact one_ne_zero

/-- The operator of the trivial connection is not onto: the parallel sections are in the
cokernel. -/
theorem not_surjOn_zero :
    ¬Set.SurjOn (data.extend (cobordismOperator slices (fun _ _ => 1) 0 0) 0)
      (data.domain (cobordismOperator slices (fun _ _ => 1) 0 0) 0) (data.values 0) := by
  intro hsurj
  set m := wideBump 1 with hm
  have hmc : Continuous m := (contDiff_wideBump 1).continuous
  have hcl := coeFn_toClass (aestronglyMeasurable_constSection (v := (imUnit 0, 0)) hmc)
  set w : SectionClass := toClass (constSection m (imUnit 0, 0))
  have hw : w ∈ data.values 0 := by
    refine ⟨?_, lt_of_le_of_lt (normSq_constSection_le isQuadratic_valueNorm hmc
      (k := fun t => (1 + t ^ 2)⁻¹) (Continuous.inv₀ (by fun_prop) fun t => by positivity)
      (r := 5) (fun t => ?_) 0)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (normSq_inv_lt_top fun u p => (energy_eq u p).2))⟩
    · filter_upwards [hcl, ae_norm_eq_one] with p h1 hp
      rw [h1, valueAt_constSection hp]
      exact ⟨by simp [re_imUnit], fun _ => by simp,
        fun h => (h (mem_sphere_zero_iff_norm.2 hp)).elim⟩
    · rw [abs_of_nonneg (wideBump_mem 1 t).1, ← div_eq_mul_inv]
      rcases le_or_gt (2 * 1) |t| with ht | ht
      · rw [wideBump_eq_zero one_pos ht]
        positivity
      · rw [le_div_iff₀ (by positivity)]
        nlinarith [(wideBump_mem 1 t).2, (wideBump_mem 1 t).1, sq_abs t, abs_nonneg t]
  -- the integral of `w` against a wide section
  obtain ⟨c, hc, hcR⟩ : ∃ c > 0, ∀ R ≥ 2,
      integralAgainst (constSection (wideBump R) (imUnit 0, 0)) (ofClass w) = c := by
    refine ⟨_, integral_wideBump.2, fun R hR => ?_⟩
    rw [integralAgainst_eq]
    refine integral_congr_ae ?_
    filter_upwards [hcl, ae_norm_eq_one] with p h1 hp
    rw [valueAt_ofClass, h1, valueAt_constSection hp, valueAt_constSection hp]
    have e : m p.1 * wideBump R p.1 = m p.1 := by
      rcases le_or_gt |p.1| R with h | h
      · rw [wideBump_eq_one (by linarith) h, mul_one]
      · rw [hm, wideBump_eq_zero one_pos (by linarith), zero_mul]
    simpa [valueInner, inner_smul_left, inner_smul_right, norm_imUnit] using e
  obtain ⟨u, -, he⟩ := hsurj hw
  have him : data.IsImage (cobordismOperator slices (fun _ _ => 1) 0 0) 0 u w := by
    by_cases h : ∃! w', data.IsImage (cobordismOperator slices (fun _ _ => 1) 0 0) 0 u w'
    · rw [SobolevData.extend, dif_pos h] at he
      exact he ▸ h.choose_spec.1
    · rw [SobolevData.extend, dif_neg h] at he
      refine absurd (hcR 2 le_rfl) (ne_of_lt (lt_of_eq_of_lt ?_ hc))
      rw [← he, integralAgainst_eq]
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
        (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p hp
      rw [valueAt_ofClass, hp]
      simp [valueInner]
  -- the integral of `u` against the derivative of a wide section is small
  have hu : Integrable (fun p => data.energy data.norm (ofClass u) p) cylinderMeasure := by
    have h1 : AEMeasurable (data.energy data.norm (ofClass u)) cylinderMeasure :=
      isQuadratic_norm.aemeasurable u (isSupported_of_mem him.1)
    refine (lintegral_ofReal_ne_top_iff_integrable h1.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)).1 ?_
    · show 0 ≤ data.energy data.norm (ofClass u) p
      rw [(energy_eq _ p).1]
      positivity
    · have h2 := him.1.2
      rw [normSq_eq] at h2
      simpa using h2.ne
  set U := ∫ p, data.energy data.norm (ofClass u) p ∂cylinderMeasure
  set B := ∫ t, deriv bump t ^ 2
  set vol := sphereIntegral fun _ => (1 : ℝ)
  have key : ∀ n : ℝ, 2 ≤ n → 2 * n * c ≤ vol * B + U := fun n hn => by
    have hn0 : 0 < n := by linarith
    have hR : (2 : ℝ) ≤ n ^ 2 := by nlinarith
    have hR0 : 0 < n ^ 2 := by positivity
    have e := integralAgainst_image (contDiff_wideBump (n ^ 2)) (hasCompactSupport_wideBump hR0) him
    rw [hcR _ hR] at e
    have hd : ∀ t, deriv (wideBump (n ^ 2)) t = deriv bump (t / n ^ 2) / n ^ 2 := deriv_wideBump _
    have hsq : ∫ t, deriv (wideBump (n ^ 2)) t ^ 2 = B / n ^ 2 := by
      simp only [hd, div_pow]
      rw [integral_div, Measure.integral_comp_div (fun t => deriv bump t ^ 2), abs_of_pos hR0,
        smul_eq_mul]
      field_simp
      rfl
    have hi1 : Integrable fun t => deriv (wideBump (n ^ 2)) t ^ 2 := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact ((contDiff_infty_iff_deriv.1 (contDiff_wideBump _)).2.continuous).pow 2
      · exact (hasCompactSupport_wideBump hR0).deriv.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
    have hi2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
        deriv (wideBump (n ^ 2)) p.1 ^ 2) cylinderMeasure :=
      (hi1.mul_prod (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun p => mul_one _)
    have hint : ∫ p, deriv (wideBump (n ^ 2)) p.1 ^ 2 ∂cylinderMeasure = vol * B / n ^ 2 := by
      rw [integral_cylinderMeasure (F := fun t _ => deriv (wideBump (n ^ 2)) t ^ 2) hi2]
      simp only [sphereIntegral_const (_ ^ 2)]
      rw [integral_mul_const, hsq]
      ring
    have hle : c ≤ ∫ p, (n / 2 * deriv (wideBump (n ^ 2)) p.1 ^ 2 +
        1 / (2 * n) * data.energy data.norm (ofClass u) p) ∂cylinderMeasure := by
      have hI : Integrable (fun p => n / 2 * deriv (wideBump (n ^ 2)) p.1 ^ 2 +
          1 / (2 * n) * data.energy data.norm (ofClass u) p) cylinderMeasure :=
        (hi2.const_mul _).add (hu.const_mul _)
      refine (le_abs_self c).trans ?_
      rw [e, abs_neg, integralAgainst_eq, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hI ?_
      filter_upwards [ae_norm_eq_one] with p hp
      rw [valueAt_ofClass, valueAt_constSection hp, (energy_eq _ p).1, valueAt_ofClass]
      set d := deriv (wideBump (n ^ 2)) p.1
      have h1 : |valueInner (d • (imUnit 0, 0)) (u p)| ≤ |d| * ‖(u p).1‖ := by
        have h2 := abs_real_inner_le_norm (imUnit 0) (u p).1
        rw [norm_imUnit, one_mul] at h2
        simpa [valueInner, inner_smul_left, abs_mul] using
          mul_le_mul_of_nonneg_left h2 (abs_nonneg d)
      have h3 : 0 ≤ ∑ a, ‖(u p).2 a‖ ^ 2 := by positivity
      have h4 : |d| * ‖(u p).1‖ ≤ n / 2 * d ^ 2 + 1 / (2 * n) * ‖(u p).1‖ ^ 2 := by
        rw [← sq_abs d]
        have h5 := sq_nonneg (n * |d| - ‖(u p).1‖)
        have h6 : n / 2 * |d| ^ 2 + 1 / (2 * n) * ‖(u p).1‖ ^ 2 - |d| * ‖(u p).1‖ =
            (n * |d| - ‖(u p).1‖) ^ 2 / (2 * n) := by
          field_simp
          ring
        have h7 : 0 ≤ (n * |d| - ‖(u p).1‖) ^ 2 / (2 * n) := by positivity
        linarith
      have h8 : 1 / (2 * n) * ‖(u p).1‖ ^ 2 ≤
          1 / (2 * n) * (‖(u p).1‖ ^ 2 + 1 * ∑ a, ‖(u p).2 a‖ ^ 2) := by
        gcongr
        linarith
      exact h1.trans (h4.trans (by linarith))
    rw [integral_add (hi2.const_mul _) (hu.const_mul _), integral_const_mul, integral_const_mul,
      hint] at hle
    have h1 : n / 2 * (vol * B / n ^ 2) + 1 / (2 * n) * U = (vol * B + U) / (2 * n) := by
      field_simp
    rw [h1, le_div_iff₀ (by positivity)] at hle
    linarith
  have h2 := key 2 le_rfl
  have h3 := key (max 2 ((vol * B + U) / c)) (le_max_left _ _)
  have h4 : (vol * B + U) / c ≤ max 2 ((vol * B + U) / c) := le_max_right _ _
  rw [div_le_iff₀ hc] at h4
  linarith

/-- The Maurer-Cartan form with a function of the time as a section with a fixed value. -/
theorem thetaPath_eq (f : ℝ → ℝ) : thetaPath f = constSection f (0, imUnit) := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    by_cases hx : x ∈ sphere (0 : ℍ[ℝ]) 1
  · rw [(thetaPath_apply f t (mem_sphere_zero_iff_norm.1 hx)).1,
      (constSection_apply t (mem_sphere_zero_iff_norm.1 hx)).1, smul_zero]
  · rw [(constSection_of_notMem t hx).1]
    exact Set.indicator_of_notMem hx _
  · rw [(thetaPath_apply f t (mem_sphere_zero_iff_norm.1 hx)).2,
      (constSection_apply t (mem_sphere_zero_iff_norm.1 hx)).2]
  · rw [(constSection_of_notMem t hx).2]
    exact Set.indicator_of_notMem hx _

/-- The linearised operator of the standard instanton is not injective: the velocity of its
translations is in the kernel. -/
theorem not_injOn_standard :
    ¬Set.InjOn (data.extend (cobordismOperator slices (fun _ _ => 1) 0 connection) 0)
      (data.domain (cobordismOperator slices (fun _ _ => 1) 0 connection) 0) := by
  intro hinj
  set D := cobordismOperator slices (fun _ _ => 1) 0 connection
  set f : ℝ → ℝ := fun t => 2 * ramp t * (1 - ramp t) with hf
  set k : ℝ → ℝ := fun t => (1 + t ^ 2)⁻¹
  have hk : Continuous k := Continuous.inv₀ (by fun_prop) fun t => by positivity
  have hfs : ContDiff ℝ ∞ f := (contDiff_const.mul contDiff_ramp).mul
    (contDiff_const.sub contDiff_ramp)
  obtain ⟨C, hC⟩ := velocity_bounds
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hC 0).1
    simpa using h
  obtain ⟨B, hB⟩ := (bump.hasCompactSupport.deriv).exists_bound_of_continuous
    (contDiff_infty_iff_deriv.1 bump.contDiff).2.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hexp : ∀ t : ℝ, Real.exp (-|t|) ≤ 2 * k t := fun t => by
    have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg t)
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (Real.exp_pos _)]
    nlinarith [sq_abs t, abs_nonneg t]
  have hdecay : ∀ n : ℝ, 0 < n → ∀ t, n ≤ |t| → |f t| ≤ 2 * C / n * k t := fun n hn t ht => by
    have h1 : Real.exp (-|t|) ≤ n⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hn (ht.trans ((lt_add_one _).le.trans (Real.add_one_le_exp _)))
    have h2 : Real.exp (-2 * |t|) = Real.exp (-|t|) * Real.exp (-|t|) := by
      rw [← Real.exp_add]
      ring_nf
    calc |f t| ≤ C * (Real.exp (-|t|) * Real.exp (-|t|)) := h2 ▸ (hC t).1
      _ ≤ C * (n⁻¹ * (2 * k t)) := by
        have := Real.exp_pos (-|t|)
        gcongr
        exact hexp t
      _ = 2 * C / n * k t := by ring
  have hd : ∀ t, deriv f t + (4 * ramp t - 2) * f t = 0 := fun t => by
    have h := (((hasDerivAt_ramp t).const_mul 2).mul ((hasDerivAt_ramp t).const_sub 1)).deriv
    rw [show deriv f t = _ from h]
    simp only [hf]
    ring
  have hmeas := fun {g : ℝ → ℝ} (hg : Continuous g) =>
    aestronglyMeasurable_constSection (v := (0, imUnit)) hg
  set φ : ℕ → PairPath := fun n => constSection (fun t => wideBump (n + 1) t * f t) (0, imUnit)
  have hφs : ∀ n : ℕ, ContDiff ℝ ∞ fun t => wideBump (n + 1) t * f t := fun n =>
    (contDiff_wideBump _).mul hfs
  have hDφ : ∀ n : ℕ, D (φ n) = constSection (fun t => deriv (wideBump (n + 1)) t * f t)
      (0, imUnit) := fun n => by
    rw [← thetaPath_eq, show φ n = _ from (thetaPath_eq _).symm]
    refine (cobordismOperator_thetaPath ((hφs n).differentiable (by simp)) ramp).trans
      (congrArg thetaPath (funext fun t => ?_))
    have h := (((contDiff_wideBump (n + 1)).differentiable (by simp) t).hasDerivAt.mul
      (hfs.differentiable (by simp) t).hasDerivAt).deriv
    rw [show deriv (fun t => wideBump (n + 1) t * f t) t = _ from h]
    linear_combination wideBump (n + 1) t * hd t
  -- the estimates
  have hlim : ∀ {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {c : ℝ}, 0 < c → (∀ u p, data.energy N u p =
      ‖(valueAt u p).1‖ ^ 2 + c * ∑ a, ‖(valueAt u p).2 a‖ ^ 2) → ∀ (h : ℕ → ℝ → ℝ) (K : ℝ),
      (∀ n, Continuous (h n)) → (∀ n t, |h n t| ≤ K / (n + 1) * k t) →
      Tendsto (fun n => data.normSq N 0 (toClass (constSection (h n) (0, imUnit)))) atTop (𝓝 0) :=
    fun {N c} hc he h K hh hb => by
    have hN := isQuadratic_of_energy_eq hc he
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal ((K / (n + 1)) ^ 2)) atTop (𝓝 0) := by
      have h2 := ((tendsto_const_div_atTop_nhds_zero_nat K).comp (tendsto_add_atTop_nat 1)).pow 2
      have h3 := ENNReal.tendsto_ofReal h2
      simpa [Function.comp_def] using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n : ℕ => ENNReal.ofReal ((K / (n + 1)) ^ 2) *
        data.normSq N 0 (toClass (constSection k (0, imUnit)))) ?_ (fun _ => bot_le) fun n =>
      normSq_constSection_le hN (hh n) hk (hb n) 0
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr (normSq_inv_lt_top (v := (0, imUnit)) he).ne)
    rwa [zero_mul] at h2
  have hfk : ∀ t, |f t| ≤ C * k t := fun t => (hC t).1.trans (by
    have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg (2 * t))
    rw [abs_mul, abs_two] at h1
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [neg_mul, Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [sq_abs t, abs_nonneg t])
  have hcl := coeFn_toClass (hmeas hfs.continuous)
  have hu : toClass (constSection f (0, imUnit)) ∈ data.squareIntegrable data.norm 0 := by
    refine ⟨?_, lt_of_le_of_lt (normSq_constSection_le isQuadratic_norm hfs.continuous hk hfk 0)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (normSq_inv_lt_top fun u p => (energy_eq u p).1))⟩
    filter_upwards [hcl, ae_norm_eq_one] with p h1 hp
    rw [h1, valueAt_constSection hp]
    exact ⟨by simp, fun a => by simp [re_imUnit],
      fun h => (h (mem_sphere_zero_iff_norm.2 hp)).elim⟩
  have him : data.IsImage D 0 (toClass (constSection f (0, imUnit))) 0 := by
    refine ⟨hu, isQuadratic_valueNorm.zero_mem 0, φ, fun n => ?_, ?_, ?_⟩
    · exact constSection_mem (hφs n) ((hasCompactSupport_wideBump (by positivity)).mul_right)
        ⟨rfl, re_imUnit⟩
    · refine (hlim one_pos (fun u p => (energy_eq u p).1)
        (fun n t => wideBump (n + 1) t * f t + -1 * f t) (2 * C)
        (fun n => (hφs n).continuous.add (continuous_const.mul hfs.continuous))
        fun n t => ?_).congr fun n => ?_
      · rcases le_or_gt |t| (n + 1) with ht | ht
        · rw [wideBump_eq_one (by positivity) ht, one_mul, neg_one_mul, add_neg_cancel, abs_zero]
          positivity
        · refine le_trans ?_ (hdecay (n + 1) (by positivity) t ht.le)
          rw [show wideBump (n + 1) t * f t + -1 * f t = -((1 - wideBump (n + 1) t) * f t) by ring,
            abs_neg, abs_mul]
          refine mul_le_of_le_one_left (abs_nonneg _) ?_
          obtain ⟨h1, h2⟩ := wideBump_mem (n + 1) t
          exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [← constSection_add_smul, toClass_add_smul (hmeas (hφs n).continuous)
          (hmeas hfs.continuous)]
        exact congrArg _ (by module)
    · simp only [hDφ, sub_zero]
      refine hlim two_pos (fun u p => (energy_eq u p).2) _ (B * C) (fun n => ?_) fun n t => ?_
      · exact (contDiff_infty_iff_deriv.1 (contDiff_wideBump _)).2.continuous.mul hfs.continuous
      · rw [abs_mul, deriv_wideBump, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
        calc |deriv bump (t / (n + 1))| / (n + 1) * |f t| ≤ B / (n + 1) * (C * k t) := by
              gcongr
              exacts [hB _, hfk t]
          _ = B * C / (n + 1) * k t := by ring
  have h0 : data.IsImage D 0 0 0 := by
    have e : thetaPath (fun _ => 0) = 0 := by
      rw [thetaPath_eq]
      funext t
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
        simp [constSection, restrict]
    have h := cobordismOperator_thetaPath (differentiable_const (0 : ℝ)) ramp
    simp only [deriv_const, mul_zero, add_zero, e] at h
    exact ⟨isQuadratic_norm.zero_mem 0, isQuadratic_valueNorm.zero_mem 0, fun _ => 0,
      fun _ => zero_mem_testSections, by simp [isQuadratic_norm.normSq_zero],
      by simp [show D 0 = 0 from h, isQuadratic_valueNorm.normSq_zero]⟩
  have hext : ∀ {u}, data.IsImage D 0 u 0 → data.extend D 0 u = 0 := fun {u} h => by
    rw [SobolevData.extend]
    split
    · exact ExistsUnique.unique ‹_› (Exists.choose_spec ‹∃! w, data.IsImage D 0 u w›).1 h
    · rfl
  have hz : toClass (constSection f (0, imUnit)) = 0 :=
    hinj ⟨_, him⟩ ⟨_, h0⟩ ((hext him).trans (hext h0).symm)
  refine integral_wideBump.2.ne' ((integral_congr_ae ?_).trans (integral_zero _ _))
  filter_upwards [hcl, ae_norm_eq_one, AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
    (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p h1 hp h2
  rw [hz, h2, valueAt_constSection hp] at h1
  have h3 : f p.1 • imUnit 0 = 0 := (congrFun (congrArg Prod.snd h1) 0).symm
  have h4 : imUnit 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_imUnit]; exact one_ne_zero)
  have h5 : 0 < f p.1 := mul_pos (mul_pos two_pos (ramp_pos _)) (sub_pos.2 (Real.sigmoid_lt_one _))
  exact absurd ((smul_eq_zero.1 h3).resolve_right h4) h5.ne'

end RoundCylinder

end SingularInstanton
