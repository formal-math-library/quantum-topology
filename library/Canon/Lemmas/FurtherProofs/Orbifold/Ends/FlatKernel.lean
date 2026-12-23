/-
The linearised equation at a flat connection over a four-orbifold with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.ExactCoclosed

/-!
# The linearised equation at a flat connection

Over a four-orbifold with finitely many cylindrical ends let all closed one-forms for a flat
connection be exact.  Then the linearised equation of anti-self-duality with gauge fixing has no
solutions which decay exponentially.  The second term of the charge along a line of connections is
the integral of the square of the covariant exterior derivative of a solution, and the charge does
not change along the line.  So solutions are closed, hence exact, and they have no covariant
divergence.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.eq_zero_of_deformation_eq_zero`: there are no
  solutions.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

/-- A two-form whose self-dual part vanishes is determined by its values on the first vector. -/
theorem eq_zero_of_selfDual {P : Fin 4 → Fin 4 → ℍ[ℝ]} (hP : ∀ i j, P i j = -P j i)
    (h0 : ∀ i : Fin 3, P 0 i.succ = 0) (h : ∀ i, PropertyP.selfDual P i = 0) (i j : Fin 4) :
    P i j = 0 := by
  have h1 (i : Fin 3) : P (i + 1).succ (i + 2).succ = 0 := by
    simpa [PropertyP.selfDual, h0] using h i
  have h2 (i : Fin 4) : P i i = 0 := by
    have h2 := hP i i
    rwa [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h2
  have h3 : ∀ i j : Fin 4, i = j ∨ (∃ k : Fin 3, i = 0 ∧ j = k.succ ∨ j = 0 ∧ i = k.succ ∨
    i = (k + 1).succ ∧ j = (k + 2).succ ∨ j = (k + 1).succ ∧ i = (k + 2).succ) := by decide
  obtain rfl | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h3 i j
  · exact h2 i
  · exact h0 k
  · rw [hP, h0, neg_zero]
  · exact h1 k
  · rw [hP, h1, neg_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A a : M → FormSpace}

section Pointwise

variable (hA : F.IsConnection A) (ha : F.IsConnection a) {x : M}
  (h0 : ∀ i j, F.curvature A i j x = 0)
include hA ha h0

/-- The curvature along a line through a flat connection. -/
private theorem curvature_add_smul (t : ℝ) (i j : Fin 4) : F.curvature (A + t • a) i j x =
    t • (F.covExtDeriv A a i j x + t • ⁅a x i, a x j⁆) := by
  have h := curvature_add (hA.1.isDiffAt x) ((ha.const_smul t).1.isDiffAt x) i j
  rw [h0, zero_add, covExtDeriv_smul (ha.1.isDiffAt x)] at h
  refine h.trans ?_
  simp only [Pi.smul_apply, PiLp.smul_apply, Ring.lie_def, smul_mul_smul_comm]
  module

/-- The second term of the charge along a line through a flat connection. -/
private theorem sum_inner_covExtDeriv : 24 * ∑ i : Fin 3, ⟪F.covExtDeriv A a 0 i.succ x,
      F.covExtDeriv A a (i + 1).succ (i + 2).succ x⟫ =
    F.chargeDensity (A + (2 : ℝ) • a) x + F.chargeDensity (A + (-2 : ℝ) • a) x -
      16 * (F.chargeDensity (A + (1 : ℝ) • a) x + F.chargeDensity (A + (-1 : ℝ) • a) x) := by
  simp only [chargeDensity, curvature_add_smul hA ha h0, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, Fin.sum_univ_three]
  ring

/-- The energy along a line through a flat connection. -/
private theorem energyDensity_add_smul_le {K D s : ℝ} (hK : ‖A x‖ ≤ K) (hD : ‖a x‖ ≤ D)
    (hs : ‖a x‖ ≤ s) (hs' : ‖F.forms.gradient a x‖ ≤ s) (t : ℝ) :
    F.energyDensity (A + t • a) x ≤ 6 * (|t| * (2 + 4 * K + |t| * (2 * D)) * s) ^ 2 := by
  have h (i j : Fin 4) : ‖F.curvature (A + t • a) i j x‖ ^ 2 ≤
      (|t| * (2 + 4 * K + |t| * (2 * D)) * s) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [curvature_add_smul hA ha h0, norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    have hg (i j : Fin 4) : ‖F.forms.deriv i a x j‖ ≤ s := (PiLp.norm_apply_le _ j).trans
      ((PiLp.norm_apply_le (F.forms.gradient a x) i).trans hs')
    have hl {b : M → FormSpace} {B : ℝ} (hb : ‖b x‖ ≤ B) (i j : Fin 4) :
        ‖⁅b x i, a x j⁆‖ ≤ 2 * (B * s) := (PropertyP.Local.norm_lie_le _ _).trans <|
      mul_le_mul_of_nonneg_left (mul_le_mul ((PiLp.norm_apply_le _ i).trans hb)
        ((PiLp.norm_apply_le _ j).trans hs) (norm_nonneg _) ((norm_nonneg _).trans hb)) zero_le_two
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, covExtDeriv, MetricBundle.extDeriv]
    have h1 := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hg i j) (hg j i))) (hl hK i j))) (hl hK j i))
    linear_combination h1 + |t| * hl hD i j
  refine (Finset.sum_le_sum fun i _ => add_le_add (h _ _) (h _ _)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Pointwise

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε}

/-- **The linearised equation at a flat connection** has no solutions which decay exponentially if
all closed one-forms are exact. -/
theorem Ends.eq_zero_of_deformation_eq_zero (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (h0 : ∀ i j x, F.curvature A i j x = 0)
    (hd : ∀ b, F.IsConnection b → (∀ i j x, F.covExtDeriv A b i j x = 0) →
      ∃ f, F.IsSmooth f ∧ F.covForm A f = b)
    (ha : a ∈ W.decayingForms) (h : ∀ x, F.deformation A a x = 0) : a = 0 := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨ha, δ, hδ, hs⟩ := ha
  obtain ⟨C, hC⟩ := hs 1
  have hτ := W.isEndSystem.isExhaustion
  have h2 := (exists_isJet_of_exp (W := W) ha.1 hδ hC).1
  obtain ⟨hC0, D, hD⟩ := exists_norm_le_of_exp (W := W) ha.1 hδ hC
  have hC1 (x : M) : ‖F.forms.gradient a x‖ ≤ C * Real.exp (-δ * W.time x) := by
    have h1 := (le_add_self : ‖F.forms.gradient a x‖ₑ ≤ F.forms.orderSize 1 a x).trans (hC x)
    rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hB (t : ℝ) : F.IsConnection (A + t • a) := hA.add (ha.const_smul t)
  have hE (t : ℝ) : Integrable (F.energyDensity (A + t • a)) T.volume := by
    refine ((W.isEndSystem.integrable_exp (mul_pos two_pos hδ)).const_mul
      (6 * (|t| * (2 + 4 * K + |t| * (2 * D)) * C) ^ 2)).mono'
        (continuous_energyDensity (hB t)).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (F.energyDensity_nonneg _ _)]
    refine (energyDensity_add_smul_le hA ha (h0 · · x) (hK x) (hD x) (hC0 x) (hC1 x) t).trans_eq ?_
    have h1 : -(2 * δ) * W.time x = -δ * W.time x + -δ * W.time x := by ring
    rw [h1, Real.exp_add]
    ring
  have hE' (t : ℝ) : F.HasBoundedEnergy W.time (A + t • a) := ⟨_, .of_forall fun n =>
    setIntegral_le_integral (hE t) (.of_forall (F.energyDensity_nonneg _))⟩
  have hc (t : ℝ) : Integrable (F.chargeDensity (A + t • a)) T.volume :=
    (hE t).mono' (continuous_chargeDensity (hB t)).aestronglyMeasurable
      (.of_forall (F.abs_chargeDensity_le _))
  have hA0 : F.chargeDensity A = 0 := funext fun x => by simp [chargeDensity, h0]
  have hc0 (t : ℝ) : ∫ x, F.chargeDensity (A + t • a) x ∂T.volume = 0 := by
    have hn : T.IsNear (A + t • a) A := by
      refine ⟨?_, |t| * D, fun x => ?_⟩
      · simp only [Pi.add_apply, add_sub_cancel_left]
        exact h2.const_smul t
      · simpa [norm_smul] using mul_le_mul_of_nonneg_left (hD x) (abs_nonneg t)
    have h1 := integral_chargeDensity_sub_eq_zero_of_memLp hτ hA (hB t) hn.memLp_two hn.memLp_four
      (by simpa using hE' 0) (hE' t) (by simpa [hA0] using hc t)
    simpa [hA0] using h1
  set q : M → ℝ := fun x => ∑ i : Fin 3, ‖F.covExtDeriv A a 0 i.succ x‖ ^ 2
  have hq (x : M) : q x = -(24⁻¹ * (F.chargeDensity (A + (2 : ℝ) • a) x +
      F.chargeDensity (A + (-2 : ℝ) • a) x - 16 * (F.chargeDensity (A + (1 : ℝ) • a) x +
        F.chargeDensity (A + (-1 : ℝ) • a) x))) := by
    rw [← sum_inner_covExtDeriv hA ha (h0 · · x), inv_mul_cancel_left₀ (by norm_num),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : F.covExtDeriv A a 0 i.succ x +
        F.covExtDeriv A a (i + 1).succ (i + 2).succ x = 0 := congrArg (· i.succ) (h x)
    rw [eq_neg_of_add_eq_zero_right h1, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
  have hqc : Continuous q := by
    have h1 (t : ℝ) := continuous_chargeDensity (hB t)
    rw [funext hq]
    fun_prop
  have hc' (t : ℝ) : Integrable (fun x => F.chargeDensity (A + t • a) x +
      F.chargeDensity (A + (-t) • a) x) T.volume := (hc t).add (hc (-t))
  have hqi : Integrable q T.volume := by
    rw [funext hq]
    exact (((hc' 2).sub ((hc' 1).const_mul 16)).const_mul _).neg
  have hq0 : ∫ x, q x ∂T.volume = 0 := by
    simp only [hq]
    rw [integral_neg, integral_const_mul, integral_sub (hc' 2) ((hc' 1).const_mul 16),
      integral_const_mul, integral_add (hc 2) (hc (-2)), integral_add (hc 1) (hc (-1)), hc0,
      hc0, hc0, hc0]
    norm_num
  have hD0 (x : M) (i : Fin 3) : F.covExtDeriv A a 0 i.succ x = 0 := by
    have hq' (x : M) : 0 ≤ q x := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 := congrFun ((hqc.ae_eq_iff_eq T.volume continuous_zero).1
      ((integral_eq_zero_iff_of_nonneg hq' hqi).1 hq0)) x
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun i _ => sq_nonneg _).1 h1 i (Finset.mem_univ i)))
  obtain ⟨f, hf, hfa⟩ := hd a ha fun i j x => eq_zero_of_selfDual
    (P := fun i j => F.covExtDeriv A a i j x) (fun i j => by
      simp only [covExtDeriv, MetricBundle.extDeriv]; abel) (hD0 x)
    (fun i => congrArg (· i.succ) (h x)) i j
  have hi : Integrable a T.volume := ((W.isEndSystem.integrable_exp hδ).const_mul C).mono'
    ha.1.stronglyMeasurable.aestronglyMeasurable (.of_forall hC0)
  exact MetricBundle.eq_zero_of_integrable (F := (F.recentre hA.1).toMetricBundle) hτ ha.1 hi
    (fun x => (divergence_recentre hA.1 a x).trans (congrArg (· 0) (h x))) hf
    ((gradient_recentre hA.1 f).trans hfa)

end FurtherProofs.Orbifold.QuaternionBundle
