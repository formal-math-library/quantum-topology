/-
Holomorphic functions on the twice punctured plane with bounded orders of poles.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Arithmetic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# The count of holomorphic sections over the twice punctured sphere

An invariant holomorphic section of a line over the orbifold sphere with three cone points is, in
the coordinate of the pants, a holomorphic function on `ℂ ∖ {0, 1}` with a bounded order of pole at
`0`, `1` and `∞`. By the theorem of Liouville such functions are polynomials of bounded degree up
to a fixed factor, so they are counted by the three orders, and the signed count of the four
spaces that belong to a line is additive over the three points.

* `Gauge.SeifertFlow.exists_polynomial_of_isBigO`: entire functions of polynomial growth.
* `Gauge.SeifertFlow.isBigO_zpow_neg_floor`: a real bound on the growth at an isolated singularity
  bounds the order of the pole by its floor.
* `Gauge.SeifertFlow.exists_differentiableAt_eventuallyEq`: removing the pole.
* `Gauge.SeifertFlow.poleSpace`, `finrank_poleSpace`, `finrank_real_poleSpace_cusp`: the count.
* `Gauge.SeifertFlow.poleCount_alternating`: the signed count of the four spaces of a line.
-/

open Filter Topology Asymptotics Polynomial Bornology Module

noncomputable section

namespace Gauge.SeifertFlow

/-- An entire function of polynomial growth is a polynomial. -/
theorem exists_polynomial_of_isBigO {n : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : f =O[cobounded ℂ] fun z => z ^ n) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, f z = p.eval z := by
  induction n generalizing f with
  | zero =>
    obtain ⟨K, hK⟩ := hn.bound
    rw [Filter.Eventually, ← isCobounded_def, ← isBounded_compl_iff] at hK
    obtain ⟨R, hR⟩ := hK.subset_closedBall 0
    have hb : IsBounded (Set.range f) := by
      refine (((isCompact_closedBall (0 : ℂ) R).image hf.continuous).isBounded.union
        (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := K))).subset ?_
      rintro _ ⟨z, rfl⟩
      by_cases hz : ‖f z‖ ≤ K * ‖z ^ 0‖
      · exact Or.inr (by simpa using hz)
      · exact Or.inl ⟨z, hR hz, rfl⟩
    exact ⟨C (f 0), by simp, fun z => by simpa using hf.apply_eq_apply_of_bounded hb z 0⟩
  | succ n ih =>
    have hq : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn)
    have hne : ∀ᶠ z in cobounded ℂ, z ≠ (0 : ℂ) :=
      (eventually_cobounded_le_norm (E := ℂ) 1).mono fun z hz h => by simp [h] at hz; linarith
    have hconst : (fun _ : ℂ => f 0) =O[cobounded ℂ] fun z => z ^ (n + 1) := by
      refine IsBigO.of_bound ‖f 0‖ ((eventually_cobounded_le_norm (E := ℂ) 1).mono fun z hz => ?_)
      simpa using le_mul_of_one_le_right (norm_nonneg (f 0)) (one_le_pow₀ hz (n := n + 1))
    have hd : dslope f 0 =O[cobounded ℂ] fun z => z ^ n := by
      refine ((hn.sub hconst).mul (isBigO_refl (fun z : ℂ => z⁻¹) _)).congr' ?_ ?_ <;>
        filter_upwards [hne] with z hz
      · rw [dslope_of_ne _ hz, slope_def_field, sub_zero, div_eq_mul_inv]
      · rw [pow_succ, mul_assoc, mul_inv_cancel₀ hz, mul_one]
    obtain ⟨q, hqn, hqf⟩ := ih hq hd
    refine ⟨C (f 0) + X * q, natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le.trans (by rw [natDegree_X]; omega)), fun z => ?_⟩
    rw [eval_add, eval_C, eval_mul, eval_X, ← hqf]
    have h := sub_smul_dslope f 0 z
    rw [sub_zero, smul_eq_mul] at h
    rw [h]
    ring

/-- The value of a polynomial of degree at most `n` grows at most as `z ^ n`. -/
theorem isBigO_eval_cobounded (p : ℂ[X]) {n : ℕ} (hp : p.natDegree ≤ n) :
    (fun z => p.eval z) =O[cobounded ℂ] fun z => z ^ n := by
  simp only [eval_eq_sum_range]
  refine IsBigO.fun_sum fun i hi => ?_
  refine IsBigO.const_mul_left ?_ _
  refine IsBigO.of_bound 1 ((eventually_cobounded_le_norm (E := ℂ) 1).mono fun z hz => ?_)
  rw [norm_pow, norm_pow, one_mul]
  exact pow_le_pow_right₀ hz (by have := Finset.mem_range.mp hi; omega)

/-- A function that is holomorphic around `c` and has a pole there of order at most `k` becomes
holomorphic at `c` when multiplied by `(z - c) ^ k`. -/
theorem exists_differentiableAt_eventuallyEq {F : ℂ → ℂ} {c : ℂ} {k : ℤ}
    (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ F z)
    (hF : F =O[𝓝[≠] c] fun z => (z - c) ^ (-k)) :
    ∃ G : ℂ → ℂ, DifferentiableAt ℂ G c ∧ ∀ᶠ z in 𝓝[≠] c, G z = (z - c) ^ k * F z := by
  let g : ℂ → ℂ := fun z => (z - c) ^ k * F z
  have hg : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ g z := by
    filter_upwards [hd, self_mem_nhdsWithin] with z hz hzc
    exact ((differentiableAt_id.sub_const c).zpow (Or.inl (sub_ne_zero.mpr hzc))).mul hz
  have hne : ∀ᶠ z in 𝓝[≠] c, z - c ≠ 0 :=
    eventually_nhdsWithin_of_forall fun z hz => sub_ne_zero.mpr hz
  have hgO : g =O[𝓝[≠] c] fun _ => (1 : ℂ) := by
    refine ((isBigO_refl (fun z => (z - c) ^ k) _).mul hF).congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [hne] with z hz
    rw [← zpow_add₀ hz, add_neg_cancel, zpow_zero]
  have ho : (fun z => g z - g c) =o[𝓝[≠] c] fun z => (z - c)⁻¹ :=
    (hgO.sub (isBigO_const_const (g c) one_ne_zero _)).trans_isLittleO
      ((isLittleO_const_left_of_ne one_ne_zero).mpr
        (tendsto_norm_inv_nhdsNE_zero_atTop.comp (tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_id.sub continuous_const).tendsto' c 0 (sub_self c)).mono_left
            nhdsWithin_le_nhds, hne⟩)))
  obtain ⟨s, hs, hsg⟩ := eventually_nhdsWithin_iff.mp hg |>.exists_mem
  refine ⟨Function.update g c (limUnder (𝓝[≠] c) g), ?_, ?_⟩
  · exact (Complex.differentiableOn_update_limUnder_of_isLittleO hs
      (fun z hz => (hsg z hz.1 hz.2).differentiableWithinAt) ho).differentiableAt hs
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact Function.update_of_ne hz _ _

/-- A real bound on the growth at an isolated singularity bounds the order of the pole by its
floor. -/
theorem isBigO_zpow_neg_floor {F : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ F z)
    (hF : F =O[𝓝[≠] c] fun z => ‖z - c‖ ^ (-r)) :
    F =O[𝓝[≠] c] fun z => (z - c) ^ (-⌊r⌋) := by
  let k := ⌊r⌋ + 1
  have hne : ∀ᶠ z in 𝓝[≠] c, z - c ≠ 0 :=
    eventually_nhdsWithin_of_forall fun z hz => sub_ne_zero.mpr hz
  have hnn : Tendsto (fun z => ‖z - c‖) (𝓝[≠] c) (𝓝 0) := by
    have h : Continuous fun z : ℂ => ‖z - c‖ := by fun_prop
    simpa using (h.tendsto c).mono_left nhdsWithin_le_nhds
  have hk : F =O[𝓝[≠] c] fun z => (z - c) ^ (-k) := by
    refine hF.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [hne, hnn.eventually (eventually_le_nhds zero_lt_one)] with z hz hz1
    rw [one_mul, norm_zpow, Real.norm_of_nonneg (by positivity), ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz) hz1
      (by push_cast [k]; linarith [Int.lt_floor_add_one r])
  obtain ⟨G, hG, hGF⟩ := exists_differentiableAt_eventuallyEq hd hk
  have hG0 : G c = 0 := by
    refine tendsto_nhds_unique (l := 𝓝[≠] c)
      (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    refine (IsBigO.trans_tendsto (g'' := fun z => ‖z - c‖ ^ ((k : ℝ) - r)) ?_ ?_)
    · refine ((isBigO_refl (fun z => (z - c) ^ k) _).norm_right.mul hF).congr' ?_ ?_
      · exact hGF.mono fun z hz => hz.symm
      · filter_upwards [hne] with z hz
        rw [norm_zpow, ← Real.rpow_intCast, ← Real.rpow_add (norm_pos_iff.mpr hz)]
        ring_nf
    · have h0 : (0 : ℝ) < (k : ℝ) - r := by push_cast [k]; linarith [Int.lt_floor_add_one r]
      simpa [Real.zero_rpow h0.ne'] using hnn.rpow_const (Or.inr h0.le)
  have hD : dslope G c =O[𝓝[≠] c] fun _ => (1 : ℂ) :=
    ((continuousAt_dslope_same.mpr hG).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
  refine ((hD.mul (isBigO_refl (fun z => (z - c) ^ (-⌊r⌋)) _)).congr' ?_ ?_)
  · filter_upwards [hne, hGF] with z hz hzF
    rw [dslope_of_ne _ (sub_ne_zero.mp hz), slope_def_field, hG0, sub_zero, hzF, mul_comm]
    rw [show (z - c) ^ k = (z - c) ^ ⌊r⌋ * (z - c) from zpow_add_one₀ hz _, zpow_neg]
    field_simp
  · exact Eventually.of_forall fun z => one_mul _

/-- The plane without `0` and `1`. -/
def puncturedPlane : Set ℂ :=
  {0, 1}ᶜ

/-- The punctured plane is open. -/
theorem isOpen_puncturedPlane : IsOpen puncturedPlane :=
  ((Set.finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl

/-- Membership of the punctured plane. -/
theorem mem_puncturedPlane {z : ℂ} : z ∈ puncturedPlane ↔ z ≠ 0 ∧ z ≠ 1 := by
  simp [puncturedPlane]

/-- The functions on `ℂ ∖ {0, 1}` (zero outside) that are holomorphic with poles of order at most
`p`, `q`, `s` at `0`, `1`, `∞`. -/
def poleSpace (p q s : ℤ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {F | DifferentiableOn ℂ F puncturedPlane ∧ F 0 = 0 ∧ F 1 = 0 ∧
    F =O[𝓝[≠] 0] (fun z => z ^ (-p)) ∧ F =O[𝓝[≠] 1] (fun z => (z - 1) ^ (-q)) ∧
    F =O[cobounded ℂ] fun z => z ^ s}
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, by simp [h₁.2.1, h₂.2.1], by simp [h₁.2.2.1, h₂.2.2.1],
    h₁.2.2.2.1.add h₂.2.2.2.1, h₁.2.2.2.2.1.add h₂.2.2.2.2.1, h₁.2.2.2.2.2.add h₂.2.2.2.2.2⟩
  zero_mem' := ⟨differentiableOn_const 0, rfl, rfl, isBigO_zero _ _, isBigO_zero _ _,
    isBigO_zero _ _⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, by simp [h.2.1], by simp [h.2.2.1],
    h.2.2.2.1.const_smul_left c, h.2.2.2.2.1.const_smul_left c, h.2.2.2.2.2.const_smul_left c⟩

/-- The punctures are avoided near `0`, near `1` and near infinity. -/
private theorem eventually_mem_puncturedPlane :
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ puncturedPlane) ∧ (∀ᶠ z in 𝓝[≠] (1 : ℂ), z ∈ puncturedPlane) ∧
      ∀ᶠ z in cobounded ℂ, z ∈ puncturedPlane := by
  refine ⟨?_, ?_, (eventually_cobounded_le_norm (E := ℂ) 2).mono fun z hz => mem_puncturedPlane.mpr
    ⟨fun h => by simp [h] at hz; linarith, fun h => by simp [h] at hz⟩⟩
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (show (0 : ℂ) ≠ 1 by simp))] with z h₁ h₂
    exact mem_puncturedPlane.mpr ⟨h₁, h₂⟩
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (show (1 : ℂ) ≠ 0 by simp))] with z h₁ h₂
    exact mem_puncturedPlane.mpr ⟨h₂, h₁⟩

/-- The powers of `w - c` are holomorphic away from `c`. -/
private theorem differentiableAt_sub_zpow (m : ℤ) {c z : ℂ} (h : z ≠ c) :
    DifferentiableAt ℂ (fun w => (w - c) ^ m) z :=
  (differentiableAt_zpow.mpr (Or.inl (sub_ne_zero.mpr h))).comp z
    (differentiableAt_id.sub_const c)

/-- The powers of `w` are holomorphic away from `0`. -/
private theorem differentiableAt_id_zpow (m : ℤ) {z : ℂ} (h : z ≠ 0) :
    DifferentiableAt ℂ (fun w => w ^ m) z :=
  differentiableAt_zpow.mpr (Or.inl h)

/-- The growth of `(z - 1) ^ q` at infinity is that of `z ^ q`. -/
private theorem isBigO_sub_one_zpow (q : ℤ) :
    (fun z : ℂ => (z - 1) ^ q) =O[cobounded ℂ] fun z => z ^ q := by
  have hne : ∀ᶠ z in cobounded ℂ, z ≠ (0 : ℂ) :=
    eventually_mem_puncturedPlane.2.2.mono fun z hz => (mem_puncturedPlane.mp hz).1
  have h : Tendsto (fun z : ℂ => (1 - z⁻¹) ^ q) (cobounded ℂ) (𝓝 1) := by
    simpa using ((tendsto_inv₀_cobounded (α := ℂ)).const_sub 1).zpow₀ q (Or.inl (by simp))
  refine isBigO_of_div_tendsto_nhds (hne.mono fun z hz h0 => (zpow_ne_zero q hz h0).elim) 1
    (h.congr' ?_)
  filter_upwards [hne] with z hz
  rw [Pi.div_apply, ← div_zpow, sub_div, div_self hz, one_div]

/-- A polynomial divided by `z ^ p (z - 1) ^ q`, on the punctured plane. -/
def poleMap (p q : ℤ) : ℂ[X] →ₗ[ℂ] ℂ → ℂ where
  toFun P := puncturedPlane.indicator fun z => z ^ (-p) * (z - 1) ^ (-q) * P.eval z
  map_add' P Q := by
    funext z
    by_cases hz : z ∈ puncturedPlane <;> simp [hz, mul_add]
  map_smul' c P := by
    funext z
    by_cases hz : z ∈ puncturedPlane <;> simp [hz, mul_left_comm]

/-- A value of `poleMap` in the punctured plane. -/
theorem poleMap_apply {p q : ℤ} (P : ℂ[X]) {z : ℂ} (hz : z ∈ puncturedPlane) :
    poleMap p q P z = z ^ (-p) * (z - 1) ^ (-q) * P.eval z :=
  Set.indicator_of_mem (f := fun z => z ^ (-p) * (z - 1) ^ (-q) * P.eval z) hz

/-- Different polynomials give different functions. -/
theorem poleMap_injective (p q : ℤ) : Function.Injective (poleMap p q) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  refine P.eq_zero_of_infinite_isRoot (Set.Infinite.mono (fun z hz => ?_)
    ((Set.finite_singleton (1 : ℂ)).insert 0).infinite_compl)
  obtain ⟨h0, h1⟩ := mem_puncturedPlane.mp hz
  have h := congrFun hP z
  rw [poleMap_apply P hz, Pi.zero_apply] at h
  simpa [h0, sub_ne_zero.mpr h1, zpow_ne_zero] using h

/-- Polynomials of degree below `1 + p + q + s` give members of the space. -/
theorem poleMap_mem {p q s : ℤ} {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (1 + p + q + s).toNat) :
    poleMap p q P ∈ poleSpace p q s := by
  obtain ⟨h₀, h₁, hinf⟩ := eventually_mem_puncturedPlane
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [map_zero]; exact zero_mem _
  rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hP0] at hP
  refine ⟨?_, by simp [poleMap, puncturedPlane], by simp [poleMap, puncturedPlane], ?_, ?_, ?_⟩
  · refine DifferentiableOn.congr (fun z hz => ?_) fun z hz => poleMap_apply P hz
    obtain ⟨h0, h1⟩ := mem_puncturedPlane.mp hz
    exact (((differentiableAt_id_zpow _ h0).mul (differentiableAt_sub_zpow _ h1)).mul
      P.differentiableAt).differentiableWithinAt
  · have hc : Tendsto (fun z : ℂ => (z - 1) ^ (-q) * P.eval z) (𝓝[≠] 0)
        (𝓝 ((0 - 1) ^ (-q) * P.eval 0)) :=
      (((continuousAt_id.sub continuousAt_const).zpow₀ _ (Or.inl (by simp))).mul
        P.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    refine ((isBigO_refl (fun z : ℂ => z ^ (-p)) _).mul (hc.isBigO_one ℂ)).congr' ?_ (by simp)
    filter_upwards [h₀] with z hz
    rw [poleMap_apply P hz, mul_assoc]
  · have hc : Tendsto (fun z : ℂ => z ^ (-p) * P.eval z) (𝓝[≠] 1)
        (𝓝 ((1 : ℂ) ^ (-p) * P.eval 1)) :=
      ((continuousAt_id.zpow₀ _ (Or.inl (by simp))).mul
        P.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    refine ((isBigO_refl (fun z : ℂ => (z - 1) ^ (-q)) _).mul (hc.isBigO_one ℂ)).congr' ?_
      (by simp)
    filter_upwards [h₁] with z hz
    rw [poleMap_apply P hz]
    ring
  · refine (((isBigO_refl (fun z : ℂ => z ^ (-p)) _).mul (isBigO_sub_one_zpow (-q))).mul
      (isBigO_eval_cobounded P le_rfl)).congr' (hinf.mono fun z hz => (poleMap_apply P hz).symm)
        EventuallyEq.rfl |>.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
    rw [one_mul, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_pow, norm_zpow, ← zpow_natCast,
      ← zpow_add₀ (by positivity), ← zpow_add₀ (by positivity)]
    exact zpow_le_zpow_right₀ hz (by omega)

/-- Every member of the space comes from a polynomial of degree below `1 + p + q + s`. -/
theorem exists_poleMap_eq {p q s : ℤ} {F : ℂ → ℂ} (hF : F ∈ poleSpace p q s) :
    ∃ P ∈ degreeLT ℂ (1 + p + q + s).toNat, poleMap p q P = F := by
  obtain ⟨hd, hz0, hz1, hb0, hb1, hbs⟩ := hF
  obtain ⟨h₀, h₁, hinf⟩ := eventually_mem_puncturedPlane
  have hdat : ∀ z ∈ puncturedPlane, DifferentiableAt ℂ F z := fun z hz =>
    hd.differentiableAt (isOpen_puncturedPlane.mem_nhds hz)
  obtain ⟨A, hA, hAF⟩ := exists_differentiableAt_eventuallyEq (c := 0) (h₀.mono hdat)
    (by simpa using hb0)
  obtain ⟨B, hB, hBF⟩ := exists_differentiableAt_eventuallyEq (c := 1) (h₁.mono hdat) hb1
  let G : ℂ → ℂ := Function.update (Function.update (fun z => z ^ p * (z - 1) ^ q * F z) 0
    ((0 - 1) ^ q * A 0)) 1 ((1 : ℂ) ^ p * B 1)
  have hGeq : ∀ z ∈ puncturedPlane, G z = z ^ p * (z - 1) ^ q * F z := fun z hz => by
    obtain ⟨h0, h1⟩ := mem_puncturedPlane.mp hz
    simp [G, h0, h1]
  have hG : Differentiable ℂ G := by
    intro z
    by_cases hz : z ∈ puncturedPlane
    · obtain ⟨h0, h1⟩ := mem_puncturedPlane.mp hz
      refine (((differentiableAt_id_zpow p h0).mul (differentiableAt_sub_zpow q h1)).mul
        (hdat z hz)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with w hw
      exact hGeq w hw
    · obtain rfl | rfl : z = 0 ∨ z = 1 := by simpa [puncturedPlane, or_iff_not_imp_left] using hz
      · refine ((differentiableAt_sub_zpow q zero_ne_one).mul hA).congr_of_eventuallyEq ?_
        refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ (by simp [G])
        filter_upwards [h₀, hAF] with w hw hwA
        simp only [Pi.mul_apply]
        rw [hGeq w hw, hwA, sub_zero]
        ring
      · refine ((differentiableAt_id_zpow p one_ne_zero).mul hB).congr_of_eventuallyEq ?_
        refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ (by simp [G])
        filter_upwards [h₁, hBF] with w hw hwB
        simp only [Pi.mul_apply]
        rw [hGeq w hw, hwB]
        ring
  have hGO : G =O[cobounded ℂ] fun z => z ^ (p + q + s) := by
    refine (((isBigO_refl (fun z : ℂ => z ^ p) _).mul (isBigO_sub_one_zpow q)).mul hbs).congr'
      (hinf.mono fun z hz => (hGeq z hz).symm) (hinf.mono fun z hz => ?_)
    dsimp only
    rw [← zpow_add₀ (mem_puncturedPlane.mp hz).1, ← zpow_add₀ (mem_puncturedPlane.mp hz).1]
  suffices ∃ P ∈ degreeLT ℂ (1 + p + q + s).toNat, ∀ z, G z = P.eval z by
    obtain ⟨P, hP, hPG⟩ := this
    refine ⟨P, hP, funext fun z => ?_⟩
    by_cases hz : z ∈ puncturedPlane
    · obtain ⟨h0, h1⟩ := mem_puncturedPlane.mp hz
      rw [poleMap_apply P hz, ← hPG, hGeq z hz, zpow_neg, zpow_neg]
      field_simp [zpow_ne_zero, sub_ne_zero.mpr h1]
    · obtain rfl | rfl : z = 0 ∨ z = 1 := by simpa [puncturedPlane, or_iff_not_imp_left] using hz
      · simp [poleMap, puncturedPlane, hz0]
      · simp [poleMap, puncturedPlane, hz1]
  rcases le_or_gt 0 (p + q + s) with hN | hN
  · lift p + q + s to ℕ using hN with n hn
    obtain ⟨P, hPn, hPG⟩ := exists_polynomial_of_isBigO hG (n := n) (by simpa using hGO)
    refine ⟨P, mem_degreeLT.mpr (degree_le_natDegree.trans_lt ?_), hPG⟩
    exact_mod_cast (by omega : P.natDegree < (1 + p + q + s).toNat)
  · refine ⟨0, zero_mem _, fun z => ?_⟩
    rw [eval_zero, hG.apply_eq_of_tendsto_cocompact z]
    rw [← Metric.cobounded_eq_cocompact]
    refine hGO.trans_tendsto ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_zpow]
    exact (tendsto_zpow_atTop_zero hN).comp tendsto_norm_cobounded_atTop

/-- The polynomials of degree below `1 + p + q + s` are the whole space. -/
def poleEquiv (p q s : ℤ) : degreeLT ℂ (1 + p + q + s).toNat ≃ₗ[ℂ] poleSpace p q s :=
  .ofBijective ((poleMap p q).restrict fun _ => poleMap_mem)
    ⟨fun _ _ h => Subtype.ext (poleMap_injective p q (congrArg Subtype.val h)), fun F => by
      obtain ⟨P, hP, h⟩ := exists_poleMap_eq F.2
      exact ⟨⟨P, hP⟩, Subtype.ext h⟩⟩

/-- The space is finite-dimensional. -/
instance (p q s : ℤ) : FiniteDimensional ℂ (poleSpace p q s) :=
  ((degreeLT.basis ℂ _).map (poleEquiv p q s)).finiteDimensional_of_finite

/-- **The count of holomorphic functions on the twice punctured plane**: the orders of the poles at
`0`, `1`, `∞` allow `1 + p + q + s` dimensions, or none. -/
theorem finrank_poleSpace (p q s : ℤ) :
    finrank ℂ (poleSpace p q s) = (1 + p + q + s).toNat := by
  rw [finrank_eq_card_basis ((degreeLT.basis ℂ _).map (poleEquiv p q s)), Fintype.card_fin]

/-- The count over the real numbers. -/
theorem finrank_real_poleSpace (p q s : ℤ) :
    finrank ℝ (poleSpace p q s) = 2 * (1 + p + q + s).toNat := by
  rw [← finrank_mul_finrank ℝ ℂ (poleSpace p q s), Complex.finrank_real_complex,
    finrank_poleSpace]

/-- The count over the three cusps `∞`, `0`, `1` of Seifert blocks. -/
theorem finrank_real_poleSpace_cusp (k : Fin 3 → ℤ) :
    finrank ℝ (poleSpace (k 1) (k 2) (k 0)) = 2 * (1 + ∑ i, k i).toNat := by
  rw [finrank_real_poleSpace, Fin.sum_univ_three]
  congr 2
  ring

/-- **The signed count of a line.** With `n i / a i` the isotropies, the sections of the line, of
its product with the canonical line and of these two for the conjugate line are counted with the
signs `+`, `+`, `-`, `-` by the sum of floor and ceiling over the three points. -/
theorem poleCount_alternating (n a : Fin 3 → ℤ) :
    ((1 + ∑ i, n i / a i).toNat : ℤ) + ((∑ i, -(-n i / a i)) - 1).toNat
      - (1 + ∑ i, -n i / a i).toNat - ((∑ i, -(n i / a i)) - 1).toNat =
      ∑ i, floorCeil (a i) (n i) := by
  simp only [floorCeil, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  omega

end Gauge.SeifertFlow
