/-
The imaginary part of the period of the series of a closed geodesic.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.Crossing
import Canon.Lemmas.FurtherNotions.WeilPetersson.Period
import Canon.Lemmas.Teichmuller.Penner.WPTwistField

/-!
# The period of the series of a closed geodesic

The translates of the axis of a hyperbolic deck transformation `g` give the quadratic differential
`∑ 1 / killing (A k) z ^ 2`.  The imaginary part of its period along another deck transformation `a`
is a finite sum over the translates that separate a cusp from its image under `a`.

The integral of each term is the change of a primitive.  The primitives, less their limits on the
side of the cusp, have a sum which takes the same value at `z` for the cusp `c` as at `a z` for the
cusp `a c`.

## Main statements

* `FurtherNotions.WeilPetersson.im_integral_eq`: the formula for a family of geodesics.
* `FurtherNotions.WeilPetersson.im_period_eq`: the formula for the holonomy of an ideal triangulation.
-/

open Complex Matrix Set Filter Topology
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace FurtherNotions.WeilPetersson

variable {P : Type*} {A : P → Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}

/-- The velocity is continuous. -/
theorem continuous_killing (A : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (killing A) := by
  unfold killing
  fun_prop

/-- Where the series converges, the distances from the geodesics tend to infinity. -/
theorem summable_inv_one_add_sq (hA : ∀ k, A k 0 0 + A k 1 1 = 0) (hA2 : ∀ k, 4 * (A k).det = -1)
    {z : ℂ} (hz : 0 < z.im) (h : Summable fun k => 1 / killing (A k) z ^ 2) :
    Summable fun k => (1 + axisSinh (A k) z ^ 2)⁻¹ := by
  refine (h.norm.mul_left (z.im ^ 2)).congr fun k => ?_
  rw [norm_div, norm_pow, norm_one, ← normSq_eq_norm_sq, normSq_killing (hA k) (hA2 k) hz]
  field_simp

/-- A convergent series of this kind has countably many terms. -/
theorem countable_of_summable (A : P → Matrix (Fin 2) (Fin 2) ℝ) {z : ℂ}
    (h : Summable fun k => (1 + axisSinh (A k) z ^ 2)⁻¹) : Countable P := by
  have h := h.countable_support
  rw [Function.support_eq_univ fun k => by positivity] at h
  exact countable_univ_iff.1 h

/-- The integral of the series along a path is the sum of the changes of the primitives. -/
theorem hasSum_crossing_sub (hA : ∀ k, A k 0 0 + A k 1 1 = 0)
    (hA2 : ∀ k, 4 * (A k).det = -1) (hB : B 0 0 + B 1 1 = 0) {a b : ℝ} {γ γ' : ℝ → ℂ}
    (hγ : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (uIcc a b))
    (him : ∀ t ∈ uIcc a b, 0 < (γ t).im) {Θ : ℝ → ℂ}
    (hΘ : ∀ t ∈ uIcc a b, HasSum (fun k => 1 / killing (A k) (γ t) ^ 2) (Θ t)) :
    HasSum (fun k => crossing (A k) B (γ b) - crossing (A k) B (γ a))
      (∫ t in a..b, Θ t * killing B (γ t) * γ' t).im := by
  have hc : ContinuousOn γ (uIcc a b) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hcont : ∀ k, ContinuousOn (fun t => killing B (γ t) / killing (A k) (γ t) ^ 2 * γ' t)
      (uIcc a b) := fun k =>
    (((continuous_killing B).comp_continuousOn hc).div
      (((continuous_killing (A k)).comp_continuousOn hc).pow 2) fun t ht =>
        pow_ne_zero 2 (killing_ne_zero (hA k) (hA2 k) (him t ht))).mul hγ'
  have hre : ContinuousOn (fun t => (γ t).re) (uIcc a b) := continuous_re.comp_continuousOn hc
  have hi : ContinuousOn (fun t => (γ t).im) (uIcc a b) := continuous_im.comp_continuousOn hc
  have ha := him a left_mem_uIcc
  have hsum := summable_inv_one_add_sq hA hA2 ha (hΘ a left_mem_uIcc).summable
  have := countable_of_summable A hsum
  have hq : ContinuousOn (fun t => (((γ a).re - (γ t).re) ^ 2 + (γ a).im ^ 2 + (γ t).im ^ 2) /
      (2 * (γ a).im * (γ t).im)) (uIcc a b) :=
    ((((continuousOn_const.sub hre).pow 2).add continuousOn_const).add (hi.pow 2)).div
      (continuousOn_const.mul hi) fun t ht => by
        have := him t ht
        positivity
  obtain ⟨D, hD⟩ := (isCompact_uIcc.image_of_continuousOn
    (((((continuous_killing B).comp_continuousOn hc).norm.mul hγ'.norm).div (hi.pow 2)
      fun t ht => pow_ne_zero 2 (him t ht).ne').mul ((hq.pow 2).const_mul 7))).bddAbove
  have hD' : ∀ k, ∀ t ∈ uIcc a b, ‖killing B (γ t) / killing (A k) (γ t) ^ 2 * γ' t‖ ≤
      D * (1 + axisSinh (A k) (γ a) ^ 2)⁻¹ := by
    intro k t ht
    have h1 := hD ⟨t, ht, rfl⟩
    have h2 := one_add_sq_axisSinh_le (hA k) (hA2 k) ha (him t ht)
    have hy := him t ht
    have hn := normSq_killing (hA k) (hA2 k) hy
    rw [normSq_eq_norm_sq] at hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity))
    rw [norm_mul, norm_div, norm_pow, hn, ← div_eq_mul_inv, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply]
    field_simp
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := a) (b := b) (F := fun k t => killing B (γ t) / killing (A k) (γ t) ^ 2 * γ' t)
    (f := fun t => Θ t * killing B (γ t) * γ' t)
    (fun k _ => D * (1 + axisSinh (A k) (γ a) ^ 2)⁻¹) (fun k =>
      ((hcont k).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (fun k => .of_forall fun t ht => hD' k t (uIoc_subset_uIcc ht))
    (.of_forall fun t _ => hsum.mul_left D) intervalIntegrable_const
    (.of_forall fun t ht => by
      have := ((hΘ t (uIoc_subset_uIcc ht)).mul_right (killing B (γ t))).mul_right (γ' t)
      simpa only [one_div, div_eq_inv_mul, mul_one] using this)
  refine (hint.mapL Complex.imCLM).congr_fun fun k => ?_
  rw [← Complex.imCLM.intervalIntegral_comp_comm (hcont k).intervalIntegrable]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_crossing (hA k) (hA2 k) hB (hγ t ht) (him t ht))
    (continuous_im.comp_continuousOn (hcont k)).intervalIntegrable).symm

/-- The trace of a product does not change when both factors are conjugated. -/
theorem trace_conj_mul (g : SL(2, ℝ)) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (g * A * (g⁻¹ : SL(2, ℝ)) * (g * B * (g⁻¹ : SL(2, ℝ))) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (A * B).trace := by
  have e : (g : Matrix (Fin 2) (Fin 2) ℝ).adjugate * (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [Matrix.adjugate_mul, g.det_coe, one_smul]
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_assoc (_ * B), e, Matrix.mul_one, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.one_mul, Matrix.trace_mul_comm]

/-- The primitive moves with the two axes. -/
theorem crossing_conj (g : SL(2, ℝ)) (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℍ) :
    crossing (g * A * (g⁻¹ : SL(2, ℝ))) (g * B * (g⁻¹ : SL(2, ℝ))) (g • z : ℍ) =
      crossing A B z := by
  rw [crossing, axisSinh_conj, axisSinh_conj, trace_conj_mul, crossing]

/-- **The imaginary part of a period.**  The `A k` generate the translations along a family of
geodesics that the transformation `g` with the axis of `B` permutes.  The integral of the sum of
`killing B / killing (A k) ^ 2` from a point to its image under `g` sees only the geodesics that
separate a point `c` at infinity from its image `d`. -/
theorem im_integral_eq {C : Type*} (hA : ∀ k, A k 0 0 + A k 1 1 = 0)
    (hA2 : ∀ k, 4 * (A k).det = -1) (hB : B 0 0 + B 1 1 = 0) (hB2 : 4 * B.det = -1)
    {g : SL(2, ℝ)} (hgB : g * B * (g⁻¹ : SL(2, ℝ)) = B) (σ : Equiv.Perm P)
    (hσ : ∀ k, A (σ k) = g * A k * (g⁻¹ : SL(2, ℝ))) {left : P → C → Prop} {c d : C}
    (hleft : ∀ k, left (σ k) d ↔ left k c) (hfin : {k | ¬(left k c ↔ left k d)}.Finite)
    {a b : ℝ} {γ γ' : ℝ → ℂ} (hγ : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (uIcc a b)) (him : ∀ t ∈ uIcc a b, 0 < (γ t).im) {z : ℍ}
    (hz : γ a = z) (hgz : γ b = (g • z : ℍ))
    (hside : {k | ¬(left k c ↔ 0 < axisSinh (A k) z)}.Finite)
    {Θ : ℝ → ℂ}
    (hΘ : ∀ t ∈ uIcc a b, HasSum (fun k => 1 / killing (A k) (γ t) ^ 2) (Θ t)) :
    (∫ t in a..b, Θ t * killing B (γ t) * γ' t).im =
      2 * Real.pi * (B * Teichmuller.Penner.shift A left c d).trace := by
  classical
  have hsum := summable_inv_one_add_sq hA hA2 (him a left_mem_uIcc) (hΘ a left_mem_uIcc).summable
  rw [hz] at hsum
  have hI := hasSum_crossing_sub hA hA2 hB hγ hγ' him hΘ
  rw [hz, hgz] at hI
  let ε : P → C → ℝ := fun k x => if left k x then 1 else -1
  let v : C → ℂ → P → ℝ := fun x w k => crossing (A k) B w - Real.pi * ε k x * (A k * B).trace
  have hS : Summable (v c z) := by
    refine Summable.of_norm_bounded_eventually (hsum.mul_left (5 * √(1 + axisSinh B z ^ 2))) ?_
    refine hside.eventually_cofinite_notMem.mono fun k hk => ?_
    have hk : left k c ↔ 0 < axisSinh (A k) z := Classical.byContradiction hk
    rw [Real.norm_eq_abs]
    by_cases hl : left k c
    · simp only [v, ε, if_pos hl, mul_one]
      exact abs_crossing_sub_le (hA k) (hA2 k) hB hB2 z.im_pos (hk.1 hl).le
    · simp only [v, ε, if_neg hl, mul_neg, mul_one, neg_mul, sub_neg_eq_add]
      exact abs_crossing_add_le (hA k) (hA2 k) hB hB2 z.im_pos (not_lt.1 fun h => hl (hk.2 h))
  obtain ⟨s, hs⟩ := hS
  have h1 : HasSum (v d (g • z : ℍ)) s := by
    rw [← σ.hasSum_iff]
    refine hs.congr_fun fun k => ?_
    have e := crossing_conj g (A k) B z
    rw [hgB, ← hσ] at e
    have et := trace_conj_mul g (A k) B
    rw [hgB, ← hσ] at et
    simp only [v, ε, Function.comp_apply, e, et, hleft]
  have h2 : HasSum (v c (g • z : ℍ)) (s + (∫ t in a..b, Θ t * killing B (γ t) * γ' t).im) :=
    (hs.add hI).congr_fun fun k => by simp only [v]; ring
  have h3 := h2.sub h1
  rw [add_sub_cancel_left] at h3
  have hzero : ∀ k ∉ hfin.toFinset, Teichmuller.Penner.crossSign (K := ℝ) left k c d = 0 := by
    intro k hk
    have hk : left k c ↔ left k d := by simpa using hk
    simp only [Teichmuller.Penner.crossSign, hk, sub_self]
  have hsh : Teichmuller.Penner.shift A left c d =
      ∑ k ∈ hfin.toFinset, Teichmuller.Penner.crossSign (K := ℝ) left k c d • A k :=
    finsum_eq_sum_of_support_subset _ fun k hk => by
      by_contra h
      exact hk (by simp only [hzero k h, zero_smul])
  have h4 : HasSum (fun k => v c (g • z : ℍ) k - v d (g • z : ℍ) k) _ :=
    hasSum_sum_of_ne_finset_zero (s := hfin.toFinset) fun k hk => by
      have hk : left k c ↔ left k d := by simpa using hk
      simp only [v, ε, hk, sub_self]
  rw [h3.unique h4, hsh, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul]
  simp only [v, ε, Teichmuller.Penner.crossSign]
  split_ifs <;> ring

section Frame

open FareySet FareySet.IdealTriangulation FareySet.Developing Teichmuller Teichmuller.Penner

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]
  {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}
  {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  (hdet : ∀ g y, (ρ g y).det = 1) (hsm : ∀ g i j, Continuous fun y => ρ g y i j)
  (hsgn : ∀ g c, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • c) = s • (ρ g y *ᵥ logVec T B y c))
  {g : G} (hyp : ∀ y, 2 < |ρ g y 0 0 + ρ g y 1 1|)

include hdet hsm hsgn hyp in
/-- Only finitely many translates of the axis separate a point from a cusp. -/
theorem finite_separating_point (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) (y : ι → ℝ)
    (z : ℍ) (c : C) : {k : G ⧸ Subgroup.zpowers g |
      ¬(axisSide T B ρ g k c ↔ 0 < axisSinh (axisAt ρ g y k) z)}.Finite := by
  have := T.isFareyAction
  set lam := fun i : ι => Real.exp (y i)
  set u := pennerVec T lam B
  have hlam : ∀ i, 0 < lam i := fun i => Real.exp_pos _
  have hu := fun a b c => vecDet3_pennerVec_pos T hlam B (a := a) (b := b) (c := c)
  have hedge : ∀ a b, T.IsEdge s(a, b) → ∃ i, |vecDet (u a) (u b)| = Real.exp (y i) :=
    fun a b he => by
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 he
      exact ⟨i, abs_vecDet_pennerVec T hlam B hin hi⟩
  have hle : ∀ i, |y i| ≤ ∑ j, |y j| := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
  obtain ⟨a, b, d, ⟨ho, -, -, e3⟩, s1, s2, s3⟩ := exists_corner_horoSide_nonpos (T := T) (u := u)
    hin hu (Real.exp_pos (-∑ j, |y j|)) (M := Real.exp (∑ j, |y j|)) (fun a b he => by
      obtain ⟨i, hi⟩ := hedge a b he
      rw [hi, Real.exp_le_exp]
      linarith [neg_abs_le (y i), hle i]) (fun a b he => by
      obtain ⟨i, hi⟩ := hedge a b he
      rw [hi, Real.exp_le_exp]
      exact (le_abs_self _).trans (hle i)) z
  have hD : 0 < vecDet3 (u a) (u b) (u d) := hu a d b (T.isEdge_comm.1 e3) ho
  have hfin := finite_separating hdet hsgn hyp hin
  refine ((hfin c a).union ((hfin a b).union (hfin a d))).subset fun k hk => ?_
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
  obtain ⟨h1, h2, h3⟩ := hno
  refine hk ?_
  have hiff := axisSide_iff hdet hsgn hyp hsm y k
  set A := axisAt ρ g y k
  have hq : ∀ x, axisForm A (logVec T B y x) =
      A 1 0 * (u x).1 ^ 2 + (A 1 1 - A 0 0) * ((u x).1 * (u x).2) + -A 0 1 * (u x).2 ^ 2 := by
    intro x
    simp only [axisForm, det_pair, mulVec_pair, logVec, u, lam, cons_val_zero, cons_val_one,
      cons_val_fin_one]
    ring
  have hid := horoSide_combination z (u a) (u b) (u d) (A 1 1 - A 0 0) (-A 0 1) (A 1 0)
  rw [← hq, ← hq, ← hq] at hid
  have hσ : axisSinh A z =
      (A 1 0 * (z.re ^ 2 + z.im ^ 2) + (A 1 1 - A 0 0) * z.re + -A 0 1) / z.im := by
    rw [axisSinh, ← sub_eq_add_neg]
    rfl
  rw [← hσ] at hid
  rw [h1]
  refine ⟨fun ha => ?_, fun hpos => ?_⟩
  · have qa := (hiff a).1 ha
    have qb := (hiff b).1 (h2.1 ha)
    have qd := (hiff d).1 (h3.1 ha)
    by_contra hn
    have hsum := mul_nonpos_of_nonneg_of_nonpos hD.le (not_lt.1 hn)
    have m1 := mul_nonpos_of_nonpos_of_nonneg s1 qd.le
    have m2 := mul_nonpos_of_nonpos_of_nonneg s2 qa.le
    have m3 := mul_nonpos_of_nonpos_of_nonneg s3 qb.le
    have z1 := (mul_eq_zero.1 (by linarith : horoSide z (u a) (u b) *
      axisForm A (logVec T B y d) = 0)).resolve_right qd.ne'
    have z2 := (mul_eq_zero.1 (by linarith : horoSide z (u b) (u d) *
      axisForm A (logVec T B y a) = 0)).resolve_right qa.ne'
    have z3 := (mul_eq_zero.1 (by linarith : horoSide z (u d) (u a) *
      axisForm A (logVec T B y b) = 0)).resolve_right qb.ne'
    have h0 := horoSide_combination z (u a) (u b) (u d) 0 1 1
    rw [z1, z2, z3] at h0
    have : 0 < (1 * (z.re ^ 2 + z.im ^ 2) + 0 * z.re + 1) / z.im :=
      div_pos (by nlinarith [sq_nonneg z.re, sq_nonneg z.im]) z.im_pos
    nlinarith [mul_pos hD this]
  · by_contra ha
    have qa := not_lt.1 fun h => ha ((hiff a).2 h)
    have qb := not_lt.1 fun h => ha (h2.2 ((hiff b).2 h))
    have qd := not_lt.1 fun h => ha (h3.2 ((hiff d).2 h))
    linarith [mul_pos hD hpos, mul_nonneg_of_nonpos_of_nonpos s1 qd,
      mul_nonneg_of_nonpos_of_nonpos s2 qa, mul_nonneg_of_nonpos_of_nonpos s3 qb]

include hdet hsm hsgn hyp in
/-- **The imaginary part of the period** along `N`, the holonomy of `a`, of the series over the
translates of the axis of `g`. -/
theorem im_period_eq (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) {y : ι → ℝ} {a : G}
    (ha : 2 < |ρ a y 0 0 + ρ a y 1 1|) {N : SL(2, ℝ)}
    (hN : (N : Matrix (Fin 2) (Fin 2) ℝ) = ρ a y) {Θ : ℍ → ℂ}
    (hΘ : ∀ z : ℍ, HasSum (fun k => 1 / killing (axisAt ρ g y k) z ^ 2) (Θ z)) (c : C) :
    (period N Θ).im = 2 * Real.pi *
      (axisMat (ρ a y) * shift (axisAt ρ g y) (axisSide T B ρ g) c (a • c)).trace := by
  obtain ⟨-, -, -, -, -, -, -, hB2, -⟩ := exists_hyperbolic_decomp (hdet a y) ha
  have hA := axisAt_trace_det hdet hyp y
  have hpath : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => Complex.I + t * ((N • UpperHalfPlane.I : ℍ) - Complex.I))
      ((N • UpperHalfPlane.I : ℍ) - Complex.I) t := fun t => by
    simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const
      ((N • UpperHalfPlane.I : ℍ) - Complex.I)).const_add Complex.I
  have him : ∀ t ∈ uIcc (0 : ℝ) 1,
      0 < (Complex.I + t * ((N • UpperHalfPlane.I : ℍ) - Complex.I)).im := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    exact segment_im_pos _ ht
  rw [period, hN]
  refine im_integral_eq (fun k => (hA k).1) (fun k => (hA k).2) (axisMat_trace _) hB2 (g := N)
    (by rw [← hN]; exact conj_axisMat N) (MulAction.toPerm a) (fun k => ?_)
    (fun k => axisSide_smul hdet hsgn a k c) (finite_separating hdet hsgn hyp hin c (a • c))
    (fun t _ => hpath t) continuousOn_const him (z := UpperHalfPlane.I) ?_ ?_
    (finite_separating_point hdet hsm hsgn hyp hin y _ c) fun t ht => ?_
  · rw [Matrix.SpecialLinearGroup.coe_inv, hN]
    exact axisAt_smul hdet hsgn y a k
  · simp
  · simp
  · rw [UpperHalfPlane.ofComplex_apply_of_im_pos (him t ht)]
    exact hΘ ⟨_, him t ht⟩

end Frame

end FurtherNotions.WeilPetersson
