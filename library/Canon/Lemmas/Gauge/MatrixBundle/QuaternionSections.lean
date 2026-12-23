/-
Cocycles with values in the unit quaternions are trivial over a closed ball.
-/
import Canon.Lemmas.Gauge.RadialGauge.Transport
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Sections of a unit quaternion cocycle over a ball

A cocycle of unit quaternions on open sets that cover a closed ball of a finite-dimensional
normed space gives, through a partition `φ` with `∑ φ² = 1`, a smooth family of projections
`Q`.  The transport of `[Q', Q]` along the radii carries a vector fixed by `Q` at the centre to
vectors fixed by `Q` that nowhere vanish; their local coordinates, normalised, are sections
`s i = g i j * s j`.

## Main results

* `Gauge.exists_nonvanishing_fixed`: a non-vanishing field fixed by a smooth projection.
* `Gauge.exists_quaternion_sections`: the sections.
-/

open Set Metric Filter Topology
open scoped ContDiff Quaternion

noncomputable section

namespace Gauge

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A solution of a continuous linear equation on the unit interval that vanishes at one end
vanishes. -/
theorem eq_zero_of_linear_equation {C : ℝ → W →L[ℝ] W} (hC : ContinuousOn C (Icc 0 1))
    {z : ℝ → W} (hz : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt z (C s (z s)) s)
    (hend : z 0 = 0 ∨ z 1 = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : z s = 0 := by
  obtain ⟨L, hL⟩ := isCompact_Icc.bddAbove_image hC.norm
  have hlip : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith L.toNNReal (fun y => C t y) univ :=
    fun t ht => (ContinuousLinearMap.lipschitz (C t)).weaken (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
      exact le_max_of_le_left (hL ⟨t, ht, rfl⟩)) |>.lipschitzOnWith
  have hzc : ContinuousOn z (Icc 0 1) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  rcases hend with h | h
  · exact ODE_solution_unique_of_mem_Icc_right (v := fun t y => C t y) (s := fun _ => univ)
      (fun t ht => hlip t (Ico_subset_Icc_self ht)) hzc
      (fun t ht => (hz t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      continuousOn_const (fun t _ => by simpa using hasDerivWithinAt_const t (Ici t) (0 : W))
      (fun _ _ => mem_univ _) h hs
  · exact ODE_solution_unique_of_mem_Icc_left (v := fun t y => C t y) (s := fun _ => univ)
      (fun t ht => hlip t (Ioc_subset_Icc_self ht)) hzc
      (fun t ht => (hz t (Ioc_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      continuousOn_const (fun t _ => by simpa using hasDerivWithinAt_const t (Iic t) (0 : W))
      (fun _ _ => mem_univ _) h hs

/-- If `D` is a derivative of a curve of projections at `P`, then `C = D P - P D` satisfies
`D + P C = C P`. -/
theorem add_mul_commutator_eq {B : Type*} [Ring B] {P D : B} (hP : P * P = P)
    (hD : D = D * P + P * D) : D + P * (D * P - P * D) = (D * P - P * D) * P := by
  have h0 : P * D * P = 0 := by
    have h := congrArg (fun T => P * T * P) hD
    simp only [mul_add, add_mul, mul_assoc, hP] at h
    simpa [← mul_assoc, hP] using h
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, hP, h0, mul_assoc D, hP, zero_sub, sub_zero]
  nth_rewrite 1 [hD]
  abel

/-- Along a curve of projections a solution of the equation of transport by `P' P - P P'` has
a defect that solves the same equation. -/
theorem hasDerivAt_projection_defect {P : ℝ → W →L[ℝ] W} {y : ℝ → W} {D : W →L[ℝ] W} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hPP : ∀ r ∈ Icc (0 : ℝ) 1, P r * P r = P r)
    (hP : HasDerivAt P D s) (hy : HasDerivAt y ((D * P s - P s * D) (y s)) s) :
    HasDerivAt (fun r => P r (y r) - y r) ((D * P s - P s * D) (P s (y s) - y s)) s := by
  have hid : D = D * P s + P s * D :=
    (uniqueDiffOn_Icc (zero_lt_one' ℝ) s hs).eq_deriv _
      (hP.hasDerivWithinAt.congr (fun r hr => hPP r hr) (hPP s hs))
      (hP.mul hP).hasDerivWithinAt
  have halg := DFunLike.congr_fun (add_mul_commutator_eq (hPP s hs) hid) (y s)
  refine ((hP.clm_apply hy).sub hy).congr_deriv ?_
  rw [map_sub]
  exact congrArg (· - (D * P s - P s * D) (y s)) halg

variable [FiniteDimensional ℝ W] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **A smooth family of projections over a ball carries a non-vanishing fixed field.** -/
theorem exists_nonvanishing_fixed {R : ℝ} {Q : E → W →L[ℝ] W}
    (hQ : ContDiffOn ℝ ∞ Q (ball 0 R)) (hQQ : ∀ x ∈ ball (0 : E) R, Q x * Q x = Q x)
    {w₀ : W} (hw₀ : w₀ ≠ 0) (hfix : Q 0 w₀ = w₀) :
    ∃ w : E → W, ContDiffOn ℝ ∞ w (ball 0 R) ∧
      ∀ x ∈ ball (0 : E) R, Q x (w x) = w x ∧ w x ≠ 0 := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ Q) (ball 0 R) :=
    hQ.fderiv_of_isOpen isOpen_ball (m := ∞) le_rfl
  set A : E → E →L[ℝ] W →L[ℝ] W := fun x =>
    ((ContinuousLinearMap.mul ℝ (W →L[ℝ] W)) (Q x)).comp (fderiv ℝ Q x) -
      ((ContinuousLinearMap.mul ℝ (W →L[ℝ] W)).flip (Q x)).comp (fderiv ℝ Q x) with hA
  have hAs : ContDiffOn ℝ ∞ A (ball 0 R) := contDiffOn_clm_apply.2 fun v => by
    have hv := hD.clm_apply (contDiffOn_const (c := v))
    exact ((hQ.mul hv).sub (hv.mul hQ)).congr fun y _ => by simp [hA]
  obtain ⟨u, hu, hG⟩ := RadialGauge.exists_transport hAs
  refine ⟨fun x => u x w₀, hu.clm_apply contDiffOn_const, fun x hx => ?_⟩
  obtain ⟨G, hG0, hd⟩ := hG x hx
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ ball (0 : E) R := fun s hs =>
    RadialGauge.smul_mem_ball hx hs
  set D : ℝ → W →L[ℝ] W := fun s => fderiv ℝ Q (s • x) x
  set C : ℝ → W →L[ℝ] W := fun s => D s * Q (s • x) - Q (s • x) * D s with hC
  have hQd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => Q (r • x)) (D s) s := fun s hs => by
    simpa [Function.comp_def] using ((hQ.differentiableOn (by simp) _ (hmem s hs)).differentiableAt
      (isOpen_ball.mem_nhds (hmem s hs))).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).smul_const x)
  have hCc : ContinuousOn C (Icc 0 1) := by
    have h1 : ContinuousOn (fun s : ℝ => Q (s • x)) (Icc 0 1) :=
      hQ.continuousOn.comp (by fun_prop) hmem
    have h2 : ContinuousOn D (Icc 0 1) :=
      (hD.continuousOn.comp (by fun_prop) hmem).clm_apply continuousOn_const
    exact (h2.mul h1).sub (h1.mul h2)
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => G r w₀) (C s (G s w₀)) s := fun s hs => by
    refine (((hd s hs).2.clm_apply (hasDerivAt_const s w₀))).congr_deriv ?_
    simp [hA, hC, D]
  -- `Q y - y` solves the same equation
  have hz : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => Q (r • x) (G r w₀) - G r w₀)
      (C s (Q (s • x) (G s w₀) - G s w₀)) s := fun s hs =>
    hasDerivAt_projection_defect (P := fun r => Q (r • x)) hs (fun r hr => hQQ _ (hmem r hr))
      (hQd s hs) (hy s hs)
  have h1 := hd 1 (right_mem_Icc.2 zero_le_one)
  rw [one_smul] at h1
  refine ⟨?_, fun h => hw₀ ?_⟩
  · have := eq_zero_of_linear_equation hCc hz (Or.inl (by simp [hG0, hfix]))
      (right_mem_Icc.2 zero_le_one)
    simpa [one_smul, ← h1.1, sub_eq_zero] using this
  · have := eq_zero_of_linear_equation hCc hy (Or.inr (by rw [← h1.1]; exact h))
      (left_mem_Icc.2 zero_le_one)
    simpa [hG0] using this

variable {ι : Type*} {U : ι → Set E} {g : ι → ι → E → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] in
/-- A product with a cut-off whose closed support lies where the second factor is smooth is
smooth. -/
theorem contDiffOn_smul_of_tsupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → ℝ} {f : E → F} {O V : Set E} (hO : IsOpen O) (hV : IsOpen V)
    (hφ : ContDiffOn ℝ ∞ φ O) (hf : ContDiffOn ℝ ∞ f (O ∩ V))
    (hs : ∀ x ∈ O, x ∉ V → φ =ᶠ[𝓝 x] 0) : ContDiffOn ℝ ∞ (fun x => φ x • f x) O := by
  intro x hx
  by_cases hV' : x ∈ V
  · exact (((hφ.contDiffAt (hO.mem_nhds hx)).smul
      (hf.contDiffAt ((hO.inter hV).mem_nhds ⟨hx, hV'⟩)))).contDiffWithinAt
  · exact (contDiffAt_const.congr_of_eventuallyEq ((hs x hx hV').mono fun y hy => by
      simp [hy] : (fun x => φ x • f x) =ᶠ[𝓝 x] fun _ => (0 : F))).contDiffWithinAt

/-- **A cocycle of unit quaternions over a closed ball has sections over the open ball.** -/
theorem exists_quaternion_sections (hU : ∀ i, IsOpen (U i))
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) (U i ∩ U j))
    (hnorm : ∀ i j, ∀ x ∈ U i ∩ U j, ‖g i j x‖ = 1)
    (hone : ∀ i, ∀ x ∈ U i, g i i x = 1)
    (hmul : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j x * g j k x = g i k x)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hcov : closedBall x₀ R ⊆ ⋃ i, U i) :
    ∃ s : ι → E → ℍ[ℝ], (∀ i, ContDiffOn ℝ ∞ (s i) (U i ∩ ball x₀ R)) ∧
      (∀ i, ∀ x ∈ U i ∩ ball x₀ R, ‖s i x‖ = 1) ∧
      ∀ i j, ∀ x ∈ U i ∩ U j ∩ ball x₀ R, s i x = g i j x * s j x := by
  classical
  -- finitely many bumps inside the cover
  have hloc : ∀ p : closedBall x₀ R, ∃ (i : ι) (f : ContDiffBump (p : E)),
      closedBall (p : E) f.rOut ⊆ U i := fun p => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov p.2)
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 ((hU i).mem_nhds hi)
    exact ⟨i, ⟨r / 2, r, by positivity, by linarith⟩, hsub⟩
  choose a f hf using hloc
  obtain ⟨t, ht⟩ := (isCompact_closedBall x₀ R).elim_finite_subcover
    (fun p : closedBall x₀ R => ball (p : E) (f p).rIn) (fun _ => isOpen_ball) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (f ⟨x, hx⟩).rIn_pos⟩
  set N : E → ℝ := fun x => ∑ p : t, (f p.1 x) ^ 2 with hNdef
  have hNs : ContDiff ℝ ∞ N := ContDiff.sum fun p _ => (f p.1).contDiff.pow 2
  set O := {x | 0 < N x}
  have hOo : IsOpen O := isOpen_lt continuous_const hNs.continuous
  have hsub : ball x₀ R ⊆ O := fun x hx => by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht (ball_subset_closedBall hx))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun q : t => (f q.1 x) ^ 2)
      (fun q _ => sq_nonneg _) (Finset.mem_univ (⟨p, hp⟩ : t)))
    rw [(f p).one_of_mem_closedBall (ball_subset_closedBall hxp)]
    norm_num
  set φ : t → E → ℝ := fun p x => f p.1 x / Real.sqrt (N x)
  have hφ : ∀ p, ContDiffOn ℝ ∞ (φ p) O := fun p =>
    (f p.1).contDiff.contDiffOn.div (hNs.contDiffOn.sqrt fun x (hx : 0 < N x) => hx.ne')
      fun x hx => (Real.sqrt_pos.2 hx).ne'
  have hsum : ∀ x ∈ O, ∑ p, φ p x * φ p x = 1 := fun x hx => by
    have hx' : (0 : ℝ) < N x := hx
    simp only [φ, div_mul_div_comm, Real.mul_self_sqrt hx'.le]
    rw [← Finset.sum_div, div_eq_one_iff_eq hx'.ne']
    simp only [N, pow_two]
  have hsupp : ∀ p x, φ p x ≠ 0 → x ∈ U (a p.1) := fun p x h => hf p.1 (by
    have h' : f p.1 x ≠ 0 := fun e => h (by simp [φ, e])
    rw [← (f p.1).tsupport_eq]
    exact subset_closure h')
  have hev : ∀ p x, x ∉ U (a p.1) → φ p =ᶠ[𝓝 x] 0 := fun p x hx => by
    have hx' : x ∉ tsupport (f p.1) := fun h => hx (hf p.1 ((f p.1).tsupport_eq ▸ h))
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hx')] with y hy
    simp [φ, hy]
  -- the cocycle times a cut-off
  set h : ι → t → E → ℍ[ℝ] := fun i p x => φ p x • g i (a p.1) x
  have hhs : ∀ i p, ContDiffOn ℝ ∞ (h i p) (O ∩ U i) := fun i p =>
    contDiffOn_smul_of_tsupport (hOo.inter (hU i)) (hU (a p.1))
      ((hφ p).mono inter_subset_left)
      ((hg i (a p.1)).mono fun x hx => ⟨hx.1.2, hx.2⟩) fun x _ hx => hev p x hx
  have hch : ∀ i j p x, x ∈ U i → x ∈ U j → g i j x * h j p x = h i p x := fun i j p x hi hj => by
    by_cases hz : φ p x = 0
    · simp [h, hz]
    · simp only [h, mul_smul_comm]
      rw [hmul i j (a p.1) x ⟨⟨hi, hj⟩, hsupp p x hz⟩]
  set T : t → t → E → ℍ[ℝ] := fun j k x => φ j x • h (a j.1) k x
  have hTs : ∀ j k, ContDiffOn ℝ ∞ (T j k) O := fun j k =>
    contDiffOn_smul_of_tsupport hOo (hU (a j.1)) (hφ j) (hhs (a j.1) k) fun x _ hx => hev j x hx
  set Q : E → (t → ℍ[ℝ]) →L[ℝ] (t → ℍ[ℝ]) := fun x => ContinuousLinearMap.pi fun j => ∑ k,
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] (T j k x)).comp (ContinuousLinearMap.proj k)
  have hQapply : ∀ x w j, Q x w j = ∑ k, T j k x * w k := fun x w j => by simp [Q]
  have hQs : ContDiffOn ℝ ∞ Q O := contDiffOn_clm_apply.2 fun w => contDiffOn_pi.2 fun j => by
    simp only [hQapply]
    exact ContDiffOn.sum fun k _ => (hTs j k).mul contDiffOn_const
  have hTT : ∀ x ∈ O, ∀ j k, ∑ l, T j l x * T l k x = T j k x := fun x hx j k => by
    have e : ∀ l, T j l x * T l k x = (φ l x * φ l x) • T j k x := fun l => by
      by_cases hl : φ l x = 0
      · simp [T, h, hl]
      by_cases hj : φ j x = 0
      · simp [T, h, hj]
      by_cases hk : φ k x = 0
      · simp [T, h, hk]
      simp only [T, h, smul_mul_assoc, mul_smul_comm, smul_smul,
        hmul (a j.1) (a l.1) (a k.1) x ⟨⟨hsupp j x hj, hsupp l x hl⟩, hsupp k x hk⟩]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun l _ => e l, ← Finset.sum_smul, hsum x hx, one_smul]
  have hQQ : ∀ x ∈ O, Q x * Q x = Q x := fun x hx => by
    ext1 w
    ext1 j
    change Q x (Q x w) j = Q x w j
    simp only [hQapply, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hTT x hx]
  -- the starting vector
  have hx₀ : x₀ ∈ O := hsub (mem_ball_self hR)
  obtain ⟨j₀, hj₀⟩ : ∃ j, φ j x₀ ≠ 0 := by
    by_contra hn
    push Not at hn
    simpa [hn] using hsum x₀ hx₀
  set w₀ : t → ℍ[ℝ] := fun k => φ k x₀ • g (a k.1) (a j₀.1) x₀
  have hw₀ : w₀ ≠ 0 := fun e => hj₀ (by
    simpa [w₀, hone _ _ (hsupp j₀ x₀ hj₀)] using congrFun e j₀)
  have hfix : Q x₀ w₀ = w₀ := funext fun j => by
    have e : ∀ l, T j l x₀ * w₀ l = (φ l x₀ * φ l x₀) • w₀ j := fun l => by
      by_cases hl : φ l x₀ = 0
      · simp [T, h, w₀, hl]
      by_cases hj : φ j x₀ = 0
      · simp [T, h, w₀, hj]
      simp only [T, h, w₀, smul_mul_assoc, mul_smul_comm, smul_smul,
        hmul (a j.1) (a l.1) (a j₀.1) x₀ ⟨⟨hsupp j x₀ hj, hsupp l x₀ hl⟩, hsupp j₀ x₀ hj₀⟩]
      congr 1
      ring
    rw [hQapply, Finset.sum_congr rfl fun l _ => e l, ← Finset.sum_smul, hsum x₀ hx₀, one_smul]
  -- the field
  have hmap : MapsTo (fun y => x₀ + y) (ball (0 : E) R) O := fun y hy => hsub (by
    simpa [mem_ball, dist_eq_norm] using hy)
  obtain ⟨w', hw's, hw'⟩ := exists_nonvanishing_fixed (Q := fun y => Q (x₀ + y))
    (hQs.comp (contDiff_const.add contDiff_id).contDiffOn hmap)
    (fun y hy => hQQ _ (hmap hy)) hw₀ (by simpa using hfix)
  set w : E → t → ℍ[ℝ] := fun x => w' (x - x₀)
  have hws : ContDiffOn ℝ ∞ w (ball x₀ R) :=
    hw's.comp (contDiff_id.sub contDiff_const).contDiffOn fun x hx => by
      simpa [mem_ball, dist_eq_norm] using hx
  have hw : ∀ x ∈ ball x₀ R, Q x (w x) = w x ∧ w x ≠ 0 := fun x hx => by
    simpa [w] using hw' (x - x₀) (by simpa [mem_ball, dist_eq_norm] using hx)
  set σ : ι → E → ℍ[ℝ] := fun i x => ∑ k, h i k x * w x k
  have hσ : ∀ i j x, x ∈ U i → x ∈ U j → σ i x = g i j x * σ j x := fun i j x hi hj => by
    simp only [σ, Finset.mul_sum, ← mul_assoc, hch i j _ x hi hj]
  have hσ0 : ∀ i, ∀ x ∈ U i ∩ ball x₀ R, σ i x ≠ 0 := fun i x ⟨hi, hx⟩ h0 => by
    obtain ⟨hfx, hne⟩ := hw x hx
    refine hne (funext fun j => ?_)
    have e : w x j = φ j x • σ (a j.1) x := by
      conv_lhs => rw [← hfx, hQapply]
      simp only [σ, T, Finset.smul_sum, smul_mul_assoc]
    by_cases hj : φ j x = 0
    · simp [e, hj]
    · rw [e, hσ (a j.1) i x (hsupp j x hj) hi, h0, mul_zero, smul_zero, Pi.zero_apply]
  have hσs : ∀ i, ContDiffOn ℝ ∞ (σ i) (U i ∩ ball x₀ R) := fun i =>
    ContDiffOn.sum fun k _ => ((hhs i k).mono fun x hx => ⟨hsub hx.2, hx.1⟩).mul
      ((contDiffOn_pi.1 hws k).mono inter_subset_right)
  refine ⟨fun i x => ‖σ i x‖⁻¹ • σ i x, fun i => ?_, fun i x hx => ?_, fun i j x hx => ?_⟩
  · exact ((ContDiffOn.norm ℝ (hσs i) fun x hx => hσ0 i x hx).inv
      fun x hx => norm_ne_zero_iff.2 (hσ0 i x hx)).smul (hσs i)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hσ0 i x hx))]
  · simp only [hσ i j x hx.1.1 hx.1.2, norm_mul, hnorm i j x hx.1, one_mul, mul_smul_comm]

end Gauge
