/-
The saddle flow on the handles of a framed surgery.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.BandFoot
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleEnds
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Box
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.OrbitMap
import Canon.Lemmas.Manifold.CutSurgeryUnique
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold3.EightResolution.EndParam
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Conjugate
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# The saddle flow on the handles of a framed surgery

The handles of a framed surgery, `BordismPresentation.Signature.HandleCobordism.Carrier g`, carry a
flow which is linear near the axes of each handle, `(X, Y) ↦ (exp (-t) X, exp t Y)`, and which moves
the points of the levels along the line.  The levels of height `-1` and `1` are copies of the
manifold and of the surgered manifold, and the orbits through them are two ends.

## Main definitions

* `Published3.Links.HandleFlow.flow g R`: the flow, `R` being a squared distance from the cores.
* `Published3.Links.HandleFlow.orbitCobordism g hR`: the handles with the orbits as their ends.

## Main results

* `Published3.Links.HandleFlow.flow_level`, `Published3.Links.HandleFlow.flow_handle`: the flow in
  the charts.
* `Published3.Links.HandleFlow.mem_range_low_iff`, `Published3.Links.HandleFlow.mem_range_high_iff`:
  the points on the orbits of the two levels.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB BordismPresentation.Signature
open BordismPresentation.Signature.HandleCobordism
open Canon (coreCircle exchangeCircles IsFramedSurgeryGluing circleDir circleDir_mul IsFlowOf
  norm_mul_circleDir)
open Canon.FlowHandle (boxFlow boxFlow_apply)
open Canon.GraphSplitting (velocity isFlowOf_velocity)
open Canon.RokhlinTrace

noncomputable section

namespace Published3.Links.HandleFlow

/-- The height reached in the time `t` from the height `T` along an orbit of the linear saddle
flow, `r` being the constant product of the squares of its two coordinates. -/
def saddleHeight (t T r : ℝ) : ℝ :=
  Real.cosh (2 * t) * T + Real.sinh (2 * t) * √(T ^ 2 + 4 * r)

/-- At the time zero nothing has moved. -/
theorem saddleHeight_zero (T r : ℝ) : saddleHeight 0 T r = T := by simp [saddleHeight]

/-- The flow turns the height and the square root by a hyperbolic angle. -/
theorem sqrt_saddleHeight (t T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    √(saddleHeight t T r ^ 2 + 4 * r) =
      Real.cosh (2 * t) * √(T ^ 2 + 4 * r) + Real.sinh (2 * t) * T := by
  have hD : √(T ^ 2 + 4 * r) ^ 2 = T ^ 2 + 4 * r := Real.sq_sqrt (by positivity)
  have hT : |T| ≤ √(T ^ 2 + 4 * r) := Real.abs_le_sqrt (by linarith)
  have hs : |Real.sinh (2 * t)| ≤ Real.cosh (2 * t) :=
    abs_le_of_sq_le_sq (by rw [Real.cosh_sq]; linarith) (Real.cosh_pos _).le
  have hnn : 0 ≤ Real.cosh (2 * t) * √(T ^ 2 + 4 * r) + Real.sinh (2 * t) * T := by
    have h := mul_le_mul hs hT (abs_nonneg _) (Real.cosh_pos _).le
    rw [← abs_mul] at h
    linarith [neg_abs_le (Real.sinh (2 * t) * T)]
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) hnn, saddleHeight]
  have hc := Real.cosh_sq (2 * t)
  linear_combination -(√(T ^ 2 + 4 * r) ^ 2 - T ^ 2) * hc - hD

/-- The times add up. -/
theorem saddleHeight_add (s t T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    saddleHeight (s + t) T r = saddleHeight s (saddleHeight t T r) r := by
  rw [saddleHeight, saddleHeight, sqrt_saddleHeight t T hr, saddleHeight, mul_add, Real.cosh_add,
    Real.sinh_add]
  ring

/-- The height along an orbit of the linear flow. -/
theorem saddleHeight_sq (t a b : ℝ) :
    saddleHeight t (b ^ 2 - a ^ 2) ((a * b) ^ 2) =
      (Real.exp t * b) ^ 2 - (Real.exp (-t) * a) ^ 2 := by
  have h : √((b ^ 2 - a ^ 2) ^ 2 + 4 * (a * b) ^ 2) = b ^ 2 + a ^ 2 := by
    rw [show (b ^ 2 - a ^ 2) ^ 2 + 4 * (a * b) ^ 2 = (b ^ 2 + a ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [saddleHeight, h, Real.cosh_eq, Real.sinh_eq, mul_pow, mul_pow, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul]
  push_cast
  rw [mul_neg]
  ring

/-- The height grows along the orbits. -/
theorem hasDerivAt_saddleHeight (t T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun s => saddleHeight s T r) (2 * √(saddleHeight t T r ^ 2 + 4 * r)) t := by
  rw [sqrt_saddleHeight t T hr]
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  refine ((h2.cosh.mul_const T).add (h2.sinh.mul_const √(T ^ 2 + 4 * r))).congr_deriv ?_
  ring

/-- The height reached is smooth off the saddle point. -/
theorem contDiffAt_saddleHeight {q : ℝ × ℝ × ℝ} (hq : q.2.1 ^ 2 + 4 * q.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => saddleHeight q.1 q.2.1 q.2.2) q := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => 2 * q.1 := contDiff_const.mul contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 ^ 2 + 4 * q.2.2 :=
    (h2.pow 2).add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
  exact (((Real.contDiff_cosh.comp h1).mul h2).contDiffAt).add
    ((Real.contDiff_sinh.comp h1).contDiffAt.mul (h3.contDiffAt.sqrt hq))

/-- Over a core the heights stay negative. -/
theorem saddleHeight_core (t : ℝ) {T : ℝ} (hT : T < 0) :
    saddleHeight t T 0 = Real.exp (-(2 * t)) * T := by
  rw [saddleHeight, mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hT, ← Real.cosh_sub_sinh]
  ring

/-- Off the cores an orbit reaches every height. -/
theorem exists_saddleHeight_eq (T c : ℝ) {r : ℝ} (hr : 0 < r) : ∃ t, saddleHeight t T r = c := by
  set k := √(4 * r)
  have hk : 0 < k := Real.sqrt_pos.2 (by positivity)
  have hk2 : k ^ 2 = 4 * r := Real.sq_sqrt (by positivity)
  obtain ⟨x, rfl⟩ : ∃ x, k * x = T := ⟨T / k, by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, k * y = c := ⟨c / k, by field_simp⟩
  have hD : √((k * x) ^ 2 + 4 * r) = k * √(1 + x ^ 2) := by
    rw [← hk2, show (k * x) ^ 2 + k ^ 2 = k ^ 2 * (1 + x ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  have hx : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨(Real.arsinh y - Real.arsinh x) / 2, ?_⟩
  rw [saddleHeight, hD, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.cosh_sub, Real.sinh_sub,
    Real.sinh_arsinh, Real.sinh_arsinh, Real.cosh_arsinh, Real.cosh_arsinh]
  linear_combination k * y * hx

variable {N N' : ClosedOrientedManifold 3} {ι : Type} {τ : ι → Circle × ℂ → N.carrier}
  {σ : ι → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}
  (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ)
  {R : N.carrier → ℝ}

/-- A smooth function, positive off the cores of the tubes, which is the square of the distance
from the core in the tubes of radius eight. -/
structure IsCoreDistance (τ : ι → Circle × ℂ → N.carrier) (R : N.carrier → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ R
  pos : ∀ x, x ∉ ⋃ i, coreCircle (τ i) → 0 < R x
  apply_tube : ∀ i q, ‖q.2‖ ≤ 8 → R (τ i q) = ‖q.2‖ ^ 2

/-- On the cores the distance is zero. -/
theorem IsCoreDistance.eq_zero (hR : IsCoreDistance τ R) {x : N.carrier}
    (hx : x ∈ ⋃ i, coreCircle (τ i)) : R x = 0 := by
  obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
  simpa using hR.apply_tube i (z, 0) (by simp)

/-- The distance is nowhere negative. -/
theorem IsCoreDistance.nonneg (hR : IsCoreDistance τ R) (x : N.carrier) : 0 ≤ R x := by
  by_cases hx : x ∈ ⋃ i, coreCircle (τ i)
  · exact (hR.eq_zero hx).ge
  · exact (hR.pos x hx).le

/-- What the squared distance from a core lacks to its value far away. -/
def distanceGap (q : Circle × ℂ) : ℝ :=
  Real.smoothTransition (65 - ‖q.2‖ ^ 2) * (65 - ‖q.2‖ ^ 2)

/-- The gap is smooth. -/
theorem contMDiff_distanceGap : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ distanceGap := by
  have h : ContDiff ℝ ∞ fun w : ℂ => Real.smoothTransition (65 - ‖w‖ ^ 2) * (65 - ‖w‖ ^ 2) := by
    have h1 : ContDiff ℝ ∞ fun w : ℂ => 65 - ‖w‖ ^ 2 := contDiff_const.sub (contDiff_id.norm_sq ℝ)
    exact (Real.smoothTransition.contDiff.comp h1).mul h1
  exact h.contMDiff.comp contMDiff_snd

include g in
/-- There is such a distance. -/
theorem exists_isCoreDistance : ∃ R, IsCoreDistance τ R := by
  classical
  have := g.link.finite
  have := Fintype.ofFinite ι
  have hd : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i) := fun i =>
    (g.link.tube i).isLocalDiffeomorph
  have hi : ∀ i, Injective (τ i) := fun i => (g.link.tube i).isOpenEmbedding.injective
  have hsum : ∀ i q, ∑ j, extend (τ j) distanceGap 0 (τ i q) = distanceGap q := fun i q => by
    rw [Finset.sum_eq_single i, (hi i).extend_apply]
    · exact fun j _ hj => extend_apply' _ _ _ fun ⟨r, hr⟩ =>
        disjoint_left.1 (g.link.disjoint hj) ⟨r, rfl⟩ ⟨q, hr.symm⟩
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨fun x => 65 - ∑ j, extend (τ j) distanceGap 0 x, ?_, fun x hx => ?_, fun i q hq => ?_⟩
  · refine contMDiff_const.sub (contMDiff_finsetSum fun i _ => Manifold.contMDiff_extend_zero
      (hd i) (hi i) contMDiff_distanceGap (K := univ ×ˢ Metric.closedBall 0 9)
      (isCompact_univ.prod (isCompact_closedBall _ _)) fun q hq => ?_)
    have hq' : 9 < ‖q.2‖ := by simpa using hq
    rw [distanceGap, Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul]
  · by_cases h : ∃ i q, τ i q = x
    · obtain ⟨i, q, rfl⟩ := h
      have hq : 0 < ‖q.2‖ := norm_pos_iff.2 fun h0 => hx (mem_iUnion.2 ⟨i, q.1,
        congrArg (τ i) (Prod.ext rfl h0.symm)⟩)
      rw [hsum, distanceGap, sub_pos]
      have h1 := Real.smoothTransition.nonneg (65 - ‖q.2‖ ^ 2)
      have h2 := Real.smoothTransition.le_one (65 - ‖q.2‖ ^ 2)
      rcases le_or_gt (65 - ‖q.2‖ ^ 2) 0 with h | h <;> nlinarith
    · have h0 : ∑ j, extend (τ j) distanceGap 0 x = 0 := Finset.sum_eq_zero fun i _ =>
        extend_apply' _ _ _ fun ⟨q, hq⟩ => h ⟨i, q, hq⟩
      norm_num [h0]
  · rw [hsum, distanceGap, Real.smoothTransition.one_of_one_le
      (by nlinarith [norm_nonneg q.2])]
    ring

variable [Nonempty N.carrier]

open Classical in
/-- The flow of the handles: over each point of the manifold the height moves as on the orbits of
the linear saddle flow. -/
def flow (R : N.carrier → ℝ) (t : ℝ) (x : Carrier g) : Carrier g :=
  if h : ∃ q ∈ levelDomain g, level g q = x then
    level g (saddleHeight t h.choose.1 (R h.choose.2), h.choose.2)
  else if h' : ∃ i w, handle g i (0, w) = x then
    handle g h'.choose (0, Real.exp t • h'.choose_spec.choose)
  else x

/-- The flow on the levels. -/
theorem flow_level (t : ℝ) {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) :
    flow g R t (level g q) = level g (saddleHeight t q.1 (R q.2), q.2) := by
  have h : ∃ q' ∈ levelDomain g, level g q' = level g q := ⟨q, hq, rfl⟩
  rw [flow, dif_pos h, injOn_level g h.choose_spec.1 hq h.choose_spec.2]

/-- The flow on the cocores. -/
theorem flow_cocore (t : ℝ) (i : ι) (w : ℂ) :
    flow g R t (handle g i (0, w)) = handle g i (0, Real.exp t • w) := by
  have h : ¬∃ q ∈ levelDomain g, level g q = handle g i (0, w) := fun ⟨q, hq, h⟩ =>
    ((level_eq_handle_iff g hq).1 h).1 rfl
  have h' : ∃ j v, handle g j (0, v) = handle g i (0, w) := ⟨i, w, rfl⟩
  rw [flow, dif_neg h, dif_pos h']
  obtain ⟨h₁, h₂⟩ := (handle_eq_iff g).1 h'.choose_spec.choose_spec
  exact (handle_eq_iff g).2
    ⟨h₁, Prod.ext rfl (congrArg (Real.exp t • ·) (congrArg Prod.snd h₂))⟩

/-- Near the axes of a handle the flow is linear. -/
theorem flow_handle (hR : IsCoreDistance τ R) (t : ℝ) (i : ι) {p : ℂ × ℂ}
    (hp : ‖p.1‖ * ‖p.2‖ ≤ 8) : flow g R t (handle g i p) = handle g i (boxFlow t p) := by
  obtain ⟨x, y⟩ := p
  rcases eq_or_ne x 0 with rfl | hx
  · rw [flow_cocore, boxFlow_apply, smul_zero]
  · have hx' : (boxFlow t (x, y)).1 ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hx
    rw [handle_eq_level g i (p := (x, y)) hx, flow_level g t
      (q := ((handleTube (x, y)).2, τ i (handleTube (x, y)).1))
      (timeTube_mem_levelDomain g i (p := (x, y)) hx), handle_eq_level g i hx',
      hR.apply_tube i (handleTube (x, y)).1 (by simpa [handleTube] using hp)]
    refine congrArg (level g) (Prod.ext ?_ (congrArg (τ i) (Prod.ext ?_ ?_)))
    · simp only [handleTube, boxFlow_apply, norm_mul, Complex.norm_real, norm_smul,
        Real.norm_eq_abs, Real.abs_exp, abs_norm]
      exact saddleHeight_sq t ‖x‖ ‖y‖
    · show circleDir x = circleDir (Real.exp (-t) • x)
      conv_rhs => rw [← norm_mul_circleDir x, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
      exact (circleDir_mul (mul_pos (Real.exp_pos _) (norm_pos_iff.2 hx)) _).symm
    · show (‖x‖ : ℂ) * y = (‖Real.exp (-t) • x‖ : ℂ) * (Real.exp t • y)
      have h1 : ((Real.exp (-t) : ℝ) : ℂ) * (Real.exp t : ℝ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, Complex.real_smul, Complex.ofReal_mul]
      linear_combination -(‖x‖ : ℂ) * y * h1

omit [Nonempty N.carrier] in
/-- The flow stays over the levels. -/
theorem saddleHeight_mem (hR : IsCoreDistance τ R) (t : ℝ) {q : ℝ × N.carrier}
    (hq : q ∈ levelDomain g) : (saddleHeight t q.1 (R q.2), q.2) ∈ levelDomain g := by
  by_cases h : q.2 ∈ ⋃ i, coreCircle (τ i)
  · have hT : q.1 < 0 := hq.resolve_right (not_not.2 h)
    exact .inl (by
      rw [hR.eq_zero h, saddleHeight_core t hT]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) hT)
  · exact .inr h

omit [Nonempty N.carrier] in
/-- Over the levels the height reached is smooth. -/
theorem radicand_pos (hR : IsCoreDistance τ R) {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) :
    0 < q.1 ^ 2 + 4 * R q.2 := by
  rcases hq with h | h
  · nlinarith [hR.nonneg q.2, show q.1 < 0 from h]
  · nlinarith [hR.pos q.2 h, sq_nonneg q.1]

/-- At the time zero nothing has moved. -/
theorem flow_zero (x : Carrier g) : flow g R 0 x = x := by
  obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g x
  · rw [flow_level g 0 hq, saddleHeight_zero]
  · rw [flow_cocore, Real.exp_zero, one_smul]

/-- The times add up. -/
theorem flow_add (hR : IsCoreDistance τ R) (s t : ℝ) (x : Carrier g) :
    flow g R (s + t) x = flow g R s (flow g R t x) := by
  obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g x
  · rw [flow_level g _ hq, flow_level g _ hq, flow_level g _ (saddleHeight_mem g hR t hq),
      saddleHeight_add s t q.1 (hR.nonneg q.2)]
  · rw [flow_cocore, flow_cocore, flow_cocore, smul_smul, Real.exp_add]

/-- The linear flow is smooth in the time and the point. -/
theorem contDiff_boxFlow : ContDiff ℝ ∞ fun u : ℝ × (ℂ × ℂ) => boxFlow u.1 u.2 := by
  simp only [boxFlow_apply]
  exact ((Real.contDiff_exp.comp contDiff_fst.neg).smul (contDiff_fst.comp contDiff_snd)).prodMk
    ((Real.contDiff_exp.comp contDiff_fst).smul (contDiff_snd.comp contDiff_snd))

/-- The flow is smooth in the time and the point. -/
theorem contMDiff_flow (hR : IsCoreDistance τ R) :
    ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun u : ℝ × Carrier g => flow g R u.1 u.2 := by
  rintro ⟨t, x⟩
  obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g x
  · refine Manifold.contMDiffAt_of_eventually_comp_eq (x := (t, q))
      (b := fun u : ℝ × (ℝ × N.carrier) => level g (saddleHeight u.1 u.2.1 (R u.2.2), u.2.2))
      (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap
        (isLocalDiffeomorphAt_level g hq)) ?_ ?_
    · have h1 : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          fun u : ℝ × (ℝ × N.carrier) => (u.1, u.2.1, R u.2.2) :=
        contMDiff_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).prodMk_space
          (hR.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))
      have h2 := (contDiffAt_saddleHeight (q := (t, q.1, R q.2))
        (radicand_pos g hR hq).ne').contMDiffAt.comp (t, q) (h1 (t, q))
      exact (isLocalDiffeomorphAt_level g (saddleHeight_mem g hR t hq)).contMDiffAt.comp (t, q)
        (h2.prodMk (contMDiff_snd.comp contMDiff_snd (t, q)))
    · filter_upwards [((levelDomain g).isOpen.preimage continuous_snd).mem_nhds
        (show (t, q).2 ∈ levelDomain g from hq)] with u hu
      exact flow_level g u.1 hu
  · refine Manifold.contMDiffAt_of_eventually_comp_eq (x := (t, ((0 : ℂ), w)))
      (b := fun u : ℝ × (ℂ × ℂ) => handle g i (boxFlow u.1 u.2))
      (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap
        (isLocalDiffeomorph_handle g i _)) ?_ ?_
    · exact (isLocalDiffeomorph_handle g i _).contMDiffAt.comp (t, ((0 : ℂ), w))
        ((contDiff_boxFlow.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)) _)
    · filter_upwards [(isOpen_lt (f := fun u : ℝ × (ℂ × ℂ) => ‖u.2.1‖ * ‖u.2.2‖) (by fun_prop)
        (continuous_const (y := (8 : ℝ)))).mem_nhds (by simp)] with u hu
      exact flow_handle g hR u.1 i (le_of_lt hu)

/-- The flow is that of its velocity. -/
theorem isFlowOf_flow (hR : IsCoreDistance τ R) :
    IsFlowOf (n := 4) (flow g R) (velocity (n := 4) (flow g R)) :=
  isFlowOf_velocity (contMDiff_flow g hR) (flow_zero g) (flow_add g hR)

/-- The height along an orbit. -/
theorem exists_height_flow (hR : IsCoreDistance τ R) (x : Carrier g) :
    ∃ r, 0 ≤ r ∧ ∀ t, height g (flow g R t x) = saddleHeight t (height g x) r := by
  obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g x
  · refine ⟨R q.2, hR.nonneg _, fun t => ?_⟩
    rw [flow_level g t hq, height_level g (saddleHeight_mem g hR t hq), height_level g hq]
  · refine ⟨0, le_rfl, fun t => ?_⟩
    have h := saddleHeight_sq t 0 ‖w‖
    rw [flow_cocore, height_handle, height_handle]
    simpa [norm_smul] using h.symm

/-- The levels of height other than zero are crossed upwards. -/
theorem isFlowCut_height (hR : IsCoreDistance τ R) {c : ℝ} (hc : c ≠ 0) :
    Canon.IsFlowCut (n := 4) (velocity (n := 4) (flow g R)) fun x => height g x - c where
  contMDiff := (contMDiff_height g).sub contMDiff_const
  pos x hx := by
    obtain ⟨r, hr, h⟩ := exists_height_flow g hR x
    rw [(isFlowOf_flow g hR).differential_eq_of_hasDerivAt
      ((contMDiff_height g).sub contMDiff_const) (((hasDerivAt_saddleHeight 0 (height g x) hr
        ).sub_const c).congr_of_eventuallyEq (.of_forall fun t => congrArg (· - c) (h t))),
      saddleHeight_zero, sub_eq_zero.1 hx]
    positivity

/-- The level of height `-1`, a copy of the manifold. -/
def lowSection (x : N.carrier) : Carrier g := level g (-1, x)

/-- The level of height `1`, a copy of the surgered manifold. -/
def highSection (y : N'.carrier) : Carrier g := topPoint g (1, y)

omit [Nonempty N.carrier] in
/-- The slices of a local diffeomorphism are immersions. -/
theorem injective_mfderiv_slice {Y M : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {f : ℝ × Y → M} {c : ℝ} {y : Y}
    (hf : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ f (c, y)) :
    Injective (mfderiv (𝓡 3) (𝓡 4) (fun y => f (c, y)) y) := by
  have h : HasMFDerivAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y : Y => (c, y)) y
      ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) :=
    (hasMFDerivAt_const c y).prodMk (hasMFDerivAt_id y)
  have hd := (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp y h
  rw [show (fun y => f (c, y)) = f ∘ fun y => (c, y) from rfl, hd.mfderiv]
  exact ((hf.mfderivToContinuousLinearEquiv (by simp)).injective).comp fun a b hab =>
    (Prod.mk.inj hab).2

/-- The level of height `-1` is a section. -/
theorem isLevelSection_low (hR : IsCoreDistance τ R) : HandleCalculus.IsLevelSection (n := 4)
    (m := 3) (velocity (n := 4) (flow g R)) (fun x => height g x - -1) (lowSection g) := by
  have hmem : ∀ x : N.carrier, ((-1 : ℝ), x) ∈ levelDomain g := fun _ => .inl neg_one_lt_zero
  refine ⟨isFlowCut_height g hR (by norm_num), fun x => ?_, fun x y h => ?_, fun x => ?_, ?_⟩
  · exact (isLocalDiffeomorphAt_level g (hmem x)).contMDiffAt.comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  · exact congrArg Prod.snd (injOn_level g (hmem x) (hmem y) h)
  · exact injective_mfderiv_slice (isLocalDiffeomorphAt_level g (hmem x))
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact sub_eq_zero.2 (height_level g (hmem y))
    · intro hx
      have hx' : height g x = -1 := sub_eq_zero.1 hx
      obtain ⟨y, hy⟩ := exists_level_of_height_neg g (x := x) (by rw [hx']; exact neg_one_lt_zero)
      exact ⟨y, by rw [lowSection, ← hx', hy]⟩

/-- The level of height `1` is a section. -/
theorem isLevelSection_high (hR : IsCoreDistance τ R) : HandleCalculus.IsLevelSection (n := 4)
    (m := 3) (velocity (n := 4) (flow g R)) (fun x => height g x - 1) (highSection g) := by
  refine ⟨isFlowCut_height g hR one_ne_zero, fun y => ?_, fun y z h => ?_, fun y => ?_, ?_⟩
  · exact (isLocalDiffeomorphAt_topPoint g (q := (1, y)) one_pos).contMDiffAt.comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)
  · exact congrArg Prod.snd (injOn_topPoint g (show (0 : ℝ) < 1 from one_pos)
      (show (0 : ℝ) < 1 from one_pos) h)
  · exact injective_mfderiv_slice (isLocalDiffeomorphAt_topPoint g (q := (1, y)) one_pos)
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact sub_eq_zero.2 (height_topPoint g (q := (1, y)) one_pos)
    · intro hx
      have hx' : height g x = 1 := sub_eq_zero.1 hx
      obtain ⟨y, hy⟩ := exists_topPoint g (x := x) (by rw [hx']; exact one_pos)
      exact ⟨y, by rw [highSection, ← hx', hy]⟩

/-- The orbits of the low section lie over the points of the manifold. -/
theorem orbitPoint_low (t : ℝ) (x : N.carrier) :
    orbitPoint (flow g R) (lowSection g) (t, x) = level g (saddleHeight t (-1) (R x), x) :=
  flow_level g t (q := (-1, x)) (.inl neg_one_lt_zero)

/-- Off the new cores the orbits of the high section do so too. -/
theorem orbitPoint_high (t : ℝ) {x : N.carrier} (hx : x ∉ ⋃ i, coreCircle (τ i)) :
    orbitPoint (flow g R) (highSection g) (t, ψ x) = level g (saddleHeight t 1 (R x), x) := by
  refine Eq.trans ?_ (flow_level g t (q := (1, x)) (.inr hx))
  exact congrArg (flow g R t) (topPoint_image g 1 hx)

omit [Nonempty N.carrier] in
/-- The height reached from a height other than zero is smooth in the time and the point. -/
theorem contMDiff_saddleHeight (hR : IsCoreDistance τ R) {c : ℝ} (hc : c ≠ 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun u : ℝ × N.carrier => saddleHeight u.1 c (R u.2) := fun u => by
  have hr := hR.nonneg u.2
  exact (contDiffAt_saddleHeight (q := (u.1, c, R u.2)) (by positivity)).contMDiffAt.comp u
    ((contMDiff_fst.prodMk_space (contMDiff_const.prodMk_space
      (hR.contMDiff.comp contMDiff_snd))) u)

omit [Nonempty N.carrier] in
/-- Moving the heights along the orbits preserves orientation at the time zero. -/
theorem preservesAt_saddleHeight (hR : IsCoreDistance τ R) {c : ℝ} (hc : c ≠ 0) (x : N.carrier) :
    (Manifold.lineOrientation.prod N.orientation).PreservesAt
      (Manifold.lineOrientation.prod N.orientation)
      (fun u : ℝ × N.carrier => (saddleHeight u.1 c (R u.2), u.2)) (0, x) := by
  have hr := hR.nonneg x
  have hpos : 0 < 2 * √(c ^ 2 + 4 * R x) := by positivity
  have hd := hasDerivAt_saddleHeight 0 c hr
  rw [saddleHeight_zero] at hd
  have hd' : HasDerivAt (fun t : ℝ => 2 * √(c ^ 2 + 4 * R x) * t + c)
      (2 * √(c ^ 2 + 4 * R x)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * √(c ^ 2 + 4 * R x))).add_const c
  have hl := (contMDiff_saddleHeight hR hc).mdifferentiable (by simp) (0, x)
  refine Manifold3.EightResolution.preservesAt_congr_of_mfderiv_eq
    ((Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd' hpos _).prodMap
      (Manifold.Orientation.preservesAt_id N.orientation x) hd'.differentiableAt.mdifferentiableAt
      mdifferentiableAt_id) (by simp [saddleHeight_zero]) fun v => ?_
  have hz : (fun y : N.carrier => saddleHeight 0 c (R y)) = fun _ => c :=
    funext fun y => saddleHeight_zero c _
  have h1 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ)
      (fun u : ℝ × N.carrier => saddleHeight u.1 c (R u.2)) (0, x) v =
        2 * √(c ^ 2 + 4 * R x) * v.1 := by
    refine (mfderiv_prod_eq_add_apply hl).trans ?_
    rw [Manifold.mfderiv_eq_smul_id_of_hasDerivAt hd, hz, mfderiv_const]
    exact add_zero _
  rw [(hl.hasMFDerivAt.prodMk (hasMFDerivAt_snd _)).mfderiv, mfderiv_prodMap
    hd'.differentiableAt.mdifferentiableAt mdifferentiableAt_id,
    Manifold.mfderiv_eq_smul_id_of_hasDerivAt hd', mfderiv_id]
  exact Prod.ext h1 rfl

/-- The levels, moved along the orbits, are oriented by the line first. -/
theorem preservesAt_level_saddleHeight (hR : IsCoreDistance τ R) {c : ℝ} (hc : c ≠ 0)
    {x : N.carrier} (hx : (c, x) ∈ levelDomain g) :
    (Manifold.lineOrientation.prod N.orientation).PreservesAt (orientation g)
      (fun u : ℝ × N.carrier => level g (saddleHeight u.1 c (R u.2), u.2)) (0, x) := by
  have hq : (saddleHeight 0 c (R x), x) ∈ levelDomain g := saddleHeight_mem g hR 0 hx
  exact Manifold.Orientation.PreservesAt.comp (g := level g) (preservesAt_level g hq)
    (preservesAt_saddleHeight hR hc x)
    ((isLocalDiffeomorphAt_level g hq).contMDiffAt.mdifferentiableAt (by simp))
    (((contMDiff_saddleHeight hR hc).prodMk contMDiff_snd).mdifferentiable (by simp) _)

/-- The orbits of the low section preserve orientation. -/
theorem preserves_low (hR : IsCoreDistance τ R) :
    (Manifold.lineOrientation.prod N.orientation).Preserves (orientation g)
      (orbitPoint (flow g R) (lowSection g)) :=
  (isLevelSection_low g hR).preserves_orbitMap (isFlowOf_flow g hR) rfl fun x =>
    (preservesAt_level_saddleHeight g hR (neg_ne_zero.2 one_ne_zero)
      (.inl neg_one_lt_zero : (-1, x) ∈ levelDomain g)).congr_of_eventuallyEq
        (.of_forall fun u => (orbitPoint_low g u.1 u.2).symm)

/-- The orbits of the high section preserve orientation. -/
theorem preserves_high (hR : IsCoreDistance τ R) :
    (Manifold.lineOrientation.prod N'.orientation).Preserves (orientation g)
      (orbitPoint (flow g R) (highSection g)) := by
  have hl := (isLevelSection_high g hR).isLocalDiffeomorph_orbitMap (isFlowOf_flow g hR) rfl
  refine (isLevelSection_high g hR).preserves_orbitMap (isFlowOf_flow g hR) rfl fun y => ?_
  have key : ∀ x, x ∉ (⋃ i, coreCircle (τ i)) →
      (Manifold.lineOrientation.prod N'.orientation).PreservesAt (orientation g)
        (orbitPoint (flow g R) (highSection g)) (0, ψ x) := fun x hx => by
    have hd := (isLocalDiffeomorphAt_surgeryMap g hx).contMDiffAt.mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id ψ) (w := (0, x))
      ((Manifold.Orientation.preservesAt_id _ 0).prodMap (preservesAt_surgeryMap g hx)
        mdifferentiableAt_id hd)
      ((preservesAt_level_saddleHeight g hR one_ne_zero (.inr hx)).congr_of_eventuallyEq ?_)
      ((hl (0, ψ x)).contMDiffAt.mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap hd)
    filter_upwards [((isClosed_cores g).isOpen_compl.preimage continuous_snd).mem_nhds
      (show ((0 : ℝ), x).2 ∉ ⋃ i, coreCircle (τ i) from hx)] with u hu
    exact (orbitPoint_high g u.1 hu).symm
  obtain ⟨x, hx, rfl⟩ | ⟨i, z, rfl⟩ := exists_image_or_core g y
  · exact key x hx
  · refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) (hl _) (mem_closure_of_tendsto
        (f := fun s : ℝ => ((0 : ℝ), σ i (z, (s : ℂ)))) (b := 𝓝[>] (0 : ℝ)) ?_ ?_)
    · exact (Continuous.tendsto' (continuous_const.prodMk
        ((g.newTube_isOpenEmbedding i).continuous.comp
          (continuous_const.prodMk Complex.continuous_ofReal))) 0 (0, σ i (z, 0))
          (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s)
      have hp : ((z, (s : ℂ)) : Circle × ℂ).2 ≠ 0 := by simp [hs.ne']
      have hx : (exchangeCircles (z, (s : ℂ))).2 ≠ 0 :=
        mul_ne_zero (by simpa using hp) (Circle.coe_ne_zero _)
      have he : ψ (τ i (exchangeCircles (z, (s : ℂ)))) = σ i (z, (s : ℂ)) :=
        (g.gluing i _ _ hx).trans (congrArg (σ i) (Canon.exchangeCircles_exchangeCircles hp))
      show (Manifold.lineOrientation.prod N'.orientation).PreservesAt (orientation g)
        (orbitPoint (flow g R) (highSection g)) (0, σ i (z, (s : ℂ)))
      exact he ▸ key _ (tube_notMem_cores g i hx)

/-- The orbits of the low section fill the complement of the cocores. -/
theorem mem_range_low_iff (hR : IsCoreDistance τ R) {x : Carrier g} :
    x ∈ range (orbitPoint (flow g R) (lowSection g)) ↔ ∀ i w, x ≠ handle g i (0, w) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨⟨t, y⟩, rfl⟩ i w h
    rw [orbitPoint_low, level_eq_handle_iff g
      (saddleHeight_mem g hR t (q := (-1, y)) (.inl neg_one_lt_zero))] at h
    exact h.1 rfl
  · obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g x
    · obtain ⟨t, ht⟩ : ∃ t, saddleHeight t (-1) (R q.2) = q.1 := by
        by_cases hc : q.2 ∈ ⋃ i, coreCircle (τ i)
        · have hT : q.1 < 0 := hq.resolve_right (not_not.2 hc)
          refine ⟨-Real.log (-q.1) / 2, ?_⟩
          rw [hR.eq_zero hc, saddleHeight_core _ neg_one_lt_zero, mul_div_cancel₀ _
            (two_ne_zero' ℝ), neg_neg, Real.exp_log (by linarith)]
          ring
        · exact exists_saddleHeight_eq _ _ (hR.pos _ hc)
      exact ⟨(t, q.2), by rw [orbitPoint_low, ht]⟩
    · exact absurd rfl (h i w)

/-- The orbits of the high section fill the complement of the core discs. -/
theorem mem_range_high_iff (hR : IsCoreDistance τ R) {x : Carrier g} :
    x ∈ range (orbitPoint (flow g R) (highSection g)) ↔ ∀ i v, x ≠ handle g i (v, 0) := by
  have hc : range (orbitPoint (flow g R) (highSection g)) = _ :=
    (isLevelSection_high g hR).range_orbitMap (isFlowOf_flow g hR)
  rw [hc]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨t, ht⟩ i v rfl
    have ht' : height g (flow g R t (handle g i (v, 0))) = 1 := sub_eq_zero.1 ht
    rw [flow_handle g hR t i (by simp), height_handle] at ht'
    simp only [boxFlow_apply, smul_zero, norm_zero] at ht'
    nlinarith [sq_nonneg ‖Real.exp (-t) • v‖]
  · obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g x
    · by_cases hc : q.2 ∈ ⋃ i, coreCircle (τ i)
      · have hT : q.1 < 0 := hq.resolve_right (not_not.2 hc)
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
        have hs : 0 < √(-q.1) := Real.sqrt_pos.2 (neg_pos.2 hT)
        have hk : handleTube ((√(-q.1) : ℂ) * z, 0) = ((z, 0), q.1) :=
          Prod.ext (Prod.ext (circleDir_mul hs z) (mul_zero _)) (by
            simp [handleTube, Circle.norm_coe, sq_abs, Real.sq_sqrt (neg_pos.2 hT).le])
        refine absurd ((level_eq_handle_iff g hq).2 ⟨?_, ?_⟩) (h i (√(-q.1) * z))
        · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') (Circle.coe_ne_zero z)
        · rw [hk]
          exact Prod.ext rfl hz.symm
      · obtain ⟨t, ht⟩ := exists_saddleHeight_eq q.1 1 (hR.pos _ hc)
        refine ⟨t, sub_eq_zero.2 ?_⟩
        rw [flow_level g t hq, height_level g (saddleHeight_mem g hR t hq), ht]
    · have hw : 0 < ‖w‖ := norm_pos_iff.2 fun hw => h i 0 (by rw [hw])
      refine ⟨-Real.log ‖w‖, sub_eq_zero.2 ?_⟩
      rw [flow_cocore, height_handle]
      simp [Real.exp_neg, Real.exp_log hw, hw.ne']

/-- On the orbits of a section the height grows with the time. -/
theorem section_pos_iff {n m : ℕ} {M Y : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] {X : M → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → M → M} {h : M → ℝ} {j : Y → M} (hj : HandleCalculus.IsLevelSection (m := m) X h j)
    (hφ : IsFlowOf φ X) (t : ℝ) (y : Y) :
    (0 < h (orbitPoint φ j (t, y)) ↔ 0 < t) ∧ (h (orbitPoint φ j (t, y)) < 0 ↔ t < 0) := by
  have h0 : h (φ 0 (j y)) = 0 := (hφ.map_zero (j y)).symm ▸ hj.apply_eq y
  have hp : 0 < t → 0 < h (φ t (j y)) := hj.isFlowCut.pos_of_lt hφ h0.ge
  have hn : t < 0 → h (φ t (j y)) < 0 := fun ht => not_le.1 fun hle =>
    (hj.isFlowCut.pos_of_lt hφ hle ht).ne' h0
  have hz : t = 0 → h (φ t (j y)) = 0 := fun ht => ht ▸ h0
  constructor
  · refine ⟨fun ht => ?_, hp⟩
    rcases lt_trichotomy t 0 with h' | h' | h'
    · exact absurd ht (hn h').not_gt
    · exact absurd (hz h') ht.ne'
    · exact h'
  · refine ⟨fun ht => ?_, hn⟩
    rcases lt_trichotomy t 0 with h' | h' | h'
    · exact h'
    · exact absurd (hz h') ht.ne
    · exact absurd ht (hp h').not_gt

/-- The orbits of the low section up to a time. -/
theorem image_low_le (hR : IsCoreDistance τ R) (a : ℝ) :
    orbitPoint (flow g R) (lowSection g) '' {p | p.1 ≤ a} =
      {x | height g (flow g R (-a) x) ≤ -1} := by
  have hφ := isFlowOf_flow g hR
  have hs := section_pos_iff (isLevelSection_low g hR) hφ
  ext x
  constructor
  · rintro ⟨⟨t, y⟩, ht, rfl⟩
    have ht' : t ≤ a := ht
    have h := not_imp_not.2 (hs (-a + t) y).1.1 (by linarith)
    rw [show orbitPoint (flow g R) (lowSection g) (-a + t, y) = _ from
      hφ.map_add (-a) t (lowSection g y)] at h
    exact sub_nonpos.1 (not_lt.1 h)
  · intro hx
    have hx' : height g (flow g R (-a) x) ≤ -1 := hx
    obtain ⟨⟨t, y⟩, hty⟩ := (mem_range_low_iff g hR (x := flow g R (-a) x)).2 fun i w h => by
      rw [h, height_handle, norm_zero] at hx'
      nlinarith [sq_nonneg ‖w‖]
    have ht := not_imp_not.2 (hs t y).1.2 (by rw [hty]; linarith)
    refine ⟨(a + t, y), show a + t ≤ a by linarith, ?_⟩
    show flow g R (a + t) (lowSection g y) = x
    rw [hφ.map_add, show flow g R t (lowSection g y) = _ from hty, ← hφ.map_add, add_neg_cancel,
      hφ.map_zero]

/-- The orbits of the high section from a time on. -/
theorem image_high_ge (hR : IsCoreDistance τ R) (a : ℝ) :
    orbitPoint (flow g R) (highSection g) '' {p | a ≤ p.1} =
      {x | 1 ≤ height g (flow g R (-a) x)} := by
  have hφ := isFlowOf_flow g hR
  have hs := section_pos_iff (isLevelSection_high g hR) hφ
  ext x
  constructor
  · rintro ⟨⟨t, y⟩, ht, rfl⟩
    have ht' : a ≤ t := ht
    have h := not_imp_not.2 (hs (-a + t) y).2.1 (by linarith)
    rw [show orbitPoint (flow g R) (highSection g) (-a + t, y) = _ from
      hφ.map_add (-a) t (highSection g y)] at h
    exact sub_nonneg.1 (not_lt.1 h)
  · intro hx
    have hx' : 1 ≤ height g (flow g R (-a) x) := hx
    obtain ⟨⟨t, y⟩, hty⟩ := (mem_range_high_iff g hR (x := flow g R (-a) x)).2 fun i w h => by
      rw [h, height_handle, norm_zero] at hx'
      nlinarith [sq_nonneg ‖w‖]
    have ht := not_imp_not.2 (hs t y).2.2 (by rw [hty]; linarith)
    refine ⟨(a + t, y), show a ≤ a + t by linarith, ?_⟩
    show flow g R (a + t) (highSection g y) = x
    rw [hφ.map_add, show flow g R t (highSection g y) = _ from hty, ← hφ.map_add, add_neg_cancel,
      hφ.map_zero]

/-- What lies between two times on the orbits of the sections is compact. -/
theorem isCompact_between (hR : IsCoreDistance τ R) (a b : ℝ) :
    IsCompact (orbitPoint (flow g R) (lowSection g) '' {p | p.1 < a} ∪
      orbitPoint (flow g R) (highSection g) '' {p | b < p.1})ᶜ := by
  have hφ := isFlowOf_flow g hR
  have hlow := isLevelSection_low g hR
  have hhigh := isLevelSection_high g hR
  have hc : Continuous fun u : ℝ × Carrier g => flow g R u.1 u.2 := hφ.contMDiff.continuous
  refine ((isCompact_Icc (a := -(|a| + |b|)) (b := |a| + |b|)).prod
    (isCompact_height_Icc g (-1) 1)).image hc |>.of_isClosed_subset ?_ fun x hx => ?_
  · exact ((((hlow.isLocalDiffeomorph_orbitMap hφ rfl).isLocalHomeomorph.isOpenMap) _
      (isOpen_lt continuous_fst continuous_const)).union
      (((hhigh.isLocalDiffeomorph_orbitMap hφ rfl).isLocalHomeomorph.isOpenMap) _
        (isOpen_lt continuous_const continuous_fst))).isClosed_compl
  · have ha := neg_abs_le a
    have hb := le_abs_self b
    have ha0 := abs_nonneg a
    have hb0 := abs_nonneg b
    rcases lt_or_ge (height g x) (-1) with h | h
    · obtain ⟨⟨t, y⟩, rfl⟩ := (mem_range_low_iff g hR (x := x)).2 fun i w he => by
        rw [he, height_handle, norm_zero] at h
        nlinarith [sq_nonneg ‖w‖]
      have ht : t < 0 := (section_pos_iff hlow hφ t y).2.1 (sub_neg.2 h)
      have ht' : a ≤ t := not_lt.1 fun h' => hx (.inl ⟨_, h', rfl⟩)
      refine ⟨(t, lowSection g y), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · show -(|a| + |b|) ≤ t
        linarith
      · show t ≤ |a| + |b|
        linarith
      · show height g (lowSection g y) ∈ Icc (-1) 1
        rw [show height g (lowSection g y) = -1 from sub_eq_zero.1 (hlow.apply_eq y)]
        norm_num
    rcases lt_or_ge 1 (height g x) with h' | h'
    · obtain ⟨⟨t, y⟩, rfl⟩ := (mem_range_high_iff g hR (x := x)).2 fun i w he => by
        rw [he, height_handle, norm_zero] at h'
        nlinarith [sq_nonneg ‖w‖]
      have ht : 0 < t := (section_pos_iff hhigh hφ t y).1.1 (sub_pos.2 h')
      have ht' : t ≤ b := not_lt.1 fun h' => hx (.inr ⟨_, h', rfl⟩)
      refine ⟨(t, highSection g y), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · show -(|a| + |b|) ≤ t
        linarith
      · show t ≤ |a| + |b|
        linarith
      · show height g (highSection g y) ∈ Icc (-1) 1
        rw [show height g (highSection g y) = 1 from sub_eq_zero.1 (hhigh.apply_eq y)]
        norm_num
    · refine ⟨(0, x), ⟨⟨?_, ?_⟩, ⟨h, h'⟩⟩, hφ.map_zero x⟩
      · show -(|a| + |b|) ≤ 0
        linarith
      · show 0 ≤ |a| + |b|
        linarith

/-- The handles with the orbits of the saddle flow as their two ends. -/
def orbitCobordism (hR : IsCoreDistance τ R) : EndCobordism N N' where
  carrier := Carrier g
  orientation := orientation g
  inMap := orbitPoint (flow g R) (lowSection g)
  outMap := orbitPoint (flow g R) (highSection g)
  isLocalDiffeomorph_inMap :=
    (isLevelSection_low g hR).isLocalDiffeomorph_orbitMap (isFlowOf_flow g hR) rfl
  isLocalDiffeomorph_outMap :=
    (isLevelSection_high g hR).isLocalDiffeomorph_orbitMap (isFlowOf_flow g hR) rfl
  injective_inMap := (isLevelSection_low g hR).injective_orbitMap (isFlowOf_flow g hR)
  injective_outMap := (isLevelSection_high g hR).injective_orbitMap (isFlowOf_flow g hR)
  preserves_inMap := preserves_low g hR
  preserves_outMap := preserves_high g hR
  isClosed_image_le a := image_low_le g hR a ▸ isClosed_le ((contMDiff_height g).continuous.comp
    ((isFlowOf_flow g hR).contMDiff_time (-a)).continuous) continuous_const
  isClosed_image_ge a := image_high_ge g hR a ▸ isClosed_le continuous_const
    ((contMDiff_height g).continuous.comp ((isFlowOf_flow g hR).contMDiff_time (-a)).continuous)
  exists_disjoint := ⟨0, disjoint_left.2 fun x ⟨⟨t, y⟩, ht, he⟩ ⟨⟨s, z⟩, hs, he'⟩ => by
    have h₁ := (section_pos_iff (isLevelSection_low g hR) (isFlowOf_flow g hR) t y).2.2
      (by simpa using ht)
    have h₂ := (section_pos_iff (isLevelSection_high g hR) (isFlowOf_flow g hR) s z).1.2 hs
    rw [he] at h₁
    rw [he'] at h₂
    linarith⟩
  isCompact_compl := isCompact_between g hR

end Published3.Links.HandleFlow
