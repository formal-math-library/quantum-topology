/-
The surfaces over the lines of a page.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageHeights
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The surfaces over the lines of a page

The spun domain of a page is filled by the curves over the lines of the page: on the surface
`v₀ = S * spread` over the line `l` there is one point at every height `y`.  This parametrisation is
an immersion away from the slits and the boundary.  The direction of the curves, multiplied by the
last coordinate, is continuous up to the slits and to the boundary, where it is normal to the
surface on which the last coordinate is zero.

## Main definitions

* `FurtherProofs.KuperbergHennings.PageLines.spunPoint`: the parametrisation by `((l, S), y)`.
* `FurtherProofs.KuperbergHennings.PageLines.OnLine`: the set of parameters.
* `FurtherProofs.KuperbergHennings.PageLines.lineVec`: the direction.

## Main results

* `OnLine.fderiv_spunPoint_eq_zero`: the parametrisation is an immersion.
* `OnLine.continuousAt_lineVec`, `OnLine.lineVec_of_depthSq_eq_zero`: the direction.
-/

open Set Filter Manifold.SpunDomain
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergHennings

namespace PageLines

variable {f : Plane → ℝ} {slit base top : Set Plane} (L : PageLines f slit base top)

/-- The square of the last coordinate on the surface `v₀ = S * spread` over the line `l`, at the
height `y`, as a function of `((l, S), y)`. -/
def depthSq (q : (ℝ × ℝ) × ℝ) : ℝ :=
  -f !₂[L.pos (q.1.1, q.2), q.2] - (q.1.2 * L.spread (q.1.1, q.2)) ^ 2

/-- The point of the spun domain at the height `y` on the surface `v₀ = S * spread` over the line
`l`. -/
def spunPoint (q : (ℝ × ℝ) × ℝ) : Ambient :=
  (!₂[L.pos (q.1.1, q.2), q.2], !₂[q.1.2 * L.spread (q.1.1, q.2), √(L.depthSq q)])

/-- The last coordinate times the velocity of the curve `y ↦ spunPoint ((l, S), y)`. -/
def lineVec (q : (ℝ × ℝ) × ℝ) : Ambient :=
  (!₂[√(L.depthSq q) * fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => L.pos (p.1.1, p.2)) q (0, 1),
      √(L.depthSq q)],
    !₂[√(L.depthSq q) *
        (q.1.2 * fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => L.spread (p.1.1, p.2)) q (0, 1)),
      fderiv ℝ L.depthSq q (0, 1) / 2])

/-- The height `y` is on the line `l` or at its end. -/
structure OnLine (q : (ℝ × ℝ) × ℝ) : Prop where
  /-- The height is below the highest point. -/
  lt : q.2 < 1
  /-- The line is before the slit or at the slit. -/
  gap : 0 ≤ L.gap (q.1.1, q.2)
  /-- The surface is in the spun domain. -/
  rise : q.1.2 ^ 2 ≤ L.rise (q.1.1, q.2)

variable {L}

/-- The points are in the spun domain. -/
theorem spinFun_spunPoint {q : (ℝ × ℝ) × ℝ} (hq : 0 ≤ L.depthSq q) :
    spinFun f (L.spunPoint q) = 0 := by
  rw [spinFun, spunPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.sq_sqrt hq, mul_pow]
  rw [depthSq]
  ring

namespace OnLine

variable {q : (ℝ × ℝ) × ℝ}

/-- The spread is positive. -/
theorem spread_pos (H : L.OnLine q) : 0 < L.spread (q.1.1, q.2) :=
  L.spread_pos _ H.lt

/-- The points of the line are in the page. -/
theorem apply_nonpos (H : L.OnLine q) : f !₂[L.pos (q.1.1, q.2), q.2] ≤ 0 :=
  PageLines.apply_nonpos (q := (q.1.1, q.2)) H.lt H.rise

/-- The square of the last coordinate in terms of the rise. -/
theorem depthSq_eq (H : L.OnLine q) :
    L.depthSq q = L.spread (q.1.1, q.2) ^ 2 * (L.rise (q.1.1, q.2) - q.1.2 ^ 2) := by
  have := H.spread_pos.ne'
  rw [depthSq, PageLines.rise]
  field_simp

/-- The square of the last coordinate is at least zero. -/
theorem depthSq_nonneg (H : L.OnLine q) : 0 ≤ L.depthSq q := by
  rw [H.depthSq_eq]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 H.rise)

/-- The last coordinate is positive where the rise is greater than `S²`. -/
theorem depthSq_pos_iff (H : L.OnLine q) :
    0 < L.depthSq q ↔ q.1.2 ^ 2 < L.rise (q.1.1, q.2) := by
  rw [H.depthSq_eq, mul_pos_iff_of_pos_left (pow_pos H.spread_pos 2), sub_pos]

variable (h : IsDefining f)

include h in
/-- The parametrisation is continuous. -/
theorem continuousAt_spunPoint (H : L.OnLine q) : ContinuousAt L.spunPoint q := by
  have h0 : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2) := by fun_prop
  have h1 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => L.pos (p.1.1, p.2)) q :=
    ContinuousAt.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) (g := L.pos)
      (L.continuousAt_pos _ H.lt H.gap) h0.continuousAt
  have h2 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => L.spread (p.1.1, p.2)) q :=
    ContinuousAt.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) (g := L.spread)
      (L.continuousAt_spread _ H.lt H.gap) h0.continuousAt
  have h3 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => (!₂[L.pos (p.1.1, p.2), p.2] : Plane)) q := by
    fun_prop
  have h4 : ContinuousAt L.depthSq q :=
    (ContinuousAt.comp (g := f) h.contDiff.continuous.continuousAt h3).neg.sub (by fun_prop)
  unfold spunPoint
  fun_prop

section Smooth

variable (hb : !₂[L.pos (q.1.1, q.2), q.2] ∉ base)

include hb

/-- The position is smooth away from the base points. -/
theorem contDiffAt_pos (H : L.OnLine q) :
    ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => L.pos (p.1.1, p.2)) q :=
  ContDiffAt.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) (g := L.pos) q
    (L.contDiffAt_pos _ H.lt H.gap H.apply_nonpos hb) (by fun_prop)

/-- The spread is smooth away from the base points. -/
theorem contDiffAt_spread (H : L.OnLine q) :
    ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => L.spread (p.1.1, p.2)) q :=
  ContDiffAt.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) (g := L.spread) q
    (L.contDiffAt_spread _ H.lt H.gap H.apply_nonpos hb) (by fun_prop)

include h in
/-- The square of the last coordinate is smooth away from the base points. -/
theorem contDiffAt_depthSq (H : L.OnLine q) : ContDiffAt ℝ ∞ L.depthSq q := by
  have h1 := H.contDiffAt_pos hb
  have h2 := H.contDiffAt_spread hb
  have h3 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (!₂[L.pos (p.1.1, p.2), p.2] : Plane)) q :=
    contDiffAt_euclidean.2 fun i => by
      fin_cases i
      · exact h1
      · exact contDiffAt_snd
  exact (ContDiffAt.comp (g := f) q h.contDiff.contDiffAt h3).neg.sub (by fun_prop)

include h in
/-- **The direction of the curves is continuous** up to the slits and the boundary. -/
theorem continuousAt_lineVec (H : L.OnLine q) : ContinuousAt L.lineVec q := by
  have h1 := (H.contDiffAt_depthSq h hb).continuousAt
  have h2 := ((H.contDiffAt_pos hb).fderiv_right (m := 0) (by simp)).continuousAt
  have h3 := ((H.contDiffAt_spread hb).fderiv_right (m := 0) (by simp)).continuousAt
  have h4 := ((H.contDiffAt_depthSq h hb).fderiv_right (m := 0) (by simp)).continuousAt
  unfold lineVec
  fun_prop

end Smooth

/-- Where the last coordinate is positive, the function `f` is negative. -/
theorem notMem_base (H : L.OnLine q) (hq : 0 < L.depthSq q) :
    !₂[L.pos (q.1.1, q.2), q.2] ∉ base :=
  PageLines.notMem_base (apply_neg (q := (q.1.1, q.2)) H.lt (H.depthSq_pos_iff.1 hq))

include h in
/-- The parametrisation is smooth where the last coordinate is positive. -/
theorem contDiffAt_spunPoint (H : L.OnLine q) (hq : 0 < L.depthSq q) :
    ContDiffAt ℝ ∞ L.spunPoint q := by
  have hb := H.notMem_base hq
  refine ContDiffAt.prodMk (contDiffAt_euclidean.2 fun i => ?_) (contDiffAt_euclidean.2 fun i => ?_)
  · fin_cases i
    · exact H.contDiffAt_pos hb
    · exact contDiffAt_snd
  · fin_cases i
    · exact contDiffAt_fst.snd.mul (H.contDiffAt_spread hb)
    · exact (H.contDiffAt_depthSq h hb).sqrt hq.ne'

include h in
/-- The differential of the parametrisation. -/
theorem fderiv_spunPoint (H : L.OnLine q) (hq : 0 < L.depthSq q) (w : (ℝ × ℝ) × ℝ) :
    fderiv ℝ L.spunPoint q w =
      (!₂[fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => L.pos (p.1.1, p.2)) q w, w.2],
        !₂[q.1.2 * fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => L.spread (p.1.1, p.2)) q w +
            w.1.2 * L.spread (q.1.1, q.2),
          fderiv ℝ L.depthSq q w / (2 * √(L.depthSq q))]) := by
  have hb := H.notMem_base hq
  have hd := ((H.contDiffAt_spunPoint h hq).differentiableAt (by simp)).hasFDerivAt
  have h1 : ∀ (l : Ambient →L[ℝ] ℝ), fderiv ℝ (fun p => l (L.spunPoint p)) q w =
      l (fderiv ℝ L.spunPoint q w) := fun l => by
    have h2 : HasFDerivAt (fun p => l (L.spunPoint p)) (l.comp (fderiv ℝ L.spunPoint q)) q :=
      l.hasFDerivAt.comp q hd
    rw [h2.fderiv]
    rfl
  have h3 : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => p.1.2) _ q :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt
  have h4 := h3.mul ((H.contDiffAt_spread hb).differentiableAt (by simp)).hasFDerivAt
  have h5 := ((H.contDiffAt_depthSq h hb).differentiableAt (by simp)).hasFDerivAt.sqrt hq.ne'
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
  · refine (h1 ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ Plane Plane))).symm.trans ?_
    fin_cases i
    · rfl
    · exact congrArg (fun l : (ℝ × ℝ) × ℝ →L[ℝ] ℝ => l w) (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fderiv
  · refine (h1 ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ Plane Plane))).symm.trans ?_
    fin_cases i
    · refine (congrArg (fun l : (ℝ × ℝ) × ℝ →L[ℝ] ℝ => l w) h4.fderiv).trans ?_
      simp
      ring
    · refine (congrArg (fun l : (ℝ × ℝ) × ℝ →L[ℝ] ℝ => l w) h5.fderiv).trans ?_
      simp
      ring

include h in
/-- The direction of the curve over the line. -/
theorem sqrt_smul_fderiv_spunPoint (H : L.OnLine q) (hq : 0 < L.depthSq q) :
    √(L.depthSq q) • fderiv ℝ L.spunPoint q (0, 1) = L.lineVec q := by
  have h1 := (Real.sqrt_pos.2 hq).ne'
  rw [H.fderiv_spunPoint h hq, lineVec]
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp
  field_simp

include h in
/-- The parametrisation is an immersion. -/
theorem fderiv_spunPoint_eq_zero (H : L.OnLine q) (hq : 0 < L.depthSq q) {w : (ℝ × ℝ) × ℝ}
    (hw : fderiv ℝ L.spunPoint q w = 0) : w = 0 := by
  have hb := H.notMem_base hq
  rw [H.fderiv_spunPoint h hq] at hw
  have e : ∀ g : ℝ × ℝ → ℝ, DifferentiableAt ℝ g (q.1.1, q.2) →
      fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => g (p.1.1, p.2)) q w = fderiv ℝ g (q.1.1, q.2) (w.1.1, w.2) :=
    fun g hg => by
      have h1 : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) _ q :=
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)).hasFDerivAt
      have h2 : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => g (p.1.1, p.2)) _ q :=
        HasFDerivAt.comp (g := g) q hg.hasFDerivAt h1
      rw [h2.fderiv]
      rfl
  have hp := L.contDiffAt_pos _ H.lt H.gap H.apply_nonpos hb
  have hs := L.contDiffAt_spread _ H.lt H.gap H.apply_nonpos hb
  rw [e _ (hp.differentiableAt (by simp)), e _ (hs.differentiableAt (by simp))] at hw
  have h2 : w.2 = 0 := congrArg (fun p : Ambient => p.1 1) hw
  have h1 : fderiv ℝ L.pos (q.1.1, q.2) (w.1.1, w.2) = 0 := congrArg (fun p : Ambient => p.1 0) hw
  have h3 : q.1.2 * fderiv ℝ L.spread (q.1.1, q.2) (w.1.1, w.2) +
      w.1.2 * L.spread (q.1.1, q.2) = 0 := congrArg (fun p : Ambient => p.2 0) hw
  have h4 : w.1.1 = 0 := by
    have h5 : (w.1.1, w.2) = w.1.1 • ((1 : ℝ), (0 : ℝ)) := by simp [h2]
    rw [h5, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right (L.fderiv_pos_pos _ H.lt H.gap H.apply_nonpos hb).ne'
  rw [h4, h2, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, mul_zero, zero_add] at h3
  exact Prod.ext (Prod.ext h4 ((mul_eq_zero.1 h3).resolve_right H.spread_pos.ne')) h2

section Slope

variable (hb : !₂[L.pos (q.1.1, q.2), q.2] ∉ base)

include h hb

/-- The derivatives along the line of the square of the last coordinate and of the rise. -/
theorem fderiv_depthSq (H : L.OnLine q) : ∃ b,
    fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => L.spread (p.1.1, p.2)) q (0, 1) = b ∧
    fderiv ℝ L.depthSq q (0, 1) =
      -fderiv ℝ (fun p : ℝ × ℝ => f !₂[L.pos p, p.2]) (q.1.1, q.2) (0, 1) -
        2 * (q.1.2 * L.spread (q.1.1, q.2)) * (q.1.2 * b) ∧
    0 < -fderiv ℝ (fun p : ℝ × ℝ => f !₂[L.pos p, p.2]) (q.1.1, q.2) (0, 1) *
      L.spread (q.1.1, q.2) + 2 * f !₂[L.pos (q.1.1, q.2), q.2] * b := by
  have hs := H.spread_pos
  have h0 : HasDerivAt (fun t => (q.1.1, t)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1.1).prodMk (hasDerivAt_id q.2)
  have h0' : HasDerivAt (fun t => (q.1, t)) ((0 : ℝ × ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => (!₂[L.pos p, p.2] : Plane)) (q.1.1, q.2) :=
    differentiableAt_euclidean.2 fun i => by
      fin_cases i
      · exact (L.contDiffAt_pos _ H.lt H.gap H.apply_nonpos hb).differentiableAt (by simp)
      · exact differentiableAt_snd
  have h2 : HasDerivAt (fun t => f !₂[L.pos (q.1.1, t), t]) _ q.2 :=
    ((DifferentiableAt.comp (g := f) _ (h.contDiff.differentiable (by simp) _)
      h1).hasFDerivAt).comp_hasDerivAt q.2 h0
  have h3 := ((L.contDiffAt_spread _ H.lt H.gap H.apply_nonpos hb).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt q.2 h0
  have h4 := ((H.contDiffAt_spread hb).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    q.2 h0'
  have h5 := ((H.contDiffAt_depthSq h hb).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    q.2 h0'
  have h6 := ((contDiffAt_rise h (q := (q.1.1, q.2)) H.lt H.gap H.apply_nonpos hb).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt q.2 h0
  have h7 := L.fderiv_rise_pos _ H.lt H.gap H.apply_nonpos hb
  refine ⟨_, h4.unique h3, h5.unique ((h2.neg.sub ((h3.const_mul q.1.2).pow 2)).congr_deriv ?_), ?_⟩
  · simp
    rfl
  · have h8 := h6.unique (h2.neg.div (h3.pow 2) (pow_pos hs 2).ne')
    have h9 := (div_pos_iff_of_pos_right (pow_pos (pow_pos hs 2) 2)).1 (h8 ▸ h7)
    simp at h9
    refine (mul_pos_iff_of_pos_right hs).1 ((sub_pos.2 h9).trans_eq ?_)
    simp only [Function.comp_def]
    ring

/-- The direction of the curve over the line does not vanish; at the boundary it is normal to the
surface. -/
theorem lineVec_of_depthSq_eq_zero (H : L.OnLine q) (hq : L.depthSq q = 0) :
    ∃ c, 0 < c ∧ L.lineVec q = (0, !₂[0, c]) := by
  obtain ⟨b, hb1, hb2, hb3⟩ := H.fderiv_depthSq h hb
  have hs := H.spread_pos
  have h1 : f !₂[L.pos (q.1.1, q.2), q.2] = -(q.1.2 * L.spread (q.1.1, q.2)) ^ 2 := by
    rw [depthSq] at hq
    linarith
  refine ⟨fderiv ℝ L.depthSq q (0, 1) / 2, half_pos ?_, ?_⟩
  · rw [hb2]
    rw [h1] at hb3
    refine (mul_pos_iff_of_pos_right hs).1 (hb3.trans_eq ?_)
    ring
  · rw [lineVec, hq, Real.sqrt_zero]
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp

/-- Above the holes the last coordinate increases along the lines. -/
theorem lineVec_nonneg_of_mem_top (H : L.OnLine q) (hq : 0 < L.depthSq q)
    (ht : !₂[L.pos (q.1.1, q.2), q.2] ∈ top) : 0 ≤ (L.lineVec q).2 1 := by
  obtain ⟨b, hb1, hb2, hb3⟩ := H.fderiv_depthSq h hb
  have hs := H.spread_pos
  have hf := apply_neg (q := (q.1.1, q.2)) H.lt (H.depthSq_pos_iff.1 hq)
  have h1 := L.fderiv_nonpos_of_mem_top _ H.lt H.gap hf ht
  refine div_nonneg ?_ zero_le_two
  rw [hb2]
  rcases le_or_gt b 0 with hb0 | hb0
  · have h2 := mul_nonneg (mul_nonneg (sq_nonneg q.1.2) hs.le) (neg_nonneg.2 hb0)
    linarith
  · have h2 := mul_pos hb0 hq
    rw [depthSq] at h2
    refine ((mul_pos_iff_of_pos_right hs).1 ?_).le
    linarith

/-- The direction of the curve over the line is tangent to the spun domain. -/
theorem fderiv_spinFun_lineVec (H : L.OnLine q) :
    fderiv ℝ (spinFun f) (L.spunPoint q) (L.lineVec q) = 0 := by
  rcases H.depthSq_nonneg.eq_or_lt with h0 | h0
  · obtain ⟨c, -, hc⟩ := H.lineVec_of_depthSq_eq_zero h hb h0.symm
    rw [h.fderiv_spinFun_apply, hc, spunPoint, ← h0, PiLp.inner_apply, Fin.sum_univ_two]
    simp
  · have h1 := (H.contDiffAt_depthSq h hb).continuousAt.eventually_const_lt h0
    have h2 : (fun p => spinFun f (L.spunPoint p)) =ᶠ[𝓝 q] fun _ => 0 :=
      h1.mono fun p hp => spinFun_spunPoint hp.le
    have h3 : HasFDerivAt (fun p => spinFun f (L.spunPoint p)) _ q :=
      HasFDerivAt.comp q (h.contDiff_spinFun.differentiable (by simp) _).hasFDerivAt
        ((H.contDiffAt_spunPoint h h0).differentiableAt (by simp)).hasFDerivAt
    have h4 := h3.unique ((hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq h2)
    rw [← H.sqrt_smul_fderiv_spunPoint h h0, map_smul]
    exact smul_eq_zero_of_right _ (congrArg (fun l : (ℝ × ℝ) × ℝ →L[ℝ] ℝ => l (0, 1)) h4)

end Slope

end OnLine

end PageLines

end FurtherProofs.KuperbergHennings

end
