/-
The half turn of the lanes and a symmetric triple sheet under it.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.TurnAngle
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# The half turn

The second coordinate `z` is turned by a half turn over the radii of the middle of a sheet, the
share of the half turn rising next to the outer sphere and falling where the sheet has one lane
`z = 0`.  If a triple sheet `H` is odd, this carries the sheet of `mirrorFn H` onto that of `H`
from the middle on, with its positive bases, and it turns the angle of a field by the share.

## Main definitions and results

* `Lasagna.TwistModel.turnShare`, `Lasagna.TwistModel.halfTurn`: the share and the family.
* `Lasagna.TwistModel.mirrorFn`, `Lasagna.TwistModel.flipPoint`: the mirrored sheet and the map.
* `Lasagna.TwistModel.isSupportedFamily_halfTurn`.
* `Lasagna.TwistModel.IsTriple.flip_window`, `Lasagna.TwistModel.IsTriple.code_flipField`.
-/

open scoped ContDiff Topology
open Set Filter Metric Function
open Lasagna.LevelSheet

noncomputable section

namespace Lasagna.TwistModel

/-- The share of the half turn at the parameter `u = ‖w‖²`. -/
def turnShare (u : ℝ) : ℝ := rise (103 / 100) (1 / 200) u * fall (11 / 5) (3 / 100) u

theorem contDiff_turnShare : ContDiff ℝ ∞ turnShare := contDiff_rise.mul contDiff_fall

theorem turnShare_mem (u : ℝ) : turnShare u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, b⟩ := rise_mem_Icc (a := 103 / 100) (w := 1 / 200) (u := u)
  obtain ⟨c, d⟩ := fall_mem_Icc (b := 11 / 5) (w := 3 / 100) (u := u)
  exact ⟨mul_nonneg a c, mul_le_one₀ b c d⟩

theorem turnShare_eq_zero {u : ℝ} (h : u ≤ 103 / 100 ∨ 11 / 5 ≤ u) : turnShare u = 0 := by
  rcases h with h | h
  · rw [turnShare, rise_eq_zero (by norm_num) h, zero_mul]
  · rw [turnShare, fall_eq_zero (by norm_num) h, mul_zero]

theorem turnShare_eq_one {u : ℝ} (h₁ : 207 / 200 ≤ u) (h₂ : u ≤ 217 / 100) : turnShare u = 1 := by
  rw [turnShare, rise_eq_one (by norm_num) (by linarith), fall_eq_one (by norm_num) (by linarith),
    mul_one]

/-- The turning of `z` over the middle radii, cut off for large `z`. -/
def halfTurn (s : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1, turnUnit (s * turnShare (‖p.1‖ ^ 2) * fall 49 13 (‖p.2‖ ^ 2)) * p.2)

theorem contDiff_halfTurn : ContDiff ℝ ∞ (uncurry halfTurn) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℂ => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℂ => q.2.2 := contDiff_snd.comp contDiff_snd
  exact h1.prodMk ((contDiff_turnUnit.comp ((contDiff_fst.mul
    (contDiff_turnShare.comp ((contDiff_norm_sq ℝ).comp h1))).mul
      (contDiff_fall.comp ((contDiff_norm_sq ℝ).comp h2)))).mul h2)

/-- **The half turn is a supported family.** -/
theorem isSupportedFamily_halfTurn :
    Manifold.IsSupportedFamily {p : ℂ × ℂ | 1 < ‖p.1‖ ∧ ‖p.1‖ < 3 / 2} halfTurn := by
  refine ⟨contDiff_halfTurn, fun p => by simp [halfTurn, turnUnit_zero],
    ⟨fun s p => halfTurn (-s) p,
      contDiff_halfTurn.comp (contDiff_fst.neg.prodMk contDiff_snd), fun s p => ?_⟩, ?_⟩
  · have key : ∀ s : ℝ, halfTurn (-s) (halfTurn s p) = p := fun s => by
      simp only [halfTurn, norm_mul, norm_turnUnit, one_mul, ← mul_assoc]
      refine Prod.ext rfl ?_
      simp only [turnUnit, ← Complex.exp_add]
      rw [show ((Real.pi * (-s * turnShare (‖p.1‖ ^ 2) * fall 49 13 (‖p.2‖ ^ 2)) : ℝ) : ℂ) *
          Complex.I + ((Real.pi * (s * turnShare (‖p.1‖ ^ 2) * fall 49 13 (‖p.2‖ ^ 2)) : ℝ) : ℂ) *
          Complex.I = 0 by push_cast; ring, Complex.exp_zero, one_mul]
    exact ⟨key s, by simpa using key (-s)⟩
  · refine ⟨{p : ℂ × ℂ | 103 / 100 ≤ ‖p.1‖ ^ 2 ∧ ‖p.1‖ ^ 2 ≤ 11 / 5 ∧ ‖p.2‖ ^ 2 ≤ 49},
      ?_, ?_, fun s p hp => ?_⟩
    · refine Metric.isCompact_of_isClosed_isBounded ?_
        ((isBounded_closedBall (x := (0 : ℂ)) (r := 2)).prod
          (isBounded_closedBall (x := (0 : ℂ)) (r := 7)) |>.subset fun p hp =>
          ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩)
      · exact (isClosed_le continuous_const (continuous_fst.norm.pow 2)).inter
          ((isClosed_le (continuous_fst.norm.pow 2) continuous_const).inter
            (isClosed_le (continuous_snd.norm.pow 2) continuous_const))
      · nlinarith [norm_nonneg p.1, hp.2.1]
      · nlinarith [norm_nonneg p.2, hp.2.2]
    · rintro p ⟨h1, h2, -⟩
      exact ⟨by nlinarith [norm_nonneg p.1], by nlinarith [norm_nonneg p.1]⟩
    · refine Prod.ext rfl ?_
      show turnUnit _ * p.2 = p.2
      by_cases h : turnShare (‖p.1‖ ^ 2) = 0
      · rw [h, mul_zero, zero_mul, turnUnit_zero, one_mul]
      · by_cases h' : fall 49 13 (‖p.2‖ ^ 2) = 0
        · rw [h', mul_zero, turnUnit_zero, one_mul]
        · exfalso
          refine hp ⟨?_, ?_, ?_⟩
          · by_contra hc
            exact h (turnShare_eq_zero (Or.inl (not_le.1 hc).le))
          · by_contra hc
            exact h (turnShare_eq_zero (Or.inr (not_le.1 hc).le))
          · by_contra hc
            exact h' (fall_eq_zero (by norm_num) (not_le.1 hc).le)

/-- Where `z` is not large the end of the family turns by the share. -/
theorem halfTurn_one_eventuallyEq {p : ℂ × ℂ} (hp : ‖p.2‖ ≤ 5) :
    halfTurn 1 =ᶠ[𝓝 p] fun y => (y.1, turnUnit (turnShare (‖y.1‖ ^ 2)) * y.2) := by
  filter_upwards [(continuous_snd.norm).continuousAt.preimage_mem_nhds
    (Iio_mem_nhds (show ‖p.2‖ < 6 by linarith))] with y hy
  have hy' : ‖y.2‖ ^ 2 ≤ 36 := by
    have : ‖y.2‖ < 6 := hy
    nlinarith [norm_nonneg y.2]
  simp only [halfTurn, one_mul, fall_eq_one (by norm_num : (0 : ℝ) < 13) (show ‖y.2‖ ^ 2 ≤ 49 - 13 by
    linarith), mul_one]

/-- Where `z = 0` or the share stands still the differential turns the second vector only. -/
theorem fderiv_halfTurn {p : ℂ × ℂ} (hp : ‖p.2‖ ≤ 5)
    (h : p.2 = 0 ∨ ∀ᶠ w in 𝓝 p.1, turnShare (‖w‖ ^ 2) = turnShare (‖p.1‖ ^ 2)) (X : ℂ × ℂ) :
    fderiv ℝ (halfTurn 1) p X = (X.1, turnUnit (turnShare (‖p.1‖ ^ 2)) * X.2) := by
  rw [(halfTurn_one_eventuallyEq hp).fderiv_eq]
  set c := fun w : ℂ => turnUnit (turnShare (‖w‖ ^ 2)) with hc
  have hcd : DifferentiableAt ℝ c p.1 :=
    ((contDiff_turnUnit.comp (contDiff_turnShare.comp (contDiff_norm_sq ℝ))).differentiable
      (by simp)) p.1
  have h1 : HasFDerivAt (fun y : ℂ × ℂ => c y.1)
      ((fderiv ℝ c p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p :=
    hcd.hasFDerivAt.comp p hasFDerivAt_fst
  have hd : HasFDerivAt (fun y : ℂ × ℂ => (y.1, c y.1 * y.2))
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod (c p.1 • ContinuousLinearMap.snd ℝ ℂ ℂ +
        p.2 • (fderiv ℝ c p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) p :=
    hasFDerivAt_fst.prodMk (h1.mul hasFDerivAt_snd)
  rw [hd.fderiv]
  have h0 : p.2 * fderiv ℝ c p.1 X.1 = 0 := by
    rcases h with h | h
    · rw [h, zero_mul]
    · have he : c =ᶠ[𝓝 p.1] fun _ => c p.1 := h.mono fun w hw => by simp only [hc, hw]
      rw [he.fderiv_eq, fderiv_fun_const]
      simp
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, h0, add_zero]
  rfl

/-- The sheet turned by half a turn of `w`. -/
def mirrorFn (H : Slice → ℝ) (q : Slice) : ℝ := H (-q.1, q.2)

theorem mirrorFn_mirrorFn (H : Slice → ℝ) : mirrorFn (mirrorFn H) = H :=
  funext fun q => by simp [mirrorFn]

/-- The mirrored sheet is a triple sheet. -/
theorem IsTriple.mirror {H : Slice → ℝ} (hH : IsTriple H) : IsTriple (mirrorFn H) where
  contDiff := hH.contDiff.comp (contDiff_fst.neg.prodMk contDiff_snd)
  low_eq q hq := hH.low_eq (-q.1, q.2) (by simpa using hq)
  high_eq q hq := hH.high_eq (-q.1, q.2) (by simpa using hq)
  regular q hq h0 := by
    set Q : Slice →L[ℝ] Slice :=
      (-ContinuousLinearMap.fst ℝ ℂ ℝ).prod (ContinuousLinearMap.snd ℝ ℂ ℝ) with hQ
    have hQq : Q q = (-q.1, q.2) := rfl
    intro h
    refine hH.regular (-q.1, q.2) (by simpa using hq) h0 (ContinuousLinearMap.ext fun v => ?_)
    have hd : HasFDerivAt (mirrorFn H) ((fderiv ℝ H (Q q)).comp Q) q :=
      ((hH.contDiff.differentiable (by simp)) (Q q)).hasFDerivAt.comp q Q.hasFDerivAt
    have h1 := DFunLike.congr_fun (hd.fderiv.symm.trans h) (Q v)
    simpa [hQ] using h1
  bounded q hq := hH.bounded (-q.1, q.2) hq

/-- `H` changes its sign under the reflection in the axis of `w` and in `x`. -/
def IsOdd (H : Slice → ℝ) : Prop := ∀ q : Slice, H (-q.1, -q.2) = -H q

theorem IsOdd.mirror {H : Slice → ℝ} (ho : IsOdd H) : IsOdd (mirrorFn H) := fun q => by
  simpa [mirrorFn] using ho (-q.1, q.2)

/-- The half turn in the slice, at the points that stay in it. -/
def flipPoint (q : Slice) : Slice := (q.1, Real.cos (Real.pi * turnShare (‖q.1‖ ^ 2)) * q.2)

theorem flipPoint_of_share_one {q : Slice} (h : turnShare (‖q.1‖ ^ 2) = 1) :
    flipPoint q = (q.1, -q.2) := by simp [flipPoint, h]

theorem flipPoint_of_share_zero {q : Slice} (h : turnShare (‖q.1‖ ^ 2) = 0) :
    flipPoint q = q := by simp [flipPoint, h]

variable {H : Slice → ℝ}

/-- **The two bands of the sheet from the middle on**: either the share is one nearby and the two
sheets correspond by the reflection in `x`, or the two sheets agree nearby, the point is fixed,
and the share stands still or the point and the tangent vectors have `x = 0`. -/
theorem IsTriple.flip_cases (hH : IsTriple H) (ho : IsOdd H) {q : Slice}
    (hu : 104 / 100 ≤ ‖q.1‖ ^ 2) (hq : tripleFn (mirrorFn H) q = 0) :
    (∀ᶠ w in 𝓝 q.1, turnShare (‖w‖ ^ 2) = 1) ∧
        tripleFn (mirrorFn H) =ᶠ[𝓝 q] (fun y => -tripleFn H (y.1, -y.2)) ∨
      flipPoint q = q ∧ tripleFn (mirrorFn H) =ᶠ[𝓝 q] tripleFn H ∧
        ((∀ᶠ w in 𝓝 q.1, turnShare (‖w‖ ^ 2) = 0) ∨
          q.2 = 0 ∧ ∀ v, fderiv ℝ (tripleFn H) q v = v.2) := by
  have hcont : Continuous fun y : Slice => ‖y.1‖ ^ 2 := continuous_fst.norm.pow 2
  have hcontw : Continuous fun w : ℂ => ‖w‖ ^ 2 := continuous_norm.pow 2
  rcases lt_or_ge (‖q.1‖ ^ 2) (216 / 100) with h | h
  · refine Or.inl ⟨?_, ?_⟩
    · filter_upwards [hcontw.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show (207 / 200 : ℝ) < ‖q.1‖ ^ 2 by linarith)
          (show ‖q.1‖ ^ 2 < 217 / 100 by linarith))] with w hw
      exact turnShare_eq_one hw.1.le hw.2.le
    · filter_upwards [hcont.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show ‖q.1‖ ^ 2 < 221 / 100 by linarith))] with y hy
      have hy' : ‖y.1‖ ^ 2 < 221 / 100 := hy
      rw [tripleFn_of_le hy'.le, tripleFn_of_le (show ‖(y.1, -y.2).1‖ ^ 2 ≤ 221 / 100 from hy'.le),
        mirrorFn, ← ho (y.1, -y.2)]
      simp
  · refine Or.inr ?_
    have heq : tripleFn (mirrorFn H) =ᶠ[𝓝 q] tripleFn H := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show (43 / 20 : ℝ) < ‖q.1‖ ^ 2 by linarith))] with y hy
      have hy' : 43 / 20 < ‖y.1‖ ^ 2 := hy
      rw [tripleFn, tripleFn, hH.mirror.high_eq (y.1, y.2 + shift (‖y.1‖ ^ 2)) hy'.le,
        hH.high_eq (y.1, y.2 + shift (‖y.1‖ ^ 2)) hy'.le]
    by_cases h2 : ‖q.1‖ ^ 2 < 221 / 100
    · have hform : tripleFn H =ᶠ[𝓝 q] fun y => y.2 ^ 3 + y.2 := by
        filter_upwards [hcont.continuousAt.preimage_mem_nhds
          (Ioo_mem_nhds (show (43 / 20 : ℝ) < ‖q.1‖ ^ 2 by linarith) h2)] with y hy
        rw [tripleFn_of_le hy.2.le, hH.high_eq y hy.1.le]
      have hx : q.2 = 0 := by
        have e := heq.eq_of_nhds.symm.trans hq
        rw [hform.eq_of_nhds] at e
        have e' : q.2 * (q.2 ^ 2 + 1) = 0 := by linear_combination e
        rcases mul_eq_zero.1 e' with e1 | e1
        · exact e1
        · linarith [sq_nonneg q.2]
      refine ⟨by simp [flipPoint, hx, Prod.ext_iff], heq, Or.inr ⟨hx, fun v => ?_⟩⟩
      rw [fderiv_of_eventuallyEq_snd (f := fun x => x ^ 3 + x) (f' := 1) hform
        (((hasDerivAt_pow 3 q.2).add (hasDerivAt_id q.2)).congr_deriv (by simp [hx])) v, one_mul]
    · refine ⟨flipPoint_of_share_zero (turnShare_eq_zero (Or.inr (by linarith [not_lt.1 h2]))),
        heq, Or.inl ?_⟩
      filter_upwards [hcontw.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show (11 / 5 : ℝ) < ‖q.1‖ ^ 2 by linarith [not_lt.1 h2]))] with w hw
      exact turnShare_eq_zero (Or.inr (le_of_lt hw))

/-- The tangent vector of the slice at `q` turned. -/
def flipVec (q v : Slice) : Slice := (v.1, Real.cos (Real.pi * turnShare (‖q.1‖ ^ 2)) * v.2)

/-- **The sheet, its positive bases, and the turn**: from the middle on the half turn carries
the mirrored sheet to the sheet. -/
theorem IsTriple.flip_window (hH : IsTriple H) (ho : IsOdd H) {q : Slice}
    (hu : 104 / 100 ≤ ‖q.1‖ ^ 2) (hq : q ∈ window (tripleFn (mirrorFn H))) :
    flipPoint q ∈ window (tripleFn H) ∧ ‖(flipPoint q).1‖ = ‖q.1‖ ∧ flipPoint (flipPoint q) = q ∧
      halfTurn 1 (lift q) = lift (flipPoint q) ∧
      (∀ X, fderiv ℝ (halfTurn 1) (lift q) X =
        (X.1, turnUnit (turnShare (‖q.1‖ ^ 2)) * X.2)) ∧
      (∀ v, fderiv ℝ (tripleFn (mirrorFn H)) q v = 0 →
        fderiv ℝ (tripleFn H) (flipPoint q) (flipVec q v) = 0 ∧
        flipVec (flipPoint q) (flipVec q v) = v ∧
        fderiv ℝ (halfTurn 1) (lift q) (lift v) = lift (flipVec q v)) ∧
      ∀ u v, (∀ n, 0 < fderiv ℝ (tripleFn (mirrorFn H)) q n → 0 < sliceDet n u v) →
        fderiv ℝ (tripleFn (mirrorFn H)) q u = 0 → fderiv ℝ (tripleFn (mirrorFn H)) q v = 0 →
        ∀ n, 0 < fderiv ℝ (tripleFn H) (flipPoint q) n →
          0 < sliceDet n (flipVec q u) (flipVec q v) := by
  obtain ⟨hq0, hw⟩ := hq
  have h5 : ‖(lift q).2‖ ≤ 5 := by
    obtain ⟨-, hc⟩ := abs_le.1 (hH.mirror.bounded _ hq0)
    obtain ⟨hc', -⟩ := abs_le.1 (hH.mirror.bounded _ hq0)
    obtain ⟨a, b⟩ := rise_mem_Icc (a := 221 / 100) (w := 1 / 50) (u := ‖q.1‖ ^ 2)
    simp only [shift] at hc hc'
    rw [lift_apply]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hturn : halfTurn 1 (lift q) =
      (q.1, turnUnit (turnShare (‖q.1‖ ^ 2)) * (q.2 : ℂ)) :=
    (halfTurn_one_eventuallyEq h5).eq_of_nhds
  have hwin : ∀ x, windowFun (q.1, x) = windowFun q := fun x => rfl
  rcases hH.flip_cases ho hu hq0 with ⟨hone, heq⟩ | ⟨hfix, heq, hrest⟩
  · have h1 : turnShare (‖q.1‖ ^ 2) = 1 := hone.self_of_nhds
    have hf : flipPoint q = (q.1, -q.2) := flipPoint_of_share_one h1
    have hv : ∀ v, flipVec q v = (v.1, -v.2) := fun v => by simp [flipVec, h1]
    set Q : Slice →L[ℝ] Slice :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).prod (-ContinuousLinearMap.snd ℝ ℂ ℝ) with hQ
    have hd : ∀ v, fderiv ℝ (tripleFn (mirrorFn H)) q v =
        -fderiv ℝ (tripleFn H) (flipPoint q) (flipVec q v) := fun v => by
      have h2 : HasFDerivAt (fun y => -tripleFn H (Q y))
          (-(fderiv ℝ (tripleFn H) (Q q)).comp Q) q :=
        (((hH.isSheet.contDiff.differentiable (by simp)) (Q q)).hasFDerivAt.comp q
          Q.hasFDerivAt).neg
      rw [heq.fderiv_eq, show (fun y : Slice => -tripleFn H (y.1, -y.2)) =
        fun y => -tripleFn H (Q y) from rfl, h2.fderiv, hf, hv]
      rfl
    have hev : (lift q).2 = 0 ∨ ∀ᶠ w in 𝓝 (lift q).1,
        turnShare (‖w‖ ^ 2) = turnShare (‖(lift q).1‖ ^ 2) :=
      Or.inr (hone.mono fun w hw => hw.trans h1.symm)
    refine ⟨⟨?_, by rw [hf, hwin]; exact hw⟩, by rw [hf], ?_, ?_, ?_, fun v h0 => ⟨?_, ?_, ?_⟩, ?_⟩
    · have h2 := heq.eq_of_nhds.symm.trans hq0
      rw [hf]
      simpa using h2
    · rw [hf, flipPoint_of_share_one (q := (q.1, -q.2)) h1]
      simp
    · rw [hturn, hf, h1, turnUnit_one, lift_apply]
      simp
    · exact fun X => fderiv_halfTurn h5 hev X
    · linarith [hd v]
    · rw [hf, hv, flipVec, h1]
      simp
    · rw [fderiv_halfTurn h5 hev, hv, show (lift q).1 = q.1 from rfl, h1, turnUnit_one, lift_apply,
        lift_apply]
      simp
    · intro u v hpos hu0 hv0 n hn
      have h2 : 0 < fderiv ℝ (tripleFn (mirrorFn H)) q (-(flipVec q n)) := by
        rw [hd, hv (-_), hv n]
        have e : ((-(n.1, -n.2) : Slice).1, -(-(n.1, -n.2) : Slice).2) = -n := by ext <;> simp
        rw [e, map_neg, neg_neg]
        exact hn
      have h3 := hpos _ h2
      rw [hv] at h3
      simp only [hv, sliceDet_apply, Prod.fst_neg, Prod.snd_neg, Complex.neg_re,
        Complex.neg_im] at h3 ⊢
      linarith
  · have hd := heq.fderiv_eq (𝕜 := ℝ)
    have hv : ∀ v, fderiv ℝ (tripleFn (mirrorFn H)) q v = 0 → flipVec q v = v := fun v h0 => by
      rcases hrest with h | ⟨hx, hd2⟩
      · simp [flipVec, h.self_of_nhds]
      · rw [hd, hd2] at h0
        simp [flipVec, Prod.ext_iff, h0]
    have hder : ∀ X, fderiv ℝ (halfTurn 1) (lift q) X =
        (X.1, turnUnit (turnShare (‖q.1‖ ^ 2)) * X.2) := fun X => by
      refine fderiv_halfTurn h5 ?_ X
      rw [lift_apply]
      exact hrest.elim (fun h => Or.inr (h.mono fun w hw => hw.trans h.self_of_nhds.symm))
        fun h => Or.inl (by simp [h.1])
    rw [hfix]
    refine ⟨⟨heq.eq_of_nhds.symm.trans hq0, hw⟩, rfl, hfix, ?_, hder, fun v h0 => ⟨?_, ?_, ?_⟩,
      fun u v hpos hu0 hv0 n hn => ?_⟩
    · rw [hturn]
      rcases hrest with h | ⟨hx, -⟩
      · simp [h.self_of_nhds, turnUnit_zero, lift_apply]
      · simp [hx, lift_apply]
    · rw [hv v h0, ← hd, h0]
    · rw [hv v h0, hv v h0]
    · rw [hv v h0, hder]
      rcases hrest with h | ⟨hx, hd2⟩
      · simp [h.self_of_nhds, turnUnit_zero, lift_apply]
      · rw [hd, hd2] at h0
        simp [lift_apply, h0]
    · rw [hv u hu0, hv v hv0]
      exact hpos n (by rwa [hd])

/-- A field seen before the turn. -/
def flipField (N : Slice → ℂ × ℂ) (q : Slice) : ℂ × ℂ :=
  ((N (flipPoint q)).1, (turnUnit (turnShare (‖q.1‖ ^ 2)))⁻¹ * (N (flipPoint q)).2)

theorem contDiff_flipField {N : Slice → ℂ × ℂ} (hN : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ (flipField N) := by
  have hc : ContDiff ℝ ∞ fun q : Slice => turnShare (‖q.1‖ ^ 2) :=
    contDiff_turnShare.comp ((contDiff_norm_sq ℝ).comp contDiff_fst)
  have hp : ContDiff ℝ ∞ flipPoint :=
    contDiff_fst.prodMk ((Real.contDiff_cos.comp (contDiff_const.mul hc)).mul contDiff_snd)
  exact (contDiff_fst.comp (hN.comp hp)).prodMk
    (((contDiff_turnUnit.comp hc).inv fun q => turnUnit_ne_zero _).mul
      (contDiff_snd.comp (hN.comp hp)))

/-- **The angle before the turn** is larger by the share of the half turn. -/
theorem IsTriple.code_flipField (hH : IsTriple H) (ho : IsOdd H) {q : Slice}
    (hu : 104 / 100 ≤ ‖q.1‖ ^ 2) (hq : tripleFn (mirrorFn H) q = 0) {N : Slice → ℂ × ℂ}
    {θ c : ℝ} (hc : code (tripleFn H) (flipPoint q) (N (flipPoint q)) = c • angleDir θ) :
    code (tripleFn (mirrorFn H)) q (flipField N q) =
      c • angleDir (θ + Real.pi * turnShare (‖q.1‖ ^ 2)) := by
  rcases hH.flip_cases ho hu hq with ⟨hone, heq⟩ | ⟨hfix, heq, hrest⟩
  · have h1 : turnShare (‖q.1‖ ^ 2) = 1 := hone.self_of_nhds
    have hf : flipPoint q = (q.1, -q.2) := flipPoint_of_share_one h1
    set Q : Slice →L[ℝ] Slice :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).prod (-ContinuousLinearMap.snd ℝ ℂ ℝ) with hQ
    have h2 : HasFDerivAt (fun y => -tripleFn H (Q y))
        (-(fderiv ℝ (tripleFn H) (Q q)).comp Q) q :=
      (((hH.isSheet.contDiff.differentiable (by simp)) (Q q)).hasFDerivAt.comp q
        Q.hasFDerivAt).neg
    have hd : fderiv ℝ (tripleFn (mirrorFn H)) q =
        -(fderiv ℝ (tripleFn H) (flipPoint q)).comp Q := by
      rw [heq.fderiv_eq, show (fun y : Slice => -tripleFn H (y.1, -y.2)) =
        fun y => -tripleFn H (Q y) from rfl, h2.fderiv, hf]
      rfl
    rw [code_apply, hd, flipField, h1, turnUnit_one, mul_one, angleDir, Real.sin_add_pi,
      Real.cos_add_pi]
    rw [code_apply] at hc
    generalize N (flipPoint q) = X at hc ⊢
    have hre := congrArg Complex.re hc
    have him := congrArg Complex.im hc
    simp only [angleDir, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hre him
    have hQX : Q (proj (X.1, (-1 : ℂ)⁻¹ * X.2)) = proj X := by
      simp [hQ, proj]
      rfl
    apply Complex.ext <;>
      simp only [neg_apply, ContinuousLinearMap.comp_apply, hQX, Complex.smul_re, Complex.smul_im,
        smul_eq_mul]
    · linarith
    · simp [height] at him ⊢
      linarith
  · have hd := heq.fderiv_eq (𝕜 := ℝ)
    rw [code_apply, hd, flipField, hfix]
    rw [code_apply, hfix] at hc
    rcases hrest with h | ⟨hx, hd2⟩
    · simpa [h.self_of_nhds, turnUnit_zero] using hc
    · generalize N q = X at hc ⊢
      rw [hd2] at hc ⊢
      set t := Real.pi * turnShare (‖q.1‖ ^ 2) with ht
      have hre := congrArg Complex.re hc
      have him := congrArg Complex.im hc
      simp [angleDir, proj, height] at hre him
      have hi : (turnUnit (turnShare (‖q.1‖ ^ 2)))⁻¹ = ⟨Real.cos t, -Real.sin t⟩ := by
        rw [turnUnit, ← Complex.exp_neg, ← ht,
          show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
        apply Complex.ext <;>
          simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_neg]
      rw [hi, angleDir, Real.sin_add, Real.cos_add]
      apply Complex.ext <;>
        simp [proj, height, hre, him] <;>
        ring

end Lasagna.TwistModel

end
