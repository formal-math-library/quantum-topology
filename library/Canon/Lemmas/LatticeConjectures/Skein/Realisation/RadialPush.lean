/-
Isotopies that push away from the axis of a slab and from the centre of a ball.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Realisation.RadialProfile
import Canon.Lemmas.LatticeConjectures.Skein.Model.ThickGraph
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Radial pushes in space

A slab is the product of the disc of radius `3` and the interval `(-1, 1)`, its axis the middle
vertical line. The push of a slab multiplies the first two coordinates so that a radius `r`
becomes `r + t * pushWeight r` at the middle heights, and tapers to the identity towards the two
sides of the slab; at the time `1` the middle heights off the axis go outside the radius `1`.
The push of a ball does the same with the distance from the centre and no taper. Both are
smooth families of injective maps off the axis, respectively off the centre, that keep the
standard orientation.

## Main definitions

* `LatticeConjectures.Skein.slabDom`, `LatticeConjectures.Skein.slabPush`.
* `LatticeConjectures.Skein.ballPush`.
-/

open Real Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

/-- The distance from the vertical axis. -/
def planarNorm (p : ℝ × ℝ × ℝ) : ℝ :=
  √(p.1 ^ 2 + p.2.1 ^ 2)

/-- The distance from the origin of space, for the Euclidean norm. -/
def spaceNorm (p : ℝ × ℝ × ℝ) : ℝ :=
  √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)

/-- The domain of the chart of a slab. -/
def slabDom : Set (ℝ × ℝ × ℝ) :=
  {p | planarNorm p < 3 ∧ p.2.2 ∈ Ioo (-1) 1}

/-- The taper of the push of a slab: `1` at heights up to `1 / 2`, `0` from `3 / 4` on. -/
def heightCut (w : ℝ) : ℝ :=
  smoothTransition ((9 - 16 * w ^ 2) / 5)

/-- The factor by which the push of a slab multiplies the first two coordinates. -/
def slabFactor (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  1 + t * heightCut p.2.2 * pushWeight (planarNorm p) / planarNorm p

/-- The push of a slab at the time `t`. -/
def slabPush (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (slabFactor t p * p.1, slabFactor t p * p.2.1, p.2.2)

/-- The factor by which the push of a ball multiplies the coordinates. -/
def ballFactor (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  1 + t * pushWeight (spaceNorm p) / spaceNorm p

/-- The push of a ball at the time `t`. -/
def ballPush (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ballFactor t p • p

/-- The distance from the axis is not negative. -/
theorem planarNorm_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ planarNorm p :=
  sqrt_nonneg _

/-- The distance from the origin is not negative. -/
theorem spaceNorm_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ spaceNorm p :=
  sqrt_nonneg _

/-- The distance from the axis of a point moved radially. -/
theorem planarNorm_mul {k : ℝ} (hk : 0 ≤ k) (p : ℝ × ℝ × ℝ) (w : ℝ) :
    planarNorm (k * p.1, k * p.2.1, w) = k * planarNorm p := by
  rw [planarNorm, planarNorm, show (k * p.1) ^ 2 + (k * p.2.1) ^ 2 =
    k ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) by ring, sqrt_mul (sq_nonneg k), sqrt_sq hk]

/-- A point in polar coordinates has the radius as its distance from the axis. -/
theorem planarNorm_polar {r : ℝ} (hr : 0 ≤ r) (φ w : ℝ) :
    planarNorm (r * cos φ, r * sin φ, w) = r := by
  rw [planarNorm, show (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one], sqrt_sq hr]

/-- The distance from the axis is continuous. -/
theorem continuous_planarNorm : Continuous planarNorm := by
  unfold planarNorm
  fun_prop

/-- The distance from the origin of a multiple. -/
theorem spaceNorm_smul {k : ℝ} (hk : 0 ≤ k) (p : ℝ × ℝ × ℝ) :
    spaceNorm (k • p) = k * spaceNorm p := by
  simp only [spaceNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (k * p.1) ^ 2 + (k * p.2.1) ^ 2 + (k * p.2.2) ^ 2 =
    k ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) by ring, sqrt_mul (sq_nonneg k), sqrt_sq hk]

/-- The taper lies between `0` and `1`. -/
theorem heightCut_mem_Icc (w : ℝ) : heightCut w ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The taper is `1` at the middle heights. -/
theorem heightCut_eq_one {w : ℝ} (hw : |w| ≤ 1 / 2) : heightCut w = 1 := by
  have h : w ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.1 hw).1 (abs_le.1 hw).2
  exact smoothTransition.one_of_one_le (by linarith)

/-- The taper vanishes towards the sides of the slab. -/
theorem heightCut_eq_zero {w : ℝ} (hw : 3 / 4 ≤ |w|) : heightCut w = 0 := by
  have h : (3 / 4) ^ 2 ≤ |w| ^ 2 := by gcongr
  rw [sq_abs] at h
  exact smoothTransition.zero_of_nonpos (by linarith)

/-- The combined weight of time and height lies between `0` and `1`. -/
theorem time_mul_heightCut_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (w : ℝ) :
    t * heightCut w ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ht.1 (heightCut_mem_Icc w).1,
    mul_le_one₀ ht.2 (heightCut_mem_Icc w).1 (heightCut_mem_Icc w).2⟩

/-- The factor of the push of a slab is positive. -/
theorem slabFactor_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ × ℝ) :
    0 < slabFactor t p :=
  add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (mul_nonneg (time_mul_heightCut_mem ht _).1 (pushWeight_nonneg _))
      (planarNorm_nonneg p))

/-- The factor of the push of a ball is positive. -/
theorem ballFactor_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ × ℝ) :
    0 < ballFactor t p :=
  add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (mul_nonneg ht.1 (pushWeight_nonneg _)) (spaceNorm_nonneg p))

/-- The push of a slab moves the distance from the axis by the profile. -/
theorem planarNorm_slabPush {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ}
    (hp : planarNorm p ≠ 0) :
    planarNorm (slabPush t p) =
      planarNorm p + t * heightCut p.2.2 * pushWeight (planarNorm p) := by
  rw [slabPush, planarNorm_mul (slabFactor_pos ht p).le, slabFactor]
  field_simp

/-- The push of a ball moves the distance from the centre by the profile. -/
theorem spaceNorm_ballPush {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ}
    (hp : spaceNorm p ≠ 0) :
    spaceNorm (ballPush t p) = spaceNorm p + t * pushWeight (spaceNorm p) := by
  rw [ballPush, spaceNorm_smul (ballFactor_pos ht p).le, ballFactor]
  field_simp

/-- The push of a slab starts at the identity. -/
theorem slabPush_zero (p : ℝ × ℝ × ℝ) : slabPush 0 p = p := by
  simp [slabPush, slabFactor]

/-- The push of a ball starts at the identity. -/
theorem ballPush_zero (p : ℝ × ℝ × ℝ) : ballPush 0 p = p := by
  simp [ballPush, ballFactor]

/-- The push of a slab fixes the points at radius at least `2`. -/
theorem slabPush_of_two_le (t : ℝ) {p : ℝ × ℝ × ℝ} (hp : 2 ≤ planarNorm p) :
    slabPush t p = p := by
  simp [slabPush, slabFactor, pushWeight_of_two_le hp]

/-- The push of a slab fixes the points near its two sides. -/
theorem slabPush_of_height (t : ℝ) {p : ℝ × ℝ × ℝ} (hp : 3 / 4 ≤ |p.2.2|) :
    slabPush t p = p := by
  simp [slabPush, slabFactor, heightCut_eq_zero hp]

/-- The push of a ball fixes the points at distance at least `2` from the centre. -/
theorem ballPush_of_two_le (t : ℝ) {p : ℝ × ℝ × ℝ} (hp : 2 ≤ spaceNorm p) :
    ballPush t p = p := by
  simp [ballPush, ballFactor, pushWeight_of_two_le hp]

/-- The push of a slab keeps the slab, off its axis. -/
theorem slabPush_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ slabDom)
    (h0 : planarNorm p ≠ 0) : slabPush t p ∈ slabDom ∧ planarNorm (slabPush t p) ≠ 0 := by
  have hn := planarNorm_slabPush ht h0
  have hc := time_mul_heightCut_mem ht p.2.2
  refine ⟨⟨?_, hp.2⟩, ?_⟩
  · rcases le_or_gt 2 (planarNorm p) with h | h
    · rw [slabPush_of_two_le t h]
      exact hp.1
    · have hm := strictMono_add_pushWeight hc.1 hc.2 h
      simp only [pushWeight_of_two_le (le_refl (2 : ℝ)), mul_zero, add_zero] at hm
      linarith
  · have h1 := (planarNorm_nonneg p).lt_of_ne' h0
    rw [hn]
    exact (add_pos_of_pos_of_nonneg h1 (mul_nonneg hc.1 (pushWeight_nonneg _))).ne'

/-- At the time `1` the middle heights are pushed outside the radius `1`. -/
theorem one_lt_planarNorm_slabPush {p : ℝ × ℝ × ℝ} (h0 : planarNorm p ≠ 0)
    (hw : |p.2.2| ≤ 1 / 2) : 1 < planarNorm (slabPush 1 p) := by
  rw [planarNorm_slabPush ⟨zero_le_one, le_rfl⟩ h0, heightCut_eq_one hw, one_mul, one_mul]
  exact one_lt_add_pushWeight ((planarNorm_nonneg p).lt_of_ne' h0)

/-- At the time `1` the ball off its centre is pushed outside the radius `1`. -/
theorem one_lt_spaceNorm_ballPush {p : ℝ × ℝ × ℝ} (h0 : spaceNorm p ≠ 0) :
    1 < spaceNorm (ballPush 1 p) := by
  rw [spaceNorm_ballPush ⟨zero_le_one, le_rfl⟩ h0, one_mul]
  exact one_lt_add_pushWeight ((spaceNorm_nonneg p).lt_of_ne' h0)

/-- The push of a slab is injective off the axis. -/
theorem injOn_slabPush {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    InjOn (slabPush t) {p | planarNorm p ≠ 0} := by
  intro p hp q hq h
  have hw : p.2.2 = q.2.2 := by
    have h' := h
    simp only [slabPush, Prod.mk.injEq] at h'
    exact h'.2.2
  have hn := congrArg planarNorm h
  rw [planarNorm_slabPush ht hp, planarNorm_slabPush ht hq, hw] at hn
  have hc := time_mul_heightCut_mem ht q.2.2
  have hr : planarNorm p = planarNorm q := (strictMono_add_pushWeight hc.1 hc.2).injective hn
  have hk : slabFactor t p = slabFactor t q := by rw [slabFactor, slabFactor, hr, hw]
  have hk0 := (slabFactor_pos ht q).ne'
  simp only [slabPush, Prod.mk.injEq, hk] at h
  exact Prod.ext (mul_left_cancel₀ hk0 h.1) (Prod.ext (mul_left_cancel₀ hk0 h.2.1) hw)

/-- The push of a ball is injective off the centre. -/
theorem injOn_ballPush {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    InjOn (ballPush t) {p | spaceNorm p ≠ 0} := by
  intro p hp q hq h
  have hn := congrArg spaceNorm h
  rw [spaceNorm_ballPush ht hp, spaceNorm_ballPush ht hq] at hn
  have hr : spaceNorm p = spaceNorm q := (strictMono_add_pushWeight ht.1 ht.2).injective hn
  have hk : ballFactor t p = ballFactor t q := by rw [ballFactor, ballFactor, hr]
  rw [ballPush, ballPush, hk] at h
  exact smul_right_injective _ (ballFactor_pos ht q).ne' h

/-- The push of a slab is smooth in the time and the point, off the axis. -/
theorem contDiffOn_slabPush :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => slabPush q.1 q.2) {q | planarNorm q.2 ≠ 0} := by
  intro q hq
  have h0 : q.2.1 ^ 2 + q.2.2.1 ^ 2 ≠ 0 := fun h => hq (by rw [planarNorm, h, sqrt_zero])
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => planarNorm q.2) q :=
    ContDiffAt.sqrt (by fun_prop) h0
  have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => heightCut q.2.2.2) q :=
    smoothTransition.contDiffAt.comp q (by fun_prop)
  have hk : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => slabFactor q.1 q.2) q :=
    contDiffAt_const.add (((contDiffAt_fst.mul hw).mul
      (contDiff_pushWeight.contDiffAt.comp q hn)).div hn hq)
  exact ((hk.mul (by fun_prop)).prodMk ((hk.mul (by fun_prop)).prodMk
    (by fun_prop))).contDiffWithinAt

/-- The push of a ball is smooth in the time and the point, off the centre. -/
theorem contDiffOn_ballPush :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => ballPush q.1 q.2) {q | spaceNorm q.2 ≠ 0} := by
  intro q hq
  have h0 : q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 ≠ 0 :=
    fun h => hq (by rw [spaceNorm, h, sqrt_zero])
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => spaceNorm q.2) q :=
    ContDiffAt.sqrt (by fun_prop) h0
  have hk : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => ballFactor q.1 q.2) q :=
    contDiffAt_const.add ((contDiffAt_fst.mul
      (contDiff_pushWeight.contDiffAt.comp q hn)).div hn hq)
  exact (hk.smul contDiffAt_snd).contDiffWithinAt

/-- The derivative of a factor along the radius. -/
theorem fderiv_radial {k : ℝ × ℝ × ℝ → ℝ} {p v : ℝ × ℝ × ℝ} (hk : DifferentiableAt ℝ k p)
    {g : ℝ → ℝ} {d : ℝ} (hg : ∀ s, 0 < 1 + s → k (p + s • v) = g (1 + s))
    (hd : HasDerivAt g d 1) : fderiv ℝ k p v = d := by
  have h1 : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 : HasDerivAt (fun s : ℝ => k (p + s • v)) (fderiv ℝ k p v) 0 := by
    have h := (hk.hasFDerivAt : HasFDerivAt k (fderiv ℝ k p) p)
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ h1
    simpa using h
  have h3 : HasDerivAt (fun s : ℝ => g (1 + s)) d 0 :=
    HasDerivAt.comp_const_add (1 : ℝ) 0 (by simpa using hd)
  refine h2.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
  exact hg s (by linarith)

/-- The derivative at `1` of the factor read along a radius of length `n`. -/
theorem hasDerivAt_factor (c : ℝ) {n : ℝ} (hn : n ≠ 0) :
    HasDerivAt (fun s => 1 + c * pushWeight (s * n) / (s * n))
      (c * deriv pushWeight n - c * pushWeight n / n) 1 := by
  have h1 : HasDerivAt (fun s : ℝ => s * n) n 1 := hasDerivAt_mul_const n
  have h2 : HasDerivAt (fun s => pushWeight (s * n)) (deriv pushWeight n * n) 1 :=
    (contDiff_pushWeight.differentiable (by simp) n).hasDerivAt.comp_of_eq 1 h1 (one_mul n).symm
  refine (((h2.const_mul c).div h1 (by simpa using hn)).const_add 1).congr_deriv ?_
  field_simp

/-- The push of a slab keeps the standard orientation off the axis. -/
theorem det3_fderiv_slabPush_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ}
    (hp : planarNorm p ≠ 0) :
    0 < det3 (fderiv ℝ (slabPush t) p (1, 0, 0)) (fderiv ℝ (slabPush t) p (0, 1, 0))
      (fderiv ℝ (slabPush t) p (0, 0, 1)) := by
  have h0 : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 := fun h => hp (by rw [planarNorm, h, sqrt_zero])
  have hn : DifferentiableAt ℝ planarNorm p := DifferentiableAt.sqrt (by fun_prop) h0
  have hw : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => heightCut p.2.2) p :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).comp p
      (by fun_prop : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => (9 - 16 * p.2.2 ^ 2) / 5) p)
  have hT : DifferentiableAt ℝ (fun q => pushWeight (planarNorm q)) p :=
    ((contDiff_pushWeight.differentiable (by simp)) (planarNorm p)).comp p hn
  have hk : DifferentiableAt ℝ (slabFactor t) p :=
    ((((hw.const_mul t).fun_mul hT).fun_mul (hn.fun_inv hp)).const_add 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by rw [slabFactor, div_eq_mul_inv])
  set l := fderiv ℝ (slabFactor t) p with hl
  have hrad : l (p.1, p.2.1, 0) = t * heightCut p.2.2 * deriv pushWeight (planarNorm p) -
      t * heightCut p.2.2 * pushWeight (planarNorm p) / planarNorm p := by
    refine fderiv_radial hk (fun s hs => ?_) (hasDerivAt_factor _ hp)
    have he : p + s • (p.1, p.2.1, (0 : ℝ)) = ((1 + s) * p.1, (1 + s) * p.2.1, p.2.2) := by
      ext <;> simp <;> ring
    rw [slabFactor, he, planarNorm_mul hs.le]
  have hA := (hk.hasFDerivAt.fun_mul (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).prodMk
    ((hk.hasFDerivAt.fun_mul
        ((hasFDerivAt_fst (𝕜 := ℝ)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))))
  simp only [Function.comp_def] at hA
  rw [show slabPush t = fun q => (slabFactor t q * q.1, slabFactor t q * q.2.1, q.2.2) from rfl,
    hA.fderiv]
  have hsplit : l (p.1, p.2.1, 0) = p.1 * l (1, 0, 0) + p.2.1 * l (0, 1, 0) := by
    rw [show ((p.1, p.2.1, 0) : ℝ × ℝ × ℝ) = p.1 • (1, 0, 0) + p.2.1 • (0, 1, 0) by
      ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hpos := slabFactor_pos ht p
  have hc := time_mul_heightCut_mem ht p.2.2
  have hder := one_add_mul_deriv_pushWeight_pos hc.1 hc.2 (planarNorm p)
  have heq : slabFactor t p + (p.1 * l (1, 0, 0) + p.2.1 * l (0, 1, 0)) =
      1 + t * heightCut p.2.2 * deriv pushWeight (planarNorm p) := by
    rw [← hsplit, hrad, slabFactor]
    ring
  simp only [det3, ← hl, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, smul_eq_mul]
  calc (0 : ℝ) < slabFactor t p * (slabFactor t p +
        (p.1 * l (1, 0, 0) + p.2.1 * l (0, 1, 0))) := mul_pos hpos (heq ▸ hder)
    _ = _ := by ring

/-- The push of a ball keeps the standard orientation off the centre. -/
theorem det3_fderiv_ballPush_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ}
    (hp : spaceNorm p ≠ 0) :
    0 < det3 (fderiv ℝ (ballPush t) p (1, 0, 0)) (fderiv ℝ (ballPush t) p (0, 1, 0))
      (fderiv ℝ (ballPush t) p (0, 0, 1)) := by
  have h0 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≠ 0 :=
    fun h => hp (by rw [spaceNorm, h, sqrt_zero])
  have hn : DifferentiableAt ℝ spaceNorm p := DifferentiableAt.sqrt (by fun_prop) h0
  have hT : DifferentiableAt ℝ (fun q => pushWeight (spaceNorm q)) p :=
    ((contDiff_pushWeight.differentiable (by simp)) (spaceNorm p)).comp p hn
  have hk : DifferentiableAt ℝ (ballFactor t) p :=
    (((hT.const_mul t).fun_mul (hn.fun_inv hp)).const_add 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by rw [ballFactor, div_eq_mul_inv])
  set l := fderiv ℝ (ballFactor t) p with hl
  have hrad : l p = t * deriv pushWeight (spaceNorm p) -
      t * pushWeight (spaceNorm p) / spaceNorm p := by
    refine fderiv_radial hk (fun s hs => ?_) (hasDerivAt_factor _ hp)
    rw [ballFactor, show p + s • p = (1 + s) • p by rw [add_smul, one_smul],
      spaceNorm_smul hs.le]
  have hA := hk.hasFDerivAt.fun_smul (hasFDerivAt_id (𝕜 := ℝ) p)
  simp only [id_eq] at hA
  rw [show ballPush t = fun q => ballFactor t q • q from rfl, hA.fderiv]
  have hsplit : l p = p.1 * l (1, 0, 0) + p.2.1 * l (0, 1, 0) + p.2.2 * l (0, 0, 1) := by
    conv_lhs => rw [show p = p.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + p.2.1 • (0, 1, 0) +
      p.2.2 • (0, 0, 1) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul]
  have hpos := ballFactor_pos ht p
  have hder := one_add_mul_deriv_pushWeight_pos ht.1 ht.2 (spaceNorm p)
  have heq : ballFactor t p + (p.1 * l (1, 0, 0) + p.2.1 * l (0, 1, 0) + p.2.2 * l (0, 0, 1)) =
      1 + t * deriv pushWeight (spaceNorm p) := by
    rw [← hsplit, hrad, ballFactor]
    ring
  simp only [det3, ← hl, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  calc (0 : ℝ) < ballFactor t p ^ 2 * (ballFactor t p +
        (p.1 * l (1, 0, 0) + p.2.1 * l (0, 1, 0) + p.2.2 * l (0, 0, 1))) :=
        mul_pos (pow_pos hpos 2) (heq ▸ hder)
    _ = _ := by ring

end LatticeConjectures.Skein
