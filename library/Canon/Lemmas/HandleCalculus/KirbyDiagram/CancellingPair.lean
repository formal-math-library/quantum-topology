/-
The Hopf link with a dot and framing `0` presents the 4-sphere.
-/
import Canon.Lemmas.HandleCalculus.KirbyDiagram.HollowTorus
import Canon.Lemmas.Kirby.DottedCircle
import Canon.Lemmas.Kirby.DottedConnected
import Canon.Lemmas.Kirby.DottedEmpty
import Canon.Lemmas.Kirby.DottedSphere
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Kirby.HopfSurgery
import Canon.Lemmas.Kirby.SmoothCopy
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.SphereBoost
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cancelling pair presents the 4-sphere

The great circle `{w = 0}` with a dot and the great circle `{z = 0}` with framing `0` are a
cancelling pair of a 1-handle and a 2-handle.  Write `s = |z|²` and `u = |w|²`.  The hollow ball
`u ≥ 1/2` is carried into `ℝ⁴` by the map that keeps `z` and replaces `u` by
`4/9 + (1/2 - u) κ(s)`, with `κ = 1` for `s ≥ 1/9`; the free part of its sphere goes to
`u = s - 1/18` and the wall to `u = 4/9`.  The handle fills the region `s ≤ 1/9` below the image.
The union is the star-shaped set where the gauge `max (9u/4) (min 9s 18(s - u))`, homogeneous of
degree two, is at most `1`, so its complement in the 4-sphere is a ball that the dilations carry
into itself.

## Main results

* `HandleCalculus.exists_isDottedPresentation_complexHopf`: the complex Hopf link with a dot on
  the first circle and framing `0` presents the 4-sphere.
-/

open Metric Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus.CancellingPair

open HollowTorus (zSq wSq)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev E5 := EuclideanSpace ℝ (Fin 5)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-! ### The profile -/

/-- The rate at which the second radius is reversed. -/
def rate (s : ℝ) : ℝ := 1 / 2 + 1 / 2 * Real.smoothTransition (18 * s - 1)

/-- The square of the second radius of the free part of the sphere after reversing. -/
def face (s : ℝ) : ℝ := 4 / 9 - (1 / 2 - s) * rate s

/-- The rate is smooth. -/
theorem contDiff_rate : ContDiff ℝ ∞ rate :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The face is smooth. -/
theorem contDiff_face : ContDiff ℝ ∞ face :=
  contDiff_const.sub ((contDiff_const.sub contDiff_id).mul contDiff_rate)

/-- The rate lies between `1/2` and `1`. -/
theorem rate_mem (s : ℝ) : 1 / 2 ≤ rate s ∧ rate s ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (18 * s - 1)
  have h1 := Real.smoothTransition.le_one (18 * s - 1)
  constructor <;> unfold rate <;> linarith

/-- Beyond the handle the rate is `1`. -/
theorem rate_eq_one {s : ℝ} (hs : 1 / 9 ≤ s) : rate s = 1 := by
  rw [rate, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- Beyond the handle the face is a straight line. -/
theorem face_eq {s : ℝ} (hs : 1 / 9 ≤ s) : face s = s - 1 / 18 := by
  rw [face, rate_eq_one hs]
  ring

/-- The face stays away from the axis. -/
theorem face_pos {s : ℝ} (hs : 0 ≤ s) : 0 < face s := by
  obtain ⟨h1, h2⟩ := rate_mem s
  rcases le_or_gt s (1 / 18) with h | h
  · rw [face, rate, Real.smoothTransition.zero_of_nonpos (by linarith)]
    linarith
  · rcases le_total s (1 / 2) with h' | h'
    · unfold face
      nlinarith
    · unfold face
      nlinarith

/-- The face is below the wall. -/
theorem face_le {s : ℝ} (hs : s ≤ 1 / 2) : face s ≤ 4 / 9 := by
  obtain ⟨h1, -⟩ := rate_mem s
  unfold face
  nlinarith

/-! ### The maps of the hollow ball and of the handle -/

/-- The square of the second radius after reversing. -/
def newWSq (p : E4) : ℝ := 4 / 9 + (1 / 2 - wSq p) * rate (zSq p)

/-- The factor of the second coordinate. -/
def factor (p : E4) : ℝ := √(max (newWSq p) 0 / max (wSq p) (1 / 4))

/-- The map of the hollow ball. -/
def ballFun (p : E4) : E4 := !₂[p 0, p 1, factor p * p 2, factor p * p 3]

/-- The square of the second radius before reversing. -/
def oldWSq (x : E4) : ℝ := 1 / 2 + (4 / 9 - wSq x) / rate (zSq x)

/-- The inverse of the map of the hollow ball. -/
def ballInv (x : E4) : E4 :=
  !₂[x 0, x 1, √(oldWSq x / wSq x) * x 2, √(oldWSq x / wSq x) * x 3]

/-- The square of the first radius in the handle. -/
def handleZSq (q : ℂ × ℂ) : ℝ := ‖q.2‖ ^ 2 / (4 + 5 * ‖q.2‖ ^ 2)

/-- The map of the handle. -/
def handleFun (q : ℂ × ℂ) : E4 :=
  !₂[(√(4 + 5 * ‖q.2‖ ^ 2))⁻¹ * q.2.re, (√(4 + 5 * ‖q.2‖ ^ 2))⁻¹ * q.2.im,
    √(face (handleZSq q)) * q.1.re, √(face (handleZSq q)) * q.1.im]

/-- The inverse of the map of the handle. -/
def handleInv (x : E4) : ℂ × ℂ :=
  ((√(face (zSq x)))⁻¹ • (⟨x 2, x 3⟩ : ℂ), (2 / √(1 - 5 * zSq x)) • (⟨x 0, x 1⟩ : ℂ))

/-- The squared radii are not negative. -/
theorem sq_nonneg' (p : E4) : 0 ≤ zSq p ∧ 0 ≤ wSq p :=
  ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), add_nonneg (sq_nonneg _) (sq_nonneg _)⟩

/-- The norm of a complex number in coordinates. -/
theorem sq_norm_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]
  ring

/-- Reversing keeps the first radius. -/
theorem zSq_ballFun (p : E4) : zSq (ballFun p) = zSq p := by
  simp [zSq, ballFun]

/-- Reversing, on the part where both radii are positive. -/
theorem wSq_ballFun {p : E4} (hw : 1 / 4 ≤ wSq p) (hn : 0 ≤ newWSq p) :
    wSq (ballFun p) = newWSq p := by
  have h : factor p ^ 2 = newWSq p / wSq p := by
    rw [factor, max_eq_left hn, max_eq_left hw, Real.sq_sqrt (div_nonneg hn (by linarith))]
  have e : wSq (ballFun p) = factor p ^ 2 * wSq p := by
    simp [wSq, ballFun]
    ring
  rw [e, h, div_mul_cancel₀ _ (by linarith : wSq p ≠ 0)]

/-- The squared radii in the handle. -/
theorem zSq_handleFun (q : ℂ × ℂ) : zSq (handleFun q) = handleZSq q := by
  have h : (0 : ℝ) < 4 + 5 * ‖q.2‖ ^ 2 := by positivity
  have e : q.2.re ^ 2 + q.2.im ^ 2 = ‖q.2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp [zSq, handleFun, handleZSq, mul_pow, Real.sq_sqrt h.le, ← mul_add, e]
  ring

/-- The first radius in the handle is bounded. -/
theorem handleZSq_bounds (q : ℂ × ℂ) :
    0 ≤ handleZSq q ∧ handleZSq q < 1 / 5 ∧ (‖q.2‖ ≤ 1 → handleZSq q ≤ 1 / 9) ∧
      (1 / 9 ≤ handleZSq q → 1 ≤ ‖q.2‖) := by
  have h : (0 : ℝ) < 4 + 5 * ‖q.2‖ ^ 2 := by positivity
  refine ⟨by unfold handleZSq; positivity, ?_, fun hb => ?_, fun hb => ?_⟩
  · rw [handleZSq, div_lt_iff₀ h]
    linarith
  · rw [handleZSq, div_le_iff₀ h]
    nlinarith [norm_nonneg q.2]
  · rw [handleZSq, le_div_iff₀ h] at hb
    nlinarith [norm_nonneg q.2]

/-- The second radius in the handle. -/
theorem wSq_handleFun (q : ℂ × ℂ) : wSq (handleFun q) = face (handleZSq q) * ‖q.1‖ ^ 2 := by
  have h := (face_pos (handleZSq_bounds q).1).le
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [wSq, handleFun, mul_pow, Real.sq_sqrt h]
  ring

/-- The inverse undoes the map of the handle. -/
theorem handleInv_handleFun (q : ℂ × ℂ) : handleInv (handleFun q) = q := by
  have h : (0 : ℝ) < 4 + 5 * ‖q.2‖ ^ 2 := by positivity
  have hf := face_pos (handleZSq_bounds q).1
  have hs : √(1 - 5 * handleZSq q) = 2 * (√(4 + 5 * ‖q.2‖ ^ 2))⁻¹ := by
    rw [show 1 - 5 * handleZSq q = 2 ^ 2 * (4 + 5 * ‖q.2‖ ^ 2)⁻¹ by
      unfold handleZSq; field_simp; ring]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_inv]
  have h' := (Real.sqrt_pos.2 h).ne'
  have hf' := (Real.sqrt_pos.2 hf).ne'
  rw [handleInv, zSq_handleFun, hs]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [handleFun, Complex.real_smul] <;> field_simp <;> simp

/-- The map of the handle undoes its inverse. -/
theorem handleFun_handleInv {x : E4} (hx : zSq x < 1 / 5) : handleFun (handleInv x) = x := by
  have h : 0 < 1 - 5 * zSq x := by linarith
  have hb : ‖(handleInv x).2‖ ^ 2 = 4 * zSq x / (1 - 5 * zSq x) := by
    rw [handleInv, norm_smul, mul_pow, sq_norm_mk, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt h.le, zSq]
    ring
  have hd : 4 + 5 * ‖(handleInv x).2‖ ^ 2 = 2 ^ 2 / (1 - 5 * zSq x) := by
    rw [hb]
    field_simp
    ring
  have hs : handleZSq (handleInv x) = zSq x := by
    have h5 : 1 - zSq x * 5 ≠ 0 := by linarith
    rw [handleZSq, hd, hb]
    field_simp
    ring
  have hr : √(4 + 5 * ‖(handleInv x).2‖ ^ 2) = 2 / √(1 - 5 * zSq x) := by
    rw [hd, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have h' := (Real.sqrt_pos.2 h).ne'
  have hf' := (Real.sqrt_pos.2 (face_pos (sq_nonneg' x).1)).ne'
  rw [handleFun, hs, hr]
  ext i
  fin_cases i <;> simp [handleInv, Complex.real_smul] <;> field_simp

/-- The part where the map of the hollow ball is smooth with smooth inverse. -/
def domain : Set E4 := {p | 1 / 4 < wSq p ∧ 0 < newWSq p}

/-- The hollow ball lies in it. -/
theorem mem_domain {p : E4} (hp : p ∈ Kirby.hollowBall {0} √(1 / 2)) :
    p ∈ domain ∧ zSq p + wSq p ≤ 1 ∧ 1 / 2 ≤ wSq p ∧ zSq p ≤ 1 / 2 ∧
      face (zSq p) ≤ newWSq p ∧ newWSq p ≤ 4 / 9 := by
  obtain ⟨h1, h2⟩ := (HollowTorus.mem_hollowBall_iff p).1 hp
  obtain ⟨hr1, hr2⟩ := rate_mem (zSq p)
  have hf := face_pos (sq_nonneg' p).1
  have h3 : face (zSq p) ≤ newWSq p := by
    unfold face newWSq
    nlinarith
  refine ⟨⟨by linarith, hf.trans_le h3⟩, h1, h2, by linarith, h3, ?_⟩
  unfold newWSq
  nlinarith

/-- The square of the second radius is recovered. -/
theorem oldWSq_ballFun {p : E4} (hp : p ∈ domain) : oldWSq (ballFun p) = wSq p := by
  obtain ⟨hr, -⟩ := rate_mem (zSq p)
  have hr' : rate (zSq p) ≠ 0 := by linarith
  rw [oldWSq, wSq_ballFun hp.1.le hp.2.le, zSq_ballFun, newWSq]
  field_simp
  ring

/-- The inverse undoes the map of the hollow ball. -/
theorem ballInv_ballFun {p : E4} (hp : p ∈ domain) : ballInv (ballFun p) = p := by
  have hw : wSq (ballFun p) = newWSq p := wSq_ballFun hp.1.le hp.2.le
  have ho : oldWSq (ballFun p) = wSq p := oldWSq_ballFun hp
  have hpos : 0 < wSq p := lt_trans (by norm_num) hp.1
  have hf : √(oldWSq (ballFun p) / wSq (ballFun p)) * factor p = 1 := by
    rw [ho, hw, factor, max_eq_left hp.2.le, max_eq_left hp.1.le,
      ← Real.sqrt_mul (div_nonneg hpos.le hp.2.le), div_mul_div_comm, mul_comm (wSq p),
      div_self (mul_ne_zero hp.2.ne' hpos.ne'), Real.sqrt_one]
  ext i
  fin_cases i <;> simp [ballInv, ballFun]
  · rw [← mul_assoc, ← ballFun, hf, one_mul]
  · rw [← mul_assoc, ← ballFun, hf, one_mul]

/-- A point between the face and the wall is the image of a point of the hollow ball. -/
theorem exists_ballFun_eq {x : E4} (h1 : face (zSq x) ≤ wSq x) (h2 : wSq x ≤ 4 / 9) :
    ∃ p ∈ Kirby.hollowBall {0} √(1 / 2), ballFun p = x := by
  have hf := face_pos (sq_nonneg' x).1
  obtain ⟨hr, -⟩ := rate_mem (zSq x)
  have hr' : 0 < rate (zSq x) := by linarith
  have hx : 0 < wSq x := hf.trans_le h1
  have ho : 1 / 2 ≤ oldWSq x ∧ zSq x + oldWSq x ≤ 1 := by
    constructor
    · unfold oldWSq
      have : 0 ≤ (4 / 9 - wSq x) / rate (zSq x) := div_nonneg (by linarith) hr'.le
      linarith
    · have : (4 / 9 - wSq x) / rate (zSq x) ≤ 1 / 2 - zSq x := by
        rw [div_le_iff₀ hr']
        unfold face at h1
        linarith
      unfold oldWSq
      linarith
  have hz : zSq (ballInv x) = zSq x := by simp [zSq, ballInv]
  have hw : wSq (ballInv x) = oldWSq x := by
    have e : wSq (ballInv x) = √(oldWSq x / wSq x) ^ 2 * wSq x := by
      simp [wSq, ballInv]
      ring
    rw [e, Real.sq_sqrt (div_nonneg (by linarith) hx.le), div_mul_cancel₀ _ hx.ne']
  have hn : newWSq (ballInv x) = wSq x := by
    rw [newWSq, hw, hz, oldWSq]
    field_simp
    ring
  refine ⟨ballInv x, (HollowTorus.mem_hollowBall_iff _).2 ⟨?_, ?_⟩, ?_⟩
  · rw [hz, hw]; exact ho.2
  · rw [hw]; exact ho.1
  · have hb : √(oldWSq x / wSq x) * factor (ballInv x) = 1 := by
      rw [factor, hn, hw, max_eq_left hx.le, max_eq_left (by linarith),
        ← Real.sqrt_mul (div_nonneg (by linarith) hx.le), div_mul_div_comm,
        mul_comm (oldWSq x), div_self (mul_ne_zero hx.ne' (by linarith)), Real.sqrt_one]
    ext i
    fin_cases i <;> simp [ballFun]
    · simp [ballInv]
    · simp [ballInv]
    · rw [show ballInv x 2 = √(oldWSq x / wSq x) * x 2 by simp [ballInv], ← mul_assoc,
        mul_comm (factor _), hb, one_mul]
    · rw [show ballInv x 3 = √(oldWSq x / wSq x) * x 3 by simp [ballInv], ← mul_assoc,
        mul_comm (factor _), hb, one_mul]

/-- The domain is open. -/
theorem isOpen_domain : IsOpen domain := by
  have hn : Continuous newWSq := continuous_const.add ((continuous_const.sub
    HollowTorus.continuous_wSq).mul (contDiff_rate.continuous.comp HollowTorus.continuous_zSq))
  exact (isOpen_lt continuous_const HollowTorus.continuous_wSq).inter
      (isOpen_lt continuous_const hn)

/-- The map of the hollow ball is continuous. -/
theorem continuous_ballFun : Continuous ballFun := by
  have hn : Continuous newWSq := continuous_const.add ((continuous_const.sub
    HollowTorus.continuous_wSq).mul (contDiff_rate.continuous.comp HollowTorus.continuous_zSq))
  have hf : Continuous factor :=
    ((hn.max continuous_const).div (HollowTorus.continuous_wSq.max continuous_const)
      fun p => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne').sqrt
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- Coordinates are smooth. -/
theorem contDiff_coord (i : Fin 4) : ContDiff ℝ ∞ (fun y : E4 => y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).contDiff

/-- The squared radii are smooth. -/
theorem contDiff_zSq : ContDiff ℝ ∞ zSq ∧ ContDiff ℝ ∞ wSq :=
  ⟨((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2),
    ((contDiff_coord 2).pow 2).add ((contDiff_coord 3).pow 2)⟩

/-- The map of the hollow ball is smooth on the domain. -/
theorem contDiffAt_ballFun {p : E4} (hp : p ∈ domain) : ContDiffAt ℝ ∞ ballFun p := by
  have hn : ContDiff ℝ ∞ newWSq := contDiff_const.add ((contDiff_const.sub contDiff_zSq.2).mul
    (contDiff_rate.comp contDiff_zSq.1))
  have hpos : 0 < wSq p := lt_trans (by norm_num) hp.1
  have hf : ContDiffAt ℝ ∞ factor p := by
    refine ((hn.contDiffAt.div contDiff_zSq.2.contDiffAt hpos.ne').sqrt
      (div_ne_zero hp.2.ne' hpos.ne')).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_domain.mem_nhds hp] with y hy
    rw [factor, max_eq_left hy.2.le, max_eq_left hy.1.le, Pi.div_apply]
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i <;> simp [ballFun]
  · exact (contDiff_coord 0).contDiffAt
  · exact (contDiff_coord 1).contDiffAt
  · exact hf.mul (contDiff_coord 2).contDiffAt
  · exact hf.mul (contDiff_coord 3).contDiffAt

/-- The map of the hollow ball has an injective differential on the domain. -/
theorem bijective_mfderiv_ballFun {p : E4} (hp : p ∈ domain) :
    Bijective (mfderiv (𝓡 4) (𝓡 4) ballFun p) := by
  have hw : wSq (ballFun p) = newWSq p := wSq_ballFun hp.1.le hp.2.le
  have hx : 0 < wSq (ballFun p) := hw.symm ▸ hp.2
  obtain ⟨hr, -⟩ := rate_mem (zSq (ballFun p))
  have ho : 0 < oldWSq (ballFun p) :=
    (oldWSq_ballFun hp).symm ▸ lt_trans (by norm_num) hp.1
  have hi : ContDiffAt ℝ ∞ ballInv (ballFun p) := by
    have ho' : ContDiffAt ℝ ∞ oldWSq (ballFun p) :=
      contDiffAt_const.add ((contDiffAt_const.sub contDiff_zSq.2.contDiffAt).div
        (contDiff_rate.comp contDiff_zSq.1).contDiffAt (by linarith))
    have hf := (ho'.div contDiff_zSq.2.contDiffAt hx.ne').sqrt (div_ne_zero ho.ne' hx.ne')
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i <;> simp [ballInv]
    · exact (contDiff_coord 0).contDiffAt
    · exact (contDiff_coord 1).contDiffAt
    · exact hf.mul (contDiff_coord 2).contDiffAt
    · exact hf.mul (contDiff_coord 3).contDiffAt
  exact Manifold.bijective_mfderiv_of_leftInverse
    ((contDiffAt_ballFun hp).contMDiffAt.mdifferentiableAt (by simp))
    (hi.contMDiffAt.mdifferentiableAt (by simp))
    (mem_of_superset (isOpen_domain.mem_nhds hp) fun y hy => ballInv_ballFun hy) rfl

/-- The map of the handle is smooth. -/
theorem contDiff_handleFun : ContDiff ℝ ∞ handleFun := by
  have hb : ContDiff ℝ ∞ fun q : ℂ × ℂ => ‖q.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
  have hd : ContDiff ℝ ∞ fun q : ℂ × ℂ => 4 + 5 * ‖q.2‖ ^ 2 :=
    contDiff_const.add (contDiff_const.mul hb)
  have hd0 : ∀ q : ℂ × ℂ, (0 : ℝ) < 4 + 5 * ‖q.2‖ ^ 2 := fun q => by positivity
  have hs : ContDiff ℝ ∞ handleZSq := hb.div hd fun q => (hd0 q).ne'
  have hr : ContDiff ℝ ∞ fun q : ℂ × ℂ => (√(4 + 5 * ‖q.2‖ ^ 2))⁻¹ :=
    (hd.sqrt fun q => (hd0 q).ne').inv fun q => (Real.sqrt_pos.2 (hd0 q)).ne'
  have hf : ContDiff ℝ ∞ fun q : ℂ × ℂ => √(face (handleZSq q)) :=
    (contDiff_face.comp hs).sqrt fun q => (face_pos (handleZSq_bounds q).1).ne'
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [handleFun]
  · exact hr.mul (Complex.reCLM.contDiff.comp contDiff_snd)
  · exact hr.mul (Complex.imCLM.contDiff.comp contDiff_snd)
  · exact hf.mul (Complex.reCLM.contDiff.comp contDiff_fst)
  · exact hf.mul (Complex.imCLM.contDiff.comp contDiff_fst)

/-- The differential of the map of the handle is bijective. -/
theorem bijective_mfderiv_handleFun (q : ℂ × ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) handleFun q) := by
  have h0 : (0 : ℝ) < 1 - 5 * zSq (handleFun q) := by
    rw [zSq_handleFun]
    linarith [(handleZSq_bounds q).2.1]
  have hf : 0 < face (zSq (handleFun q)) := face_pos (sq_nonneg' _).1
  have hmk : ∀ i j : Fin 4, ContDiff ℝ ∞ fun x : E4 => (⟨x i, x j⟩ : ℂ) := fun i j => by
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_coord i).prodMk (contDiff_coord j))
  have hi : ContDiffAt ℝ ∞ handleInv (handleFun q) :=
    ((((contDiff_face.comp contDiff_zSq.1).contDiffAt.sqrt hf.ne').inv
      (Real.sqrt_pos.2 hf).ne').smul (hmk 2 3).contDiffAt).prodMk
    ((contDiffAt_const.div
      ((contDiffAt_const.sub (contDiffAt_const.mul contDiff_zSq.1.contDiffAt)).sqrt h0.ne')
      (Real.sqrt_pos.2 h0).ne').smul (hmk 0 1).contDiffAt)
  exact Manifold.bijective_mfderiv_of_leftInverse
    (contDiff_handleFun.contMDiff.mdifferentiableAt (by simp))
    (hi.contMDiffAt.mdifferentiableAt (by simp))
    (Eventually.of_forall handleInv_handleFun)
    (by rw [finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin])

/-! ### The gauge of the handlebody -/

/-- The gauge of the handlebody, homogeneous of degree two. -/
def gauge (x : E4) : ℝ := max (9 / 4 * wSq x) (min (9 * zSq x) (18 * (zSq x - wSq x)))

/-- The gauge is continuous. -/
theorem continuous_gauge : Continuous gauge :=
  (continuous_const.mul HollowTorus.continuous_wSq).max
    ((continuous_const.mul HollowTorus.continuous_zSq).min
      (continuous_const.mul (HollowTorus.continuous_zSq.sub HollowTorus.continuous_wSq)))

/-- The gauge is homogeneous. -/
theorem gauge_smul (c : ℝ) (x : E4) : gauge (c • x) = c ^ 2 * gauge x := by
  have hz : zSq (c • x) = c ^ 2 * zSq x := by simp [zSq]; ring
  have hw : wSq (c • x) = c ^ 2 * wSq x := by simp [wSq]; ring
  rw [gauge, gauge, hz, hw, mul_max_of_nonneg _ _ (sq_nonneg c),
    mul_min_of_nonneg _ _ (sq_nonneg c)]
  ring_nf

/-- The gauge is comparable with the square of the norm. -/
theorem gauge_bounds (x : E4) : ‖x‖ ^ 2 / 2 ≤ gauge x ∧ gauge x ≤ 9 * ‖x‖ ^ 2 := by
  obtain ⟨hz, hw⟩ := sq_nonneg' x
  rw [HollowTorus.norm_sq]
  refine ⟨?_, max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩
  rcases le_total (zSq x) (2 * wSq x) with h | h
  · exact le_max_of_le_left (by linarith)
  · rcases min_choice (9 * zSq x) (18 * (zSq x - wSq x)) with e | e <;>
      exact le_max_of_le_right (by rw [e]; linarith)

/-- The handlebody is the sublevel set of the gauge. -/
theorem gauge_le_one_iff (x : E4) :
    gauge x ≤ 1 ↔ wSq x ≤ 4 / 9 ∧ (zSq x ≤ 1 / 9 ∨ zSq x - wSq x ≤ 1 / 18) := by
  rw [gauge, max_le_iff, min_le_iff]
  constructor <;> rintro ⟨h1, h2 | h2⟩
  exacts [⟨by linarith, Or.inl (by linarith)⟩, ⟨by linarith, Or.inr (by linarith)⟩,
    ⟨by linarith, Or.inl (by linarith)⟩, ⟨by linarith, Or.inr (by linarith)⟩]

/-- The boundary of the handlebody is the level set of the gauge. -/
theorem one_le_gauge_iff (x : E4) :
    1 ≤ gauge x ↔ 4 / 9 ≤ wSq x ∨ (1 / 9 ≤ zSq x ∧ 1 / 18 ≤ zSq x - wSq x) := by
  rw [gauge, le_max_iff, le_min_iff]
  constructor <;> rintro (h | ⟨h1, h2⟩)
  exacts [Or.inl (by linarith), Or.inr ⟨by linarith, by linarith⟩, Or.inl (by linarith),
    Or.inr ⟨by linarith, by linarith⟩]

/-! ### The two charts of the sphere -/

/-- The sign of a chart. -/
def side (b : Bool) : ℝ := if b then 1 else -1

/-- The inverse of the stereographic projection from the pole `-side b`, as a vector. -/
def chartVec (b : Bool) (x : E4) : E5 :=
  (1 + ‖x‖ ^ 2)⁻¹ • !₂[2 * x 0, 2 * x 1, 2 * x 2, 2 * x 3, side b * (1 - ‖x‖ ^ 2)]

/-- The inverse of a stereographic projection stays on the sphere. -/
theorem norm_chartVec (b : Bool) (x : E4) : ‖chartVec b x‖ = 1 := by
  have h : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hb : side b ^ 2 = 1 := by cases b <;> simp [side]
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [chartVec, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg h.le, inv_pow]
  rw [inv_mul_eq_one₀ (by positivity)]
  conv_rhs => rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_five, mul_pow, hb]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  ring

/-- The chart `true` around the north pole and the chart `false` around the south pole. -/
def chart (b : Bool) (x : E4) : sphere (0 : E5) 1 :=
  ⟨chartVec b x, mem_sphere_zero_iff_norm.2 (norm_chartVec b x)⟩

/-- The stereographic projection from the pole `-side b`. -/
def chartFun (b : Bool) (y : sphere (0 : E5) 1) : E4 :=
  (1 + side b * (y : E5) 4)⁻¹ • !₂[(y : E5) 0, (y : E5) 1, (y : E5) 2, (y : E5) 3]

/-- The last coordinate of a chart. -/
theorem one_add_side_mul_chart (b : Bool) (x : E4) :
    1 + side b * (chart b x : E5) 4 = 2 / (1 + ‖x‖ ^ 2) := by
  have h : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hb : side b * side b = 1 := by cases b <;> simp [side]
  show 1 + side b * chartVec b x 4 = _
  simp [chartVec]
  field_simp
  linear_combination (1 - ‖x‖ ^ 2) * hb

/-- The projection undoes the chart. -/
theorem chartFun_chart (b : Bool) (x : E4) : chartFun b (chart b x) = x := by
  have h : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  rw [chartFun, one_add_side_mul_chart]
  ext i
  fin_cases i <;> simp [chart, chartVec] <;> field_simp

/-- The chart undoes the projection. -/
theorem chart_chartFun (b : Bool) {y : sphere (0 : E5) 1} (hy : 1 + side b * (y : E5) 4 ≠ 0) :
    chart b (chartFun b y) = y := by
  have hs := mem_sphere_zero_iff_norm.1 y.2
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_five] at hs
  have hb : side b * side b = 1 := by cases b <;> simp [side]
  have hpos : 0 < 1 + side b * (y : E5) 4 := by
    refine lt_of_le_of_ne ?_ (Ne.symm hy)
    nlinarith [sq_nonneg (1 + side b * (y : E5) 4), sq_nonneg ((y : E5) 0),
      sq_nonneg ((y : E5) 1), sq_nonneg ((y : E5) 2), sq_nonneg ((y : E5) 3)]
  have hn : 1 + ‖chartFun b y‖ ^ 2 = 2 / (1 + side b * (y : E5) 4) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp [chartFun]
    field_simp
    linear_combination hs + (y : E5) 4 ^ 2 * hb
  have hn' : 1 - ‖chartFun b y‖ ^ 2 =
      2 * (side b * (y : E5) 4) / (1 + side b * (y : E5) 4) := by
    rw [show 1 - ‖chartFun b y‖ ^ 2 = 2 - (1 + ‖chartFun b y‖ ^ 2) by ring, hn]
    field_simp
    ring
  refine Subtype.ext ?_
  show chartVec b (chartFun b y) = _
  rw [chartVec, hn, hn']
  ext i
  fin_cases i <;> simp [chartFun] <;> field_simp
  linear_combination (y : E5) 4 * hb

/-- The charts are smooth. -/
theorem contMDiff_chart (b : Bool) : ContMDiff (𝓡 4) (𝓡 4) ∞ (chart b) := by
  have h : ContDiff ℝ ∞ (chartVec b) := by
    refine ((contDiff_const.add (contDiff_norm_sq ℝ)).inv fun x => by positivity).smul ?_
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp
    · exact contDiff_const.mul (contDiff_coord 0)
    · exact contDiff_const.mul (contDiff_coord 1)
    · exact contDiff_const.mul (contDiff_coord 2)
    · exact contDiff_const.mul (contDiff_coord 3)
    · exact contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))
  exact h.contMDiff.codRestrict_sphere _

/-- A projection is smooth off its pole. -/
theorem contMDiffAt_chartFun (b : Bool) {y : sphere (0 : E5) 1}
    (hy : 1 + side b * (y : E5) 4 ≠ 0) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (chartFun b) y := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun y : E5 => y i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5) i).contDiff
  have h : ContDiffAt ℝ ∞ (fun y : E5 => (1 + side b * y 4)⁻¹ • (!₂[y 0, y 1, y 2, y 3] : E4))
      (y : E5) := by
    refine ((contDiffAt_const.add (contDiffAt_const.mul (hc 4).contDiffAt)).inv hy).smul ?_
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i <;> simp <;> exact (hc _).contDiffAt
  exact h.contMDiffAt.comp y contMDiff_coe_sphere.contMDiffAt

/-- The differential of a chart is bijective. -/
theorem bijective_mfderiv_chart (b : Bool) (x : E4) :
    Bijective (mfderiv (𝓡 4) (𝓡 4) (chart b) x) := by
  refine Manifold.bijective_mfderiv_of_leftInverse ((contMDiff_chart b).mdifferentiableAt (by simp))
    ((contMDiffAt_chartFun b ?_).mdifferentiableAt (by simp))
    (Eventually.of_forall (chartFun_chart b)) rfl
  rw [one_add_side_mul_chart]
  positivity

/-- The image of an open set in a chart is open. -/
theorem isOpen_image_chart (b : Bool) {U : Set E4} (hU : IsOpen U) : IsOpen (chart b '' U) := by
  have hV : IsOpen {y : sphere (0 : E5) 1 | 1 + side b * (y : E5) 4 ≠ 0} :=
    isOpen_ne_fun (continuous_const.add (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5) 4).continuous.comp continuous_subtype_val)))
      continuous_const
  have hc : ContinuousOn (chartFun b) {y : sphere (0 : E5) 1 | 1 + side b * (y : E5) 4 ≠ 0} :=
    fun y hy => (contMDiffAt_chartFun b hy).continuousAt.continuousWithinAt
  have he : chart b '' U =
      {y : sphere (0 : E5) 1 | 1 + side b * (y : E5) 4 ≠ 0} ∩ chartFun b ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, by rwa [mem_preimage, chartFun_chart]⟩
      show _ ≠ (0 : ℝ)
      rw [one_add_side_mul_chart]
      positivity
    · rintro ⟨hy, hy'⟩
      exact ⟨_, hy', chart_chartFun b hy⟩
  rw [he]
  exact hc.isOpen_inter_preimage hV hU

/-- The two charts differ by the inversion. -/
theorem chart_false_inversion {x : E4} (hx : x ≠ 0) :
    chart false ((‖x‖ ^ 2)⁻¹ • x) = chart true x := by
  have h : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hn : ‖(‖x‖ ^ 2)⁻¹ • x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, pow_two (‖x‖ ^ 2)⁻¹, mul_assoc,
      inv_mul_cancel₀ h, mul_one]
  refine Subtype.ext ?_
  show chartVec false _ = chartVec true x
  rw [chartVec, chartVec, hn]
  ext i
  fin_cases i <;> simp [side] <;> field_simp <;> ring

/-- The centre of one chart is not in the other. -/
theorem chart_false_ne_chart_true_zero (y : E4) : chart false y ≠ chart true 0 := fun h => by
  have h1 := one_add_side_mul_chart false y
  rw [h] at h1
  have h2 : (chart true 0 : E5) 4 = 1 := by
    show chartVec true 0 4 = 1
    simp [chartVec, side]
  rw [h2, show side false = -1 from rfl] at h1
  have : (0 : ℝ) < 2 / (1 + ‖y‖ ^ 2) := by positivity
  linarith

/-- Every point of the sphere is in the south chart or is the centre of the north chart. -/
theorem chart_cases (y : sphere (0 : E5) 1) : (∃ x, chart false x = y) ∨ y = chart true 0 := by
  by_cases hy : 1 + side false * (y : E5) 4 = 0
  · refine Or.inr ?_
    have h4 : (y : E5) 4 = 1 := by
      rw [show side false = -1 from rfl] at hy
      linarith
    have hs := mem_sphere_zero_iff_norm.1 y.2
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_five, h4] at hs
    refine Subtype.ext (PiLp.ext fun i => ?_)
    show (y : E5) i = chartVec true 0 i
    fin_cases i <;> simp [chartVec, side, h4] <;> nlinarith
  · exact Or.inl ⟨_, chart_chartFun false hy⟩

/-! ### The tube of the handle -/

open Knot.SphereTube in
/-- The map of the attaching region of the handle. -/
theorem hopfTube_one_eq (a : Circle) (b : ℂ) :
    ((Kirby.hopfTube 0 1 (Complex.arg (a : ℂ), b) : sphere (0 : E4) 1) : E4) =
      !₂[(√(4 + 5 * ‖b‖ ^ 2))⁻¹ * b.re, (√(4 + 5 * ‖b‖ ^ 2))⁻¹ * b.im,
        √(1 - ‖b‖ ^ 2 / (4 + 5 * ‖b‖ ^ 2)) * (a : ℂ).re,
        √(1 - ‖b‖ ^ 2 / (4 + 5 * ‖b‖ ^ 2)) * (a : ℂ).im] := by
  show Kirby.hopfTubeFun 0 1 _ = _
  rw [Kirby.hopfTubeFun_one]
  set v := OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) b with hv
  have hb : (0 : ℝ) < 1 + ‖b‖ ^ 2 := by positivity
  have hd : (0 : ℝ) < 4 + 5 * ‖b‖ ^ 2 := by positivity
  have hve : v = (1 / 2 * (√(1 + ‖b‖ ^ 2))⁻¹) • b := by
    rw [hv, OpenPartialHomeomorph.univBall, dif_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall_apply,
      Complex.real_smul, mul_assoc]
  have hrho : (rho (Complex.arg (a : ℂ), v))⁻¹ =
      √(1 - ‖b‖ ^ 2 / (4 + 5 * ‖b‖ ^ 2)) := by
    rw [rho, ← Real.sqrt_inv]
    congr 1
    rw [hve, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hb.le]
    field_simp
    ring
  have hsq : √(1 - ‖b‖ ^ 2 / (4 + 5 * ‖b‖ ^ 2)) * (1 / 2 * (√(1 + ‖b‖ ^ 2))⁻¹) =
      (√(4 + 5 * ‖b‖ ^ 2))⁻¹ := by
    rw [show 1 - ‖b‖ ^ 2 / (4 + 5 * ‖b‖ ^ 2) = 2 ^ 2 * (1 + ‖b‖ ^ 2) / (4 + 5 * ‖b‖ ^ 2) by
      field_simp; ring]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have := (Real.sqrt_pos.2 hb).ne'
    have := (Real.sqrt_pos.2 hd).ne'
    field_simp
  have e1 : Real.cos (Complex.arg (a : ℂ)) = (a : ℂ).re := by
    rw [Complex.cos_arg (Circle.coe_ne_zero a), Circle.norm_coe, div_one]
  have e2 : Real.sin (Complex.arg (a : ℂ)) = (a : ℂ).im := by
    rw [Complex.sin_arg, Circle.norm_coe, div_one]
  obtain ⟨h0, h1, h2, h3⟩ := Kirby.coTubeFun_apply (Complex.arg (a : ℂ), v)
  rw [hrho] at h0 h1 h2 h3
  ext i
  fin_cases i
  · show Kirby.coTubeFun _ 0 = _
    rw [h0, hve, Complex.smul_re, ← smul_eq_mul, smul_smul, hsq]
    simp
  · show Kirby.coTubeFun _ 1 = _
    rw [h1, hve, Complex.smul_im, ← smul_eq_mul, smul_smul, hsq]
    simp
  · show Kirby.coTubeFun _ 2 = _
    rw [h2, e1]
    simp
  · show Kirby.coTubeFun _ 3 = _
    rw [h3, e2]
    simp

/-- The attaching map of the handle. -/
def attach (_ : Fin 1) : Circle × closedBall (0 : ℂ) 1 → sphere (0 : E4) 1 :=
  Kirby.attachingMap (Kirby.hopfTube 0) 1

/-- The attaching map in coordinates. -/
theorem coe_attach (i : Fin 1) (a : Circle) (b : closedBall (0 : ℂ) 1) :
    ((attach i (a, b) : sphere (0 : E4) 1) : E4) =
      !₂[(√(4 + 5 * ‖(b : ℂ)‖ ^ 2))⁻¹ * (b : ℂ).re, (√(4 + 5 * ‖(b : ℂ)‖ ^ 2))⁻¹ * (b : ℂ).im,
        √(1 - handleZSq ((a : ℂ), (b : ℂ))) * (a : ℂ).re,
        √(1 - handleZSq ((a : ℂ), (b : ℂ))) * (a : ℂ).im] :=
  hopfTube_one_eq a b

/-- The squared radii of the attaching region. -/
theorem sq_attach (i : Fin 1) (a : Circle) (b : closedBall (0 : ℂ) 1) :
    zSq (attach i (a, b) : E4) = handleZSq ((a : ℂ), (b : ℂ)) ∧
      wSq (attach i (a, b) : E4) = 1 - handleZSq ((a : ℂ), (b : ℂ)) := by
  have hs := handleZSq_bounds ((a : ℂ), (b : ℂ))
  have h : (0 : ℝ) < 4 + 5 * ‖(b : ℂ)‖ ^ 2 := by positivity
  have e : (b : ℂ).re ^ 2 + (b : ℂ).im ^ 2 = ‖(b : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have ea : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe a
    rw [Complex.normSq_apply] at this
    linarith [sq (a : ℂ).re, sq (a : ℂ).im]
  rw [coe_attach]
  constructor
  · simp [zSq, mul_pow, Real.sq_sqrt h.le, ← mul_add, e, handleZSq]
    ring
  · have h1 : 0 ≤ 1 - handleZSq ((a : ℂ), (b : ℂ)) := by linarith [hs.2.1]
    simp [wSq, mul_pow, Real.sq_sqrt h1, ← mul_add, ea]

/-- The attaching region lies in the hollow ball. -/
theorem attach_mem (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) :
    (attach i p : E4) ∈ Kirby.hollowBall {0} √(1 / 2) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨h1, h2⟩ := sq_attach i a b
  rw [HollowTorus.mem_hollowBall_iff, h1, h2]
  refine ⟨by linarith, ?_⟩
  linarith [(handleZSq_bounds ((a : ℂ), (b : ℂ))).2.1]

/-- The handle is glued to the image of the hollow ball. -/
theorem ballFun_attach (i : Fin 1) (a : Circle) (b : closedBall (0 : ℂ) 1) :
    ballFun (attach i (a, b) : E4) = handleFun ((a : ℂ), (b : ℂ)) := by
  obtain ⟨h1, h2⟩ := sq_attach i a b
  obtain ⟨hs0, hs1, -, -⟩ := handleZSq_bounds ((a : ℂ), (b : ℂ))
  have hn : newWSq (attach i (a, b) : E4) = face (handleZSq ((a : ℂ), (b : ℂ))) := by
    rw [newWSq, h1, h2, face]
    ring
  have hf : factor (attach i (a, b) : E4) * √(1 - handleZSq ((a : ℂ), (b : ℂ))) =
      √(face (handleZSq ((a : ℂ), (b : ℂ)))) := by
    have hpos := face_pos hs0
    rw [factor, hn, h2, max_eq_left hpos.le, max_eq_left (by linarith), ← Real.sqrt_mul
      (div_nonneg hpos.le (by linarith)), div_mul_cancel₀ _ (by linarith)]
  have e := coe_attach i a b
  rw [ballFun, handleFun]
  ext j
  fin_cases j <;> rw [e] <;> simp <;> rw [← e, ← mul_assoc, hf]

/-- The attaching map is injective. -/
theorem attach_injective (i j : Fin 1) (p q : Circle × closedBall (0 : ℂ) 1)
    (h : attach i p = attach j q) : i = j ∧ p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  have e := congrArg handleInv
    ((ballFun_attach i a b).symm.trans ((congrArg (fun x : sphere (0 : E4) 1 => ballFun x) h).trans
      (ballFun_attach j a' b')))
  rw [handleInv_handleFun, handleInv_handleFun] at e
  exact ⟨Subsingleton.elim i j, Prod.ext (Subtype.ext (Prod.mk.inj e).1)
    (Subtype.ext (Prod.mk.inj e).2)⟩

/-- The free part of the sphere is where the first radius is at least that of the handle. -/
theorem mem_exterior_attach_iff {x : sphere (0 : E4) 1}
    (hx : (x : E4) ∈ Kirby.hollowBall {0} √(1 / 2)) :
    x ∈ Kirby.Trace.exterior attach ↔ 1 / 9 ≤ zSq (x : E4) := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨-, hle, hw, -⟩ := mem_domain hx
    have hn : zSq (x : E4) + wSq (x : E4) = 1 := by
      rw [← HollowTorus.norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
    have hd : (0 : ℝ) < 1 - 5 * zSq (x : E4) := by linarith
    set b : ℂ := (2 / √(1 - 5 * zSq (x : E4))) • (⟨(x : E4) 0, (x : E4) 1⟩ : ℂ)
    have hb : ‖b‖ ^ 2 = 4 * zSq (x : E4) / (1 - 5 * zSq (x : E4)) := by
      rw [norm_smul, mul_pow, sq_norm_mk, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt hd.le, zSq]
      ring
    have hb1 : ‖b‖ < 1 := by
      refine (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_
      rw [hb, div_lt_one hd]
      linarith
    set u : ℂ := (√(wSq (x : E4)))⁻¹ • (⟨(x : E4) 2, (x : E4) 3⟩ : ℂ)
    have hwpos : 0 < wSq (x : E4) := by linarith
    have hu : ‖u‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [norm_smul, mul_pow, sq_norm_mk, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
        Real.sq_sqrt hwpos.le]
      exact inv_mul_cancel₀ hwpos.ne'
    refine h 0 ⟨u, mem_sphere_zero_iff_norm.2 hu⟩ ⟨b, mem_closedBall_zero_iff.2 hb1.le⟩ hb1
      (Subtype.ext ?_)
    have h5 : 1 - zSq (x : E4) * 5 ≠ 0 := by linarith
    have hd' : 4 + 5 * ‖b‖ ^ 2 = 2 ^ 2 / (1 - 5 * zSq (x : E4)) := by
      rw [hb]
      field_simp
      ring
    have hs : ∀ a : ℂ, handleZSq (a, b) = zSq (x : E4) := fun a => by
      rw [handleZSq, hd', hb]
      field_simp
      ring
    have := (Real.sqrt_pos.2 hd).ne'
    have := (Real.sqrt_pos.2 hwpos).ne'
    refine (coe_attach 0 _ _).trans ?_
    simp only [hs, hd', Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), show 1 - zSq (x : E4) = wSq (x : E4) by linarith]
    ext i
    fin_cases i <;> simp [b, u, Complex.real_smul] <;> field_simp
  · intro hs i a b hb e
    rw [← e, (sq_attach i a b).1] at hs
    linarith [(handleZSq_bounds ((a : ℂ), (b : ℂ))).2.2.2 hs]

/-- The angle of the moving parallel. -/
def framingAngle (u : ℝ) : ℝ := (1 - u) * Real.arcsin (1 / 3) + u * (Real.pi / 4)

/-- The core and the parallel of the handle, the parallel moving out to the radius `1/√2`. -/
def framingFamily (u : ℝ) (i : Fin 2) (t : ℝ) : E4 :=
  Knot.torusPoint (if i = 0 then 0 else Real.sin (framingAngle u))
    (if i = 0 then 1 else Real.cos (framingAngle u)) 0 t

/-- During the motion the parallel avoids both axes. -/
theorem framingAngle_bounds {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < Real.sin (framingAngle u) ∧ 0 < Real.cos (framingAngle u) := by
  have h1 : 0 < Real.arcsin (1 / 3) := Real.arcsin_pos.2 (by norm_num)
  have h2 : Real.arcsin (1 / 3) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 (by norm_num)
  have hpi := Real.pi_pos
  have hpos : 0 < framingAngle u ∧ framingAngle u < Real.pi / 2 := by
    constructor <;> unfold framingAngle <;> nlinarith [hu.1, hu.2]
  exact ⟨Real.sin_pos_of_pos_of_lt_pi hpos.1 (by linarith),
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hpos.2⟩⟩

/-- The handle has framing `0`. -/
theorem sphereLinkingNumber_hopfTube_one :
    ((Kirby.hopfTube 0).corePair 1).sphereLinkingNumber 0 1 = 0 := by
  have hiso : ((Kirby.hopfTube 0).corePair 1).IsotopicB
      (((Knot.SphereTube.tube 0).corePair 0).rotate Manifold.swapPairs) := by
    refine Knot.Link.isotopic_of_sphereCurveFamily _ _ framingFamily (fun i => ?_)
      (fun u hu i t => Knot.torusPoint.mem_sphere _ _ ?_) (fun u _ i t => ?_)
      (fun u hu i t => Knot.torusPoint.deriv_ne_zero (hasDerivAt_const t (0 : ℝ))
        (hasDerivAt_id t) (Or.inr ?_)) (fun u hu i j s t h => ?_) (fun i t => ?_) fun i t => ?_
    · unfold framingFamily
      have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => framingAngle p.1 := by
        unfold framingAngle
        fun_prop
      refine Knot.torusPoint.contDiff ?_ ?_ contDiff_const contDiff_snd
      · split_ifs
        · exact contDiff_const
        · exact Real.contDiff_sin.comp ha
      · split_ifs
        · exact contDiff_const
        · exact Real.contDiff_cos.comp ha
    · split_ifs
      · norm_num
      · exact Real.sin_sq_add_cos_sq _
    · simp only [framingFamily, Knot.torusPoint, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · rw [mul_one]
      split_ifs
      · exact one_ne_zero
      · exact (framingAngle_bounds hu).2.ne'
    · obtain ⟨hpos, hcos⟩ := framingAngle_bounds hu
      have h0 : (if i = 0 then (0 : ℝ) else Real.sin (framingAngle u)) =
          if j = 0 then (0 : ℝ) else Real.sin (framingAngle u) := by
        have := congrFun (congrArg (⇑) h) 0
        simpa [framingFamily] using this
      have hij : i = j := by
        revert h0
        fin_cases i <;> fin_cases j <;> simp <;> linarith
      subst hij
      refine ⟨rfl, ?_⟩
      rcases (Knot.torusPoint.eq_iff.1 h).2 with h1 | h1
      · split_ifs at h1
        · exact absurd h1 one_ne_zero
        · exact absurd h1 hcos.ne'
      · exact h1
    · revert i
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · rw [Knot.Tube.corePair_zero, Kirby.coe_complexHopf_one, Knot.euclidean_four_ext_iff]
        simp [framingFamily]
      · rw [Knot.Tube.corePair_one]
        show framingFamily 0 1 t = Kirby.hopfTubeFun 0 1 (t, 1)
        rw [Kirby.hopfTubeFun_one]
        set v := OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) 1 with hv
        have hve : v = ((1 / 2 * (√2)⁻¹ : ℝ) : ℂ) := by
          rw [hv, OpenPartialHomeomorph.univBall, dif_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall_apply,
            Complex.real_smul]
          norm_num
        have hrho : (Knot.SphereTube.rho (t, v))⁻¹ = √(8 / 9) := by
          rw [Knot.SphereTube.rho, ← Real.sqrt_inv, hve, Complex.norm_real, Real.norm_eq_abs,
            sq_abs, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        obtain ⟨h0, h1, h2, h3⟩ := Kirby.coTubeFun_apply (t, v)
        rw [hrho] at h0 h1 h2 h3
        have hc : Real.cos (Real.arcsin (1 / 3)) = √(8 / 9) := by
          rw [Real.cos_arcsin]
          norm_num
        have hz : (1 : ℝ) / 3 = √(8 / 9) * (1 / 2 * (√2)⁻¹) := by
          rw [show (8 : ℝ) / 9 = (2 / 3) ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
          field_simp
        have hsin : Real.sin (Real.arcsin (1 / 3)) = 1 / 3 :=
          Real.sin_arcsin (by norm_num) (by norm_num)
        rw [hve] at h0 h1 h2 h3 ⊢
        simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero] at h0 h1
        rw [← hz] at h0
        rw [Knot.euclidean_four_ext_iff, h0, h1, h2, h3]
        simp only [framingFamily, Knot.torusPoint, framingAngle, sub_zero, one_mul, zero_mul,
          add_zero, if_neg (by decide : ¬(1 : Fin 2) = 0), hsin, hc]
        simp
    · revert i
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · rw [Knot.Link.coe_rotate_apply, Knot.Tube.corePair_zero, Knot.SphereTube.coe_greatCircle,
          Manifold.swapPairs_apply, Knot.euclidean_four_ext_iff]
        simp [framingFamily]
      · rw [Knot.Link.coe_rotate_apply, Knot.Tube.corePair_one]
        show framingFamily 1 1 t = Manifold.swapPairs (Knot.SphereTube.tubeFun 0 (t, 1))
        rw [Knot.SphereTube.tubeFun, Manifold.swapPairs_apply, Knot.euclidean_four_ext_iff]
        have h2 : (√2)⁻¹ = √2 / 2 := by
          rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity : (√2 : ℝ) ≠ 0)]
          exact Real.mul_self_sqrt (by norm_num)
        simp [framingFamily, framingAngle, Knot.SphereTube.rho, Knot.SphereTube.twist,
          one_add_one_eq_two, h2]
  rw [hiso.sphereLinkingNumber_eq 0 1,
      ← (Kirby.isotopic_rotate_swapPairs _).sphereLinkingNumber_eq 0 1,
    Knot.SphereTube.sphereLinkingNumber_corePair_tube]

/-! ### The presented sphere -/

/-- The maps of the pieces before gluing. -/
def preMap : closedBall (0 : E4) 1 ⊕ Fin 1 × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 →
    sphere (0 : E5) 1 :=
  Sum.elim (fun p => chart true (ballFun p))
    fun q => chart true (handleFun ((q.2.1 : ℂ), (q.2.2 : ℂ)))

/-- The map of the trace. -/
def traceMap : Kirby.Trace attach → sphere (0 : E5) 1 :=
  Quot.lift preMap fun x y h => by
    obtain ⟨i, a, b, rfl, rfl⟩ := h
    exact congrArg (chart true) (ballFun_attach i a b)

/-- The map of the trace is continuous. -/
theorem continuous_traceMap : Continuous traceMap := by
  refine (Kirby.Trace.isQuotientMap_mk attach).continuous_iff.2 ?_
  have hc := (contMDiff_chart true).continuous
  exact Continuous.sumElim (hc.comp (continuous_ballFun.comp continuous_subtype_val))
    (hc.comp (contDiff_handleFun.continuous.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))

/-- The map of the trace on the ball. -/
theorem traceMap_ball (p : closedBall (0 : E4) 1) :
    traceMap (Kirby.Trace.ball attach p) = chart true (ballFun p) := rfl

/-- The map of the trace on the handle. -/
theorem traceMap_handle (i : Fin 1) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    traceMap (Kirby.Trace.handle attach i q) =
      chart true (handleFun ((q.1 : ℂ), (q.2 : ℂ))) := rfl

/-- A point of the hollowed trace is a point of the hollow ball or of the handle. -/
theorem hollow_cases (x : Kirby.Trace attach) (hx : x ∈ Kirby.Trace.hollow attach {0} √(1 / 2)) :
    (∃ p : closedBall (0 : E4) 1, (p : E4) ∈ Kirby.hollowBall {0} √(1 / 2) ∧
      Kirby.Trace.ball attach p = x) ∨
    ∃ i q, Kirby.Trace.handle attach i q = x := by
  rcases Kirby.Trace.exists_ball_or_handle attach x with ⟨p, hp⟩ | h
  · exact Or.inl ⟨p, hx p hp, hp⟩
  · exact Or.inr h

/-- Chart points are equal only for equal coordinates. -/
theorem chart_injective (b : Bool) : Injective (chart b) :=
  LeftInverse.injective (chartFun_chart b)

/-- A point of the ball and a point of the handle have the same image only when glued. -/
theorem ball_eq_handle {p : closedBall (0 : E4) 1}
    (hp : (p : E4) ∈ Kirby.hollowBall {0} √(1 / 2)) {i : Fin 1}
    {q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1}
    (h : ballFun p = handleFun ((q.1 : ℂ), (q.2 : ℂ))) :
    Kirby.Trace.ball attach p = Kirby.Trace.handle attach i q := by
  obtain ⟨hd, -, -, -, hface, -⟩ := mem_domain hp
  have hz := congrArg zSq h
  rw [zSq_ballFun, zSq_handleFun] at hz
  have hw := congrArg wSq h
  rw [wSq_ballFun hd.1.le hd.2.le, wSq_handleFun, ← hz] at hw
  have hpos := face_pos (sq_nonneg' (p : E4)).1
  have ha : ‖(q.1 : ℂ)‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 q.1.2) ?_
    by_contra hlt
    push Not at hlt
    have := (sq_lt_one_iff₀ (norm_nonneg _)).2 hlt
    nlinarith [show ‖((q.1 : ℂ), (q.2 : ℂ)).1‖ = ‖(q.1 : ℂ)‖ from rfl]
  refine (Kirby.Trace.ball_eq_handle_iff_exists attach).2 ⟨ha, ?_⟩
  have e := (ballFun_attach i ⟨q.1, mem_sphere_zero_iff_norm.2 ha⟩ q.2).trans h.symm
  have e' := congrArg ballInv e
  rw [ballInv_ballFun (mem_domain (attach_mem i _)).1, ballInv_ballFun hd] at e'
  exact e'.symm

/-- The map of the trace is injective on the hollowed trace. -/
theorem injOn_traceMap : InjOn traceMap (Kirby.Trace.hollow attach {0} √(1 / 2)) := by
  intro x hx y hy h
  rcases hollow_cases x hx with ⟨p, hp, rfl⟩ | ⟨i, q, rfl⟩ <;>
    rcases hollow_cases y hy with ⟨p', hp', rfl⟩ | ⟨j, q', rfl⟩
  · have e := congrArg ballInv (chart_injective true h)
    rw [ballInv_ballFun (mem_domain hp).1, ballInv_ballFun (mem_domain hp').1] at e
    rw [Subtype.ext e]
  · exact ball_eq_handle hp (chart_injective true h)
  · exact (ball_eq_handle hp' (chart_injective true h).symm).symm
  · have e := congrArg handleInv (chart_injective true h)
    rw [handleInv_handleFun, handleInv_handleFun] at e
    rw [Subsingleton.elim i j, show q = q' from Prod.ext (Subtype.ext (Prod.mk.inj e).1)
      (Subtype.ext (Prod.mk.inj e).2)]

/-- The image of the hollowed trace is the handlebody of the gauge. -/
theorem image_traceMap :
    traceMap '' Kirby.Trace.hollow attach {0} √(1 / 2) = chart true '' {x | gauge x ≤ 1} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hollow_cases x hx with ⟨p, hp, rfl⟩ | ⟨i, q, rfl⟩
    · refine ⟨ballFun p, (gauge_le_one_iff _).2 ?_, rfl⟩
      obtain ⟨hd, -, -, -, hface, hle⟩ := mem_domain hp
      rw [wSq_ballFun hd.1.le hd.2.le, zSq_ballFun]
      refine ⟨hle, ?_⟩
      rcases le_total (zSq (p : E4)) (1 / 9) with hs | hs
      · exact Or.inl hs
      · rw [face_eq hs] at hface
        exact Or.inr (by linarith)
    · refine ⟨handleFun ((q.1 : ℂ), (q.2 : ℂ)), (gauge_le_one_iff _).2 ?_, rfl⟩
      obtain ⟨hs0, hs5, hs, -⟩ := handleZSq_bounds ((q.1 : ℂ), (q.2 : ℂ))
      have ha : ‖(q.1 : ℂ)‖ ^ 2 ≤ 1 :=
        (sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 q.1.2)
      have hf := face_le (s := handleZSq ((q.1 : ℂ), (q.2 : ℂ))) (by linarith)
      have hpos := face_pos hs0
      rw [wSq_handleFun, zSq_handleFun]
      exact ⟨by nlinarith, Or.inl (hs (mem_closedBall_zero_iff.1 q.2.2))⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hw, hz⟩ := (gauge_le_one_iff x).1 hx
    by_cases hface : face (zSq x) ≤ wSq x
    · obtain ⟨p, hp, rfl⟩ := exists_ballFun_eq hface hw
      exact ⟨Kirby.Trace.ball attach ⟨p, mem_closedBall_zero_iff.2 hp.1⟩,
        (Kirby.Trace.ball_mem_hollow_iff attach _ _ _).2 hp, rfl⟩
    · push Not at hface
      have hs : zSq x ≤ 1 / 9 := by
        by_contra hlt
        push Not at hlt
        rw [face_eq hlt.le] at hface
        rcases hz with h | h <;> linarith
      have hfi := handleFun_handleInv (x := x) (by linarith)
      have e1 : zSq x = handleZSq (handleInv x) :=
        (congrArg zSq hfi).symm.trans (zSq_handleFun _)
      have e2 : wSq x = face (handleZSq (handleInv x)) * ‖(handleInv x).1‖ ^ 2 :=
        (congrArg wSq hfi).symm.trans (wSq_handleFun _)
      have ha : ‖(handleInv x).1‖ ≤ 1 := by
        refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
        rw [e2, e1] at hface
        nlinarith [face_pos (handleZSq_bounds (handleInv x)).1]
      have hb : ‖(handleInv x).2‖ ≤ 1 := by
        by_contra hlt
        push Not at hlt
        obtain ⟨-, -, -, h9⟩ := handleZSq_bounds (handleInv x)
        have h := (sq_lt_sq₀ zero_le_one (norm_nonneg _)).2 hlt
        rw [e1, handleZSq, div_le_iff₀ (by positivity)] at hs
        nlinarith
      refine ⟨Kirby.Trace.handle attach 0
        (⟨_, mem_closedBall_zero_iff.2 ha⟩, ⟨_, mem_closedBall_zero_iff.2 hb⟩), ?_, ?_⟩
      · intro p hp
        obtain ⟨ha', e⟩ := (Kirby.Trace.ball_eq_handle_iff_exists attach).1 hp
        exact e ▸ attach_mem _ _
      · show chart true (handleFun (handleInv x)) = _
        rw [hfi]

/-- The free part of the sphere goes to the boundary of the handlebody. -/
theorem one_le_gauge_ballFun {u : sphere (0 : E4) 1}
    (hu : (u : E4) ∈ Kirby.hollowBall {0} √(1 / 2)) (h : u ∈ Kirby.Trace.exterior attach) :
    1 ≤ gauge (ballFun u) := by
  obtain ⟨hd, -⟩ := mem_domain hu
  have hs := (mem_exterior_attach_iff hu).1 h
  have hn : zSq (u : E4) + wSq (u : E4) = 1 := by
    rw [← HollowTorus.norm_sq, mem_sphere_zero_iff_norm.1 u.2, one_pow]
  rw [one_le_gauge_iff, wSq_ballFun hd.1.le hd.2.le, zSq_ballFun, newWSq, rate_eq_one hs]
  exact Or.inr ⟨hs, by linarith⟩

/-- The rim of the handle goes to the boundary of the handlebody. -/
theorem one_le_gauge_handleFun {q : ℂ × ℂ} (ha : ‖q.1‖ ≤ 1) (hb : ‖q.2‖ = 1) :
    1 ≤ gauge (handleFun q) := by
  have hs : handleZSq q = 1 / 9 := by
    rw [handleZSq, hb]
    norm_num
  have ha' : ‖q.1‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 ha
  rw [one_le_gauge_iff, wSq_handleFun, zSq_handleFun, hs, face_eq le_rfl]
  exact Or.inr ⟨le_rfl, by linarith⟩

/-- The wall goes to the boundary of the handlebody. -/
theorem one_le_gauge_wall {p : E4} (hp : p ∈ Kirby.hollowBall {0} √(1 / 2))
    (hw : ‖Kirby.secondCoord p‖ = √(1 / 2)) : 1 ≤ gauge (ballFun p) := by
  obtain ⟨hd, -⟩ := mem_domain hp
  have hw' : wSq p = 1 / 2 := by
    rw [← HollowTorus.norm_secondCoord_sq, hw, Real.sq_sqrt (by norm_num)]
  rw [one_le_gauge_iff, wSq_ballFun hd.1.le hd.2.le, newWSq, hw']
  exact Or.inl (by linarith)

/-- A point of the hollow ball on the boundary of the handlebody is on the wall or on the free
part of the sphere. -/
theorem cases_of_one_le_gauge_ballFun {p : E4} (hp : p ∈ Kirby.hollowBall {0} √(1 / 2))
    (h : 1 ≤ gauge (ballFun p)) :
    ‖Kirby.secondCoord p‖ = √(1 / 2) ∨ ∃ hn : ‖p‖ = 1,
      (⟨p, mem_sphere_zero_iff_norm.2 hn⟩ : sphere (0 : E4) 1) ∈
        Kirby.Trace.exterior attach := by
  obtain ⟨hd, hle, hw, -, hface, -⟩ := mem_domain hp
  rw [one_le_gauge_iff, wSq_ballFun hd.1.le hd.2.le, zSq_ballFun] at h
  obtain ⟨hr, -⟩ := rate_mem (zSq p)
  rcases h with h | ⟨hs, h⟩
  · refine Or.inl ?_
    have : wSq p = 1 / 2 := by
      unfold newWSq at h
      nlinarith
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _),
      HollowTorus.norm_secondCoord_sq, this]
  · rw [newWSq, rate_eq_one hs] at h
    have hn : ‖p‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [HollowTorus.norm_sq]
      linarith
    exact Or.inr ⟨hn, (mem_exterior_attach_iff (x := ⟨p, mem_sphere_zero_iff_norm.2 hn⟩) hp).2 hs⟩

/-- A point of the handle on the boundary of the handlebody is on its rim. -/
theorem norm_eq_one_of_one_le_gauge_handleFun {q : ℂ × ℂ} (ha : ‖q.1‖ ≤ 1) (hb : ‖q.2‖ ≤ 1)
    (h : 1 ≤ gauge (handleFun q)) : ‖q.2‖ = 1 := by
  obtain ⟨hs0, hs5, -, hs9⟩ := handleZSq_bounds q
  rw [one_le_gauge_iff, wSq_handleFun, zSq_handleFun] at h
  rcases h with h | ⟨hs, -⟩
  · obtain ⟨hr, -⟩ := rate_mem (handleZSq q)
    have ha' : ‖q.1‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 ha
    have hpos := face_pos hs0
    have : face (handleZSq q) < 4 / 9 := by
      unfold face
      nlinarith
    nlinarith
  · exact le_antisymm hb (hs9 hs)

/-- A point of the ball in the hollowed trace comes from the hollow ball. -/
theorem mem_hollowBall_of_mem_hollow {p : closedBall (0 : E4) 1}
    (h : Kirby.Trace.ball attach p ∈ Kirby.Trace.hollow attach {0} √(1 / 2)) :
    (p : E4) ∈ Kirby.hollowBall {0} √(1 / 2) :=
  h p rfl

/-- A point of the hollowed trace lies on its boundary just when its image is on the boundary of
the handlebody. -/
theorem mem_hollowBoundary_iff {x : Kirby.Trace attach}
    (hx : x ∈ Kirby.Trace.hollow attach {0} √(1 / 2)) :
    x ∈ Kirby.Trace.hollowBoundary attach {0} √(1 / 2) ↔
      ∃ y, 1 ≤ gauge y ∧ chart true y = traceMap x := by
  constructor
  · rintro ⟨-, h⟩
    rcases h with (⟨u, hu, e⟩ | h) | ⟨p, ⟨a, ha, hp⟩, e⟩
    · subst e
      have hu' : (u : E4) ∈ Kirby.hollowBall {0} √(1 / 2) :=
        mem_hollowBall_of_mem_hollow (p := ⟨(u : E4), sphere_subset_closedBall u.2⟩) hx
      exact ⟨ballFun u, one_le_gauge_ballFun hu' hu,
        (traceMap_ball ⟨(u : E4), sphere_subset_closedBall u.2⟩).symm⟩
    · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
      subst e
      exact ⟨_, one_le_gauge_handleFun (q := ((q.1 : ℂ), (q.2 : ℂ)))
        (mem_closedBall_zero_iff.1 q.1.2) hq, (traceMap_handle i q).symm⟩
    · subst e
      rw [mem_singleton_iff] at ha
      rw [ha, sub_zero] at hp
      exact ⟨ballFun p, one_le_gauge_wall (mem_hollowBall_of_mem_hollow hx) hp,
        (traceMap_ball p).symm⟩
  · rintro ⟨y, hy, e⟩
    refine ⟨hx, ?_⟩
    rcases hollow_cases x hx with ⟨p, hp, e'⟩ | ⟨i, q, e'⟩
    · subst e'
      rw [traceMap_ball] at e
      rw [chart_injective true e] at hy
      rcases cases_of_one_le_gauge_ballFun hp hy with h | ⟨hn, h⟩
      · exact Or.inr ⟨p, ⟨0, rfl, by rw [sub_zero]; exact h⟩, rfl⟩
      · exact Or.inl ((Kirby.Trace.ball_mem_boundary_iff attach attach_injective
          ⟨(p : E4), mem_sphere_zero_iff_norm.2 hn⟩).2 h)
    · subst e'
      rw [traceMap_handle] at e
      rw [chart_injective true e] at hy
      exact Or.inl ((Kirby.Trace.handle_mem_boundary_iff attach attach_injective).2
        (norm_eq_one_of_one_le_gauge_handleFun (mem_closedBall_zero_iff.1 q.1.2)
          (mem_closedBall_zero_iff.1 q.2.2) hy))

/-- The radial map of the ball onto the closing ball, in the south chart. -/
def closingFun (x : E4) : E4 := (√(gauge x) / ‖x‖) • x

/-- The radial map has the root of the gauge as norm. -/
theorem norm_closingFun (x : E4) : ‖closingFun x‖ = √(gauge x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [closingFun, gauge, zSq, wSq]
  · rw [closingFun, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]

/-- The gauge is not negative. -/
theorem gauge_nonneg (x : E4) : 0 ≤ gauge x :=
  le_trans (by positivity) (gauge_bounds x).1

/-- The radial map is continuous. -/
theorem continuous_closingFun : Continuous closingFun := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : closingFun 0 = 0 := smul_zero _
    simp only [h0, sub_zero, norm_closingFun]
    have h := (continuous_gauge.sqrt).tendsto (0 : E4)
    have hg : √(gauge 0) = 0 := by simp [gauge, zSq, wSq]
    rwa [hg] at h
  · exact ((continuous_gauge.sqrt.continuousAt).div continuous_norm.continuousAt
      (norm_ne_zero_iff.2 hx)).smul continuousAt_id

/-- The gauge of the radial image. -/
theorem gauge_closingFun (x : E4) : gauge (closingFun x) * ‖x‖ ^ 2 = gauge x ^ 2 := by
  rw [closingFun, gauge_smul, div_pow, Real.sq_sqrt (gauge_nonneg x)]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [gauge, zSq, wSq]
  · field_simp [norm_ne_zero_iff.2 hx]

/-- The closing ball in the south chart. -/
def closing : Set E4 := {y | ‖y‖ ^ 4 ≤ gauge y}

/-- The radial map carries the closed ball onto the closing ball. -/
theorem closingFun_image : closingFun '' closedBall 0 1 = closing := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hn := (sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 hx)
    show ‖closingFun x‖ ^ 4 ≤ gauge (closingFun x)
    rw [show ‖closingFun x‖ ^ 4 = (‖closingFun x‖ ^ 2) ^ 2 by ring, norm_closingFun,
      Real.sq_sqrt (gauge_nonneg x)]
    rw [← gauge_closingFun]
    exact mul_le_of_le_one_right (gauge_nonneg _) hn
  · intro hy
    rcases eq_or_ne y 0 with rfl | hne
    · exact ⟨0, mem_closedBall_self zero_le_one, smul_zero _⟩
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hne
    have hg : 0 < gauge y := lt_of_lt_of_le (by positivity) hy
    refine ⟨(‖y‖ / √(gauge y)) • y, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_eq_mul_div, div_le_one (Real.sqrt_pos.2 hg)]
      exact Real.le_sqrt_of_sq_le ((le_of_eq (by ring)).trans hy)
    · have hs := (Real.sqrt_pos.2 hg).ne'
      rw [closingFun, gauge_smul, norm_smul, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity), Real.norm_of_nonneg (by positivity), smul_smul]
      convert one_smul ℝ y using 2
      field_simp

/-- The radial map is injective. -/
theorem closingFun_injective : Injective closingFun := by
  intro x x' h
  have hn := congrArg norm h
  rw [norm_closingFun, norm_closingFun, Real.sqrt_inj (gauge_nonneg x) (gauge_nonneg x')] at hn
  have key : ∀ z : E4, z ≠ 0 → (‖closingFun z‖ / √(gauge (closingFun z))) • closingFun z = z := by
    intro z hz
    have hg : 0 < gauge z := lt_of_lt_of_le (by positivity) (gauge_bounds z).1
    have hs := (Real.sqrt_pos.2 hg).ne'
    have hzn := norm_ne_zero_iff.2 hz
    rw [norm_closingFun]
    conv_lhs => rw [closingFun, gauge_smul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity), smul_smul]
    convert one_smul ℝ z using 2
    field_simp
  rcases eq_or_ne x 0 with rfl | hx
  · by_contra hx'
    have hx0 : x' ≠ 0 := fun e => hx' e.symm
    have hg : 0 < gauge x' := lt_of_lt_of_le (by positivity) (gauge_bounds x').1
    rw [← hn] at hg
    simp [gauge, zSq, wSq] at hg
  rcases eq_or_ne x' 0 with rfl | hx'
  · have hg : 0 < gauge x := lt_of_lt_of_le (by positivity) (gauge_bounds x).1
    rw [hn] at hg
    simp [gauge, zSq, wSq] at hg
  rw [← key x hx, ← key x' hx', h]

/-- The closing ball is the complement of the inside of the handlebody. -/
theorem chart_true_mem_closing_iff (x : E4) :
    chart true x ∈ chart false '' closing ↔ 1 ≤ gauge x := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine iff_of_false ?_ (by simp [gauge, zSq, wSq])
    rintro ⟨y, -, e⟩
    exact chart_false_ne_chart_true_zero y e
  · rw [← chart_false_inversion hx, (chart_injective false).mem_set_image, closing,
      mem_ofPred_eq, gauge_smul, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (sq_nonneg _)]
    have hn := norm_ne_zero_iff.2 hx
    rw [show ((‖x‖ ^ 2)⁻¹) ^ 4 * ‖x‖ ^ 4 = ((‖x‖ ^ 2)⁻¹) ^ 2 * 1 by field_simp]
    exact mul_le_mul_iff_of_pos_left (by positivity)

/-- The pull along the last coordinate is the dilation of the south chart. -/
theorem spherePull_chart_false (hv : ‖(EuclideanSpace.single 4 1 : E5)‖ = 1) (t : ℝ) (x : E4) :
    Manifold.spherePull hv t (chart false x) = chart false (Real.exp t • x) := by
  refine Subtype.ext ?_
  show Manifold.boostVec _ (Real.sinh t) (Real.cosh t) (chartVec false x) = chartVec false _
  have he : (0 : ℝ) < Real.exp t := Real.exp_pos t
  have h1 : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h2 : (1 : ℝ) + (Real.exp t) ^ 2 * ‖x‖ ^ 2 ≠ 0 := by positivity
  have hsc : Real.cosh t = (Real.exp t + (Real.exp t)⁻¹) / 2 ∧
      Real.sinh t = (Real.exp t - (Real.exp t)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    exact ⟨rfl, rfl⟩
  have hi : inner ℝ (EuclideanSpace.single 4 1 : E5) (chartVec false x) =
      (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) := by
    rw [EuclideanSpace.inner_single_left]
    simp [chartVec, side]
    field_simp
  have hn : ‖Real.exp t • x‖ ^ 2 = Real.exp t ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hD : Real.cosh t + Real.sinh t * ((‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)) =
      (1 + Real.exp t ^ 2 * ‖x‖ ^ 2) / (Real.exp t * (1 + ‖x‖ ^ 2)) := by
    rw [hsc.1, hsc.2]
    field_simp
    ring
  rw [Manifold.boostVec, hi, hD, hsc.1, hsc.2, chartVec, chartVec, hn]
  ext i
  fin_cases i <;> simp [side] <;> field_simp
  ring

/-- The small ball in the south chart. -/
def smallBall (x : E4) : sphere (0 : E5) 1 := chart false ((1 / 2 : ℝ) • x)

/-- The small ball is smooth with bijective differential. -/
theorem bijective_mfderiv_smallBall (p : E4) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ smallBall p ∧
      Bijective (mfderiv (𝓡 4) (𝓡 4) smallBall p) := by
  have hh : ContMDiff (𝓡 4) (𝓡 4) ∞ smallBall :=
    (contMDiff_chart false).comp (contDiff_id.const_smul (1 / 2 : ℝ)).contMDiff
  refine ⟨hh p, Manifold.bijective_mfderiv_of_leftInverse
    (g := fun q => (2 : ℝ) • chartFun false q) ((hh p).mdifferentiableAt (by simp)) ?_
    (Eventually.of_forall fun y => ?_) rfl⟩
  · refine (((contDiff_id.const_smul (2 : ℝ)).contMDiff _).comp (smallBall p)
      (contMDiffAt_chartFun false ?_)).mdifferentiableAt (by simp)
    rw [smallBall, one_add_side_mul_chart]
    positivity
  · simp [smallBall, chartFun_chart, smul_smul]

/-- The ball of radius `1/2` is in the closing ball. -/
theorem mem_closing_of_norm_le {z : E4} (hz : ‖z‖ ≤ 1 / 2) : z ∈ closing := by
  have h2 := (gauge_bounds z).1
  have h4 : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  show ‖z‖ ^ 4 ≤ gauge z
  nlinarith [sq_nonneg ‖z‖, mul_le_mul_of_nonneg_left h4 (sq_nonneg ‖z‖)]

/-- Contracting carries the closing ball into its interior. -/
theorem mapsTo_interior_closing {c : ℝ} (hc : 0 < c) (hc' : c < 1) {y : E4} (hy : y ∈ closing) :
    chart false (c • y) ∈ interior (chart false '' closing) := by
  refine interior_maximal (t := chart false '' ({y | ‖y‖ ^ 4 < gauge y} ∪ ball 0 (1 / 2))) ?_
    (isOpen_image_chart false ((isOpen_lt (continuous_norm.pow 4) continuous_gauge).union
      isOpen_ball)) ⟨_, ?_, rfl⟩
  · refine image_mono fun z hz => ?_
    rcases hz with hz | hz
    · exact le_of_lt (mem_ofPred_eq ▸ hz)
    · exact mem_closing_of_norm_le (mem_ball_zero_iff.1 hz).le
  · rcases eq_or_ne y 0 with rfl | hne
    · exact Or.inr (by simp)
    · refine Or.inl ?_
      change ‖y‖ ^ 4 ≤ gauge y at hy
      show ‖c • y‖ ^ 4 < gauge (c • y)
      rw [gauge_smul, norm_smul, mul_pow, Real.norm_of_nonneg hc.le,
        show c ^ 4 = c ^ 2 * c ^ 2 by ring, mul_assoc]
      refine mul_lt_mul_of_pos_left (lt_of_lt_of_le ?_ hy) (by positivity)
      exact mul_lt_of_lt_one_left (pow_pos (norm_pos_iff.2 hne) 4) (by nlinarith)

/-- Contracting carries the small ball into its interior. -/
theorem mapsTo_interior_smallBall {c : ℝ} (hc : 0 < c) (hc' : c < 1) {x : E4} (hx : ‖x‖ ≤ 1) :
    chart false (c • (1 / 2 : ℝ) • x) ∈ interior (smallBall '' closedBall 0 1) := by
  refine interior_maximal (t := chart false '' ball 0 (1 / 2)) ?_
    (isOpen_image_chart false isOpen_ball) ⟨_, ?_, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(2 : ℝ) • z, ?_, by simp [smallBall, smul_smul]⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_two]
    linarith [mem_ball_zero_iff.1 hz]
  · rw [mem_ball_zero_iff, norm_smul, norm_smul, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_nonneg x]

/-- The small ball is in the closing ball. -/
theorem smallBall_mem_closing {x : E4} (hx : ‖x‖ ≤ 1) : (1 / 2 : ℝ) • x ∈ closing := by
  refine mem_closing_of_norm_le ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

/-- A long contraction carries the closing ball into the small ball. -/
theorem exp_smul_mem_smallBall {y : E4} (hy : y ∈ closing) :
    chart false (Real.exp (-(2 : ℝ)) • y) ∈ smallBall '' closedBall 0 1 := by
  refine ⟨(2 : ℝ) • Real.exp (-(2 : ℝ)) • y, ?_, by simp [smallBall, smul_smul]⟩
  change ‖y‖ ^ 4 ≤ gauge y at hy
  rw [mem_closedBall_zero_iff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-(2 : ℝ)) ≤ 1 / 6 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [Real.exp_one_gt_d9]
  have h3 : ‖y‖ ≤ 3 := by
    by_contra hlt
    push Not at hlt
    have h4 : ‖y‖ ^ 4 ≤ 9 * ‖y‖ ^ 2 := le_trans hy (gauge_bounds y).2
    have h9 : (9 : ℝ) < ‖y‖ ^ 2 := by nlinarith
    nlinarith
  nlinarith [norm_nonneg y, Real.exp_pos (-(2 : ℝ))]

/-- The contraction along the pull is smooth. -/
theorem contMDiff_contraction (hv : ‖(EuclideanSpace.single 4 1 : E5)‖ = 1) :
    ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞
      (fun q : ℝ × sphere (0 : E5) 1 => Manifold.spherePull hv (-q.1) q.2) :=
  Manifold.contMDiff_sphereBoost (n := 4) hv (a := fun t : ℝ => Real.sinh (-t))
    (b := fun t : ℝ => Real.cosh (-t)) (Real.contDiff_sinh.comp contDiff_neg)
    (Real.contDiff_cosh.comp contDiff_neg) (fun _ => Real.cosh_sq_sub_sinh_sq _)
    fun _ => Real.cosh_pos _

/-- The closing ball is, up to rounding, a smooth copy of the ball. -/
theorem isSmoothCopy_closing :
    Kirby.IsSmoothCopy (𝓡 4) (chart false '' closing) (Kirby.hollowBall ∅ 1) := by
  rw [Kirby.DottedSphere.hollowBall_empty]
  have hv : ‖(EuclideanSpace.single 4 1 : E5)‖ = 1 := by simp
  refine ⟨smallBall, fun t y => Manifold.spherePull hv (-t) y,
    fun p _ => (bijective_mfderiv_smallBall p).1, fun p _ => (bijective_mfderiv_smallBall p).2,
    fun p _ q _ h => smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (chart_injective false h),
    contMDiff_contraction hv,
    fun x => ?_, fun a b x => ?_, fun t ht => ?_, fun t ht => ?_, ?_, 2, ?_⟩
  · show Manifold.spherePull hv (-0) x = x
    rw [neg_zero, Manifold.spherePull_zero]
  · show Manifold.spherePull hv (-(a + b)) x = _
    rw [neg_add, Manifold.spherePull_add]
  · rintro _ ⟨y, hy, rfl⟩
    show Manifold.spherePull hv (-t) (chart false y) ∈ _
    rw [spherePull_chart_false hv]
    exact mapsTo_interior_closing (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith)) hy
  · rintro _ ⟨x, hx, rfl⟩
    show Manifold.spherePull hv (-t) (chart false _) ∈ _
    rw [spherePull_chart_false hv]
    exact mapsTo_interior_smallBall (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith))
      (mem_closedBall_zero_iff.1 hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, smallBall_mem_closing (mem_closedBall_zero_iff.1 hx), rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    show Manifold.spherePull hv (-2) (chart false y) ∈ _
    rw [spherePull_chart_false hv]
    exact exp_smul_mem_smallBall hy

/-- The map of the ball, into the sphere. -/
def sphereBallMap (p : E4) : sphere (0 : E5) 1 := chart true (ballFun p)

/-- The map of the ball is smooth with bijective differential on the domain. -/
theorem bijective_mfderiv_sphereBallMap {p : E4} (hp : p ∈ domain) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ sphereBallMap p ∧
      Bijective (mfderiv (𝓡 4) (𝓡 4) sphereBallMap p) := by
  refine ⟨(contMDiff_chart true).contMDiffAt.comp p (contDiffAt_ballFun hp).contMDiffAt, ?_⟩
  rw [show sphereBallMap = chart true ∘ ballFun from rfl, mfderiv_comp p
    ((contMDiff_chart true).mdifferentiableAt (by simp))
    ((contDiffAt_ballFun hp).contMDiffAt.mdifferentiableAt (by simp))]
  exact (bijective_mfderiv_chart true _).comp (bijective_mfderiv_ballFun hp)

/-- The hollow ball of one disc of radius `√(1/2)` is allowed. -/
theorem isDotConfiguration_zero : Kirby.IsDotConfiguration ({0} : Set ℂ) √(1 / 2) := by
  refine ⟨finite_singleton 0, Real.sqrt_pos.2 (by norm_num), ?_, ?_⟩
  · rintro a rfl
    rw [norm_zero, zero_add, Real.sqrt_lt' one_pos]
    norm_num
  · rintro a rfl b rfl hab
    exact (hab rfl).elim

/-- A reparametrised disc coordinate is in the unit disc just when the coordinate is. -/
theorem norm_univBall_le_one_iff (w : ℂ) :
    ‖OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w‖ ≤ 1 ↔ ‖w‖ ≤ 1 := by
  have h : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  have e : OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w = (√2 * (√(1 + ‖w‖ ^ 2))⁻¹) • w := by
    rw [OpenPartialHomeomorph.univBall, dif_pos Kirby.sqrt_two_pos']
    simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall_apply,
      Complex.real_smul, mul_assoc]
  rw [e, ← sq_le_one_iff₀ (norm_nonneg _), ← sq_le_one_iff₀ (norm_nonneg w), norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt h.le, Real.sq_sqrt (by norm_num),
    ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_one h]
  constructor <;> intro h' <;> linarith

/-- The solid torus of the dotted circle. -/
theorem image_dottedTube :
    Kirby.hopfTube 0 0 '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : sphere (0 : E4) 1 | ‖Kirby.secondCoord x -
          (fun _ : Fin 2 => (0 : ℂ)) 0‖ ≤ √(1 / 2)} := by
  rw [← Kirby.tube_zero_image_closedBall 0]
  ext x
  constructor
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(t, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w), ⟨trivial, mem_closedBall_zero_iff.2
      ((norm_univBall_le_one_iff w).2 (mem_closedBall_zero_iff.1 hw))⟩,
      Subtype.ext (Kirby.hopfTubeFun_zero 0 (t, w)).symm⟩
  · rintro ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩
    set U := OpenPartialHomeomorph.univBall (0 : ℂ) (√2) with hU
    have h1 : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    have hv' : v ∈ U.target := by
      rw [hU, OpenPartialHomeomorph.univBall_target _ Kirby.sqrt_two_pos']
      exact closedBall_subset_ball h1 hv
    refine ⟨(t, U.symm v), ⟨trivial, mem_closedBall_zero_iff.2 ?_⟩, Subtype.ext ?_⟩
    · rw [← norm_univBall_le_one_iff, ← hU, U.right_inv hv']
      exact mem_closedBall_zero_iff.1 hv
    · refine (Kirby.hopfTubeFun_zero 0 (t, U.symm v)).trans ?_
      rw [← hU, U.right_inv hv']
      rfl

/-- The maps of the presentation of the 4-sphere by the cancelling pair. -/
theorem exists_maps {o : Manifold.Orientation (𝓡 4) (sphere (0 : E5) 1)}
    (ho : ∀ p ∈ Kirby.hollowBall {0} √(1 / 2),
      (Manifold.Orientation.euclidean 4).PreservesAt o sphereBallMap p) :
    ∃ (φ : Kirby.Trace.hollow attach {0} √(1 / 2) → sphere (0 : E5) 1)
      (ψ : Kirby.hollowBall ∅ 1 → sphere (0 : E5) 1)
      (g : E4 → sphere (0 : E5) 1) (η : Fin 1 → ℂ × ℂ → sphere (0 : E5) 1),
      Topology.IsClosedEmbedding φ ∧ Topology.IsClosedEmbedding ψ ∧
      range φ ∪ range ψ = univ ∧
      range φ ∩ range ψ = φ '' {x | (x : Kirby.Trace attach) ∈
        Kirby.Trace.hollowBoundary attach {0} √(1 / 2)} ∧
      range φ ∩ range ψ = ψ '' {p | (p : E4) ∈ Kirby.hollowSphere ∅ 1} ∧
      (∀ (p : closedBall (0 : E4) 1) (x : Kirby.Trace.hollow attach {0} √(1 / 2)),
        (x : Kirby.Trace attach) = Kirby.Trace.ball attach p → g p = φ x) ∧
      (∀ p ∈ Kirby.hollowBall {0} √(1 / 2), ContMDiffAt (𝓡 4) (𝓡 4) ∞ g p) ∧
      (∀ p ∈ Kirby.hollowBall {0} √(1 / 2),
        (Manifold.Orientation.euclidean 4).PreservesAt o g p) ∧
      (∀ (j : Fin 1) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1)
        (x : Kirby.Trace.hollow attach {0} √(1 / 2)),
        (x : Kirby.Trace attach) = Kirby.Trace.handle attach j q →
          η j ((q.1 : ℂ), (q.2 : ℂ)) = φ x) ∧
      (∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (η j) q) ∧
      (∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        Function.Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (η j) q)) ∧
      Kirby.IsSmoothCopy (𝓡 4) (range ψ) (Kirby.hollowBall ∅ 1) := by
  have hcX : CompactSpace ↥(Kirby.Trace.hollow attach {0} √(1 / 2)) :=
    isCompact_iff_compactSpace.1 (Kirby.Trace.isCompact_hollow _ _ _ attach_mem)
  have hcY : CompactSpace ↥(Kirby.hollowBall ∅ 1) :=
    isCompact_iff_compactSpace.1 (Kirby.isCompact_hollowBall _ _)
  let φ : Kirby.Trace.hollow attach {0} √(1 / 2) → sphere (0 : E5) 1 :=
    fun x => traceMap x.1
  let ψ : Kirby.hollowBall ∅ 1 → sphere (0 : E5) 1 :=
    fun p => chart false (closingFun p)
  have hφ : range φ = chart true '' {x | gauge x ≤ 1} :=
    (image_eq_range traceMap _).symm.trans image_traceMap
  have hψ : range ψ = chart false '' closing := by
    rw [← closingFun_image, image_image, ← Kirby.DottedSphere.hollowBall_empty 1]
    exact (image_eq_range (fun p => chart false (closingFun p)) _).symm
  refine ⟨φ, ψ, sphereBallMap, fun _ q => chart true (handleFun q),
    (continuous_traceMap.comp continuous_subtype_val).isClosedEmbedding
      fun x y h => Subtype.ext (injOn_traceMap x.2 y.2 h),
    (((contMDiff_chart false).continuous.comp continuous_closingFun).comp
      continuous_subtype_val).isClosedEmbedding
      fun p q h => Subtype.ext (closingFun_injective (chart_injective false h)),
    ?_, ?_, ?_, fun p x hx => ?_,
        fun p hp => (bijective_mfderiv_sphereBallMap (mem_domain hp).1).1, ho, fun j q x hx => ?_,
    fun _ q _ => (contMDiff_chart true).contMDiffAt.comp q
      contDiff_handleFun.contMDiff.contMDiffAt,
    fun _ q _ => ?_, hψ ▸ isSmoothCopy_closing⟩
  · rw [hφ, hψ]
    refine eq_univ_of_forall fun y => ?_
    rcases chart_cases y with ⟨z, rfl⟩ | rfl
    · by_cases hz : z ∈ closing
      · exact Or.inr ⟨z, hz, rfl⟩
      have hne : z ≠ 0 := fun e => hz (by simp [e, closing, gauge, HollowTorus.zSq,
        HollowTorus.wSq])
      have hn := norm_ne_zero_iff.2 hne
      refine Or.inl ⟨(‖z‖ ^ 2)⁻¹ • z, ?_, ?_⟩
      · have hne' : (‖z‖ ^ 2)⁻¹ • z ≠ 0 := smul_ne_zero (by positivity) hne
        show gauge _ ≤ 1
        rw [closing, mem_ofPred_eq, not_le] at hz
        rw [gauge_smul, inv_pow, inv_mul_le_one₀ (by positivity)]
        exact hz.le.trans_eq (by ring)
      · have hne' : (‖z‖ ^ 2)⁻¹ • z ≠ 0 := smul_ne_zero (by positivity) hne
        rw [← chart_false_inversion hne']
        congr 1
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (sq_nonneg _), smul_smul]
        convert one_smul ℝ z using 2
        field_simp
    · exact Or.inl ⟨0, by simp [gauge, HollowTorus.zSq, HollowTorus.wSq], rfl⟩
  · ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, hy⟩
      obtain ⟨z, hz, e⟩ : ∃ z, gauge z ≤ 1 ∧ chart true z = φ x := hφ.subset ⟨x, rfl⟩
      rw [hψ, ← e, chart_true_mem_closing_iff] at hy
      exact ⟨x, (mem_hollowBoundary_iff x.2).2 ⟨z, hy, e⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, e⟩ := (mem_hollowBoundary_iff x.2).1 hx
      refine ⟨⟨x, rfl⟩, ?_⟩
      rw [hψ, show φ x = chart true z from e.symm, chart_true_mem_closing_iff]
      exact hz
  · ext y
    constructor
    · rintro ⟨hy, ⟨p, rfl⟩⟩
      rw [hφ] at hy
      obtain ⟨z, hz, e⟩ := hy
      refine ⟨p, ⟨p.2, Or.inl ?_⟩, rfl⟩
      have hp : closingFun (p : E4) ≠ 0 := fun h0 => by
        have hz0 : z ≠ 0 := fun hz' => chart_false_ne_chart_true_zero _ (hz' ▸ e).symm
        have := (chart_false_inversion hz0).trans e
        have := chart_injective false this
        rw [h0] at this
        exact smul_ne_zero (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hz0))) hz0 this
      set Z := closingFun (p : E4) with hZ
      have hne' : (‖Z‖ ^ 2)⁻¹ • Z ≠ 0 :=
        smul_ne_zero (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hp))) hp
      have hzZ : z = (‖Z‖ ^ 2)⁻¹ • Z := by
        refine chart_injective true (e.trans ?_)
        rw [← chart_false_inversion hne']
        show chart false Z = _
        congr 1
        have hn := norm_ne_zero_iff.2 hp
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (sq_nonneg _), smul_smul]
        symm
        convert one_smul ℝ Z using 2
        field_simp
      change gauge z ≤ 1 at hz
      rw [hzZ, gauge_smul, inv_pow, inv_mul_le_one₀ (by positivity),
        show (‖Z‖ ^ 2) ^ 2 = (√(gauge (p : E4)) ^ 2) ^ 2 by
          rw [hZ, norm_closingFun], Real.sq_sqrt (gauge_nonneg _), ← gauge_closingFun] at hz
      have hg : 0 < gauge Z :=
        lt_of_lt_of_le (by positivity) (gauge_bounds Z).1
      have h1 := (sq_le_one_iff₀ (norm_nonneg _)).2 p.2.1
      have h2 : 1 ≤ ‖(p : E4)‖ ^ 2 := le_of_mul_le_mul_left
        ((mul_one _).le.trans hz) hg
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (le_antisymm h1 h2)
    · rintro ⟨p, ⟨-, hp | ⟨a, ha, -⟩⟩, rfl⟩
      swap
      · exact ha.elim
      refine ⟨?_, ⟨p, rfl⟩⟩
      rw [hφ]
      set Z := closingFun (p : E4) with hZ
      have hg : 0 < gauge (p : E4) := lt_of_lt_of_le
        (by rw [hp]; norm_num) (gauge_bounds _).1
      have hn : ‖Z‖ ≠ 0 := by
        rw [hZ, norm_closingFun]
        exact (Real.sqrt_pos.2 hg).ne'
      have hne' : (‖Z‖ ^ 2)⁻¹ • Z ≠ 0 :=
        smul_ne_zero (inv_ne_zero (pow_ne_zero _ hn)) (norm_ne_zero_iff.1 hn)
      refine ⟨(‖Z‖ ^ 2)⁻¹ • Z, ?_, ?_⟩
      · show gauge _ ≤ 1
        have h := gauge_closingFun (p : E4)
        rw [hp, one_pow, mul_one] at h
        rw [gauge_smul, inv_pow, inv_mul_le_one₀ (by positivity), hZ, norm_closingFun,
          Real.sq_sqrt (gauge_nonneg _), h]
      · rw [← chart_false_inversion hne']
        show _ = chart false Z
        congr 1
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (sq_nonneg _), smul_smul]
        convert one_smul ℝ Z using 2
        field_simp
  · show sphereBallMap p = traceMap x.1
    rw [show (x : Kirby.Trace attach) = Kirby.Trace.ball attach p from hx]
    rfl
  · show chart true (handleFun _) = traceMap x.1
    rw [show (x : Kirby.Trace attach) = Kirby.Trace.handle attach j q from hx]
    rfl
  · rw [show (fun q => chart true (handleFun q)) = chart true ∘ handleFun from rfl,
      mfderiv_comp q ((contMDiff_chart true).mdifferentiableAt (by simp))
        (contDiff_handleFun.contMDiff.mdifferentiableAt (by simp))]
    exact (bijective_mfderiv_chart true _).comp (bijective_mfderiv_handleFun q)

end HandleCalculus.CancellingPair

namespace HandleCalculus

open CancellingPair

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- **A cancelling pair presents the 4-sphere**: the complex Hopf link with a dot on the first
circle and framing `0` on both, for some orientation of the sphere. -/
theorem exists_isDottedPresentation_complexHopf :
    ∃ o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
      Kirby.IsDottedPresentation (⟨Kirby.complexHopf, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
        {(0 : Fin 2)} (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o := by
  have hpre := isDotConfiguration_zero.isPreconnected_hollowBall
  obtain ⟨p₀, hp₀⟩ : ∃ p, p ∈ Kirby.hollowBall {0} √(1 / 2) :=
    ⟨_, isDotConfiguration_zero.single_mem_hollowBall⟩
  have hS : ∀ p ∈ Kirby.hollowBall {0} √(1 / 2),
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ sphereBallMap p ∧
        Bijective (mfderiv (𝓡 4) (𝓡 4) sphereBallMap p) :=
    fun p hp => bijective_mfderiv_sphereBallMap (mem_domain hp).1
  obtain ⟨o, ho⟩ : ∃ o, ∀ p ∈ Kirby.hollowBall {0} √(1 / 2),
      (Manifold.Orientation.euclidean 4).PreservesAt o sphereBallMap p := by
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4)
      (Manifold.sphereOrientation 4) (hS p₀ hp₀).2 with h | h <;>
    exact ⟨_, fun p hp => h.of_isPreconnected hpre (fun x hx => (hS x hx).1.of_le (by simp))
      (fun x hx => (hS x hx).2) hp₀ hp⟩
  refine ⟨o, ?_⟩
  have hd0 : (fun _ : Fin 2 => (0 : ℂ)) '' {(0 : Fin 2)} = {0} := image_singleton
  let e : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun i j _ => Subsingleton.elim i j⟩
  refine Kirby.IsDottedPresentation.of_closed ⟨Kirby.hopfTube 0, fun _ => 0, √(1 / 2), 1, e, ∅, 1,
    hd0.symm ▸ isDotConfiguration_zero,
    ⟨finite_empty, one_pos, fun _ h => h.elim, fun _ h => h.elim⟩, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · exact iff_of_false (fun ⟨j, hj⟩ => absurd hj (by decide : (1 : Fin 2) ≠ 0)) (by simp)
    · exact iff_of_true ⟨0, rfl⟩ (by simp)
  · rintro i (rfl : i = 0)
    refine ⟨rfl, ?_⟩
    exact image_dottedTube
  · intro i hi
    obtain rfl : i = 1 := by
      revert hi
      fin_cases i <;> simp
    exact sphereLinkingNumber_hopfTube_one
  rw [hd0]
  exact exists_maps ho

end HandleCalculus

end
