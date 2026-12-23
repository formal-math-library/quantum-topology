/-
A smoothed bidisc as the image of the round ball.
-/
import Canon.Lemmas.HandleCalculus.Corner.FunctionTube
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The smoothed bidisc

In four-space read as `ℂ²` with the squared moduli `A`, `B` let `level ε` be the smooth maximum
of `(A - 1)/(1 + A + B)` and `(B - 1)/(1 + A + B)`.  It increases along each ray, so a radial
diffeomorphism carries the domain where it is not positive onto the round ball.

* `HandleCalculus.exists_ball_level`: the diffeomorphism, from the ball.
-/

open Set Metric Function Topology
open scoped ContDiff Manifold

noncomputable section

namespace HandleCalculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The two squared moduli. -/
def modSq (x : E4) : ℝ × ℝ := (x 0 ^ 2 + x 1 ^ 2, x 2 ^ 2 + x 3 ^ 2)

/-- The smooth maximum of the two differences of weights of `[1 : z₁ : z₂]`. -/
def level (ε : ℝ) (x : E4) : ℝ :=
  softMax ε (((modSq x).1 - 1) / (1 + (modSq x).1 + (modSq x).2))
    (((modSq x).2 - 1) / (1 + (modSq x).1 + (modSq x).2))

theorem modSq_nonneg (x : E4) : 0 ≤ (modSq x).1 ∧ 0 ≤ (modSq x).2 :=
  ⟨by simp only [modSq]; positivity, by simp only [modSq]; positivity⟩

theorem modSq_add (x : E4) : (modSq x).1 + (modSq x).2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp [modSq]
  ring

theorem one_add_modSq_pos (x : E4) : 0 < 1 + (modSq x).1 + (modSq x).2 := by
  linarith [(modSq_nonneg x).1, (modSq_nonneg x).2]

theorem contDiff_level (ε : ℝ) : ContDiff ℝ ∞ (level ε) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun x : E4 => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h1 : ContDiff ℝ ∞ fun x : E4 => (modSq x).1 := by
    simp only [modSq]; exact ((hc 0).pow 2).add ((hc 1).pow 2)
  have h2 : ContDiff ℝ ∞ fun x : E4 => (modSq x).2 := by
    simp only [modSq]; exact ((hc 2).pow 2).add ((hc 3).pow 2)
  have hd := fun x : E4 => (one_add_modSq_pos x).ne'
  exact (contDiff_softMax ε).comp (((h1.sub contDiff_const).div
    ((contDiff_const.add h1).add h2) hd).prodMk
    ((h2.sub contDiff_const).div ((contDiff_const.add h1).add h2) hd))

/-- The level exceeds `‖x‖² - 1` divided by `1 + ‖x‖²` in the mean. -/
theorem le_level {ε : ℝ} (hε : 0 < ε) (x : E4) :
    (‖x‖ ^ 2 - 2) / (2 * (1 + ‖x‖ ^ 2)) ≤ level ε x := by
  refine le_trans ?_ (max_le_softMax hε _ _)
  have hd := one_add_modSq_pos x
  refine le_of_eq_of_le (b := (((modSq x).1 - 1) / (1 + (modSq x).1 + (modSq x).2) +
    ((modSq x).2 - 1) / (1 + (modSq x).1 + (modSq x).2)) / 2) ?_ ?_
  · rw [← modSq_add, ← add_div, div_div]
    ring
  · linarith [le_max_left (((modSq x).1 - 1) / (1 + (modSq x).1 + (modSq x).2))
      (((modSq x).2 - 1) / (1 + (modSq x).1 + (modSq x).2)),
      le_max_right (((modSq x).1 - 1) / (1 + (modSq x).1 + (modSq x).2))
      (((modSq x).2 - 1) / (1 + (modSq x).1 + (modSq x).2))]

/-- Inside the ball of radius `1/√2` the level is negative. -/
theorem level_neg {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 20) {x : E4} (hx : ‖x‖ ^ 2 ≤ 1 / 2) :
    level ε x < 0 := by
  have h := modSq_nonneg x
  have hs := modSq_add x
  have hd := one_add_modSq_pos x
  refine (softMax_le hε _ _).trans_lt ?_
  have e : ∀ a, a ≤ ‖x‖ ^ 2 → (a - 1) / (1 + (modSq x).1 + (modSq x).2) ≤ -(1 / 3) := fun a ha => by
    rw [div_le_iff₀ hd]
    nlinarith
  linarith [max_le (e (modSq x).1 (by linarith [h.2])) (e (modSq x).2 (by linarith [h.1]))]

theorem hasDerivAt_level_ray (ε : ℝ) {x : E4} (hx : x ≠ 0) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t : ℝ => level ε (t • x)) d 1 := by
  set A := (modSq x).1 with hA
  set B := (modSq x).2 with hB
  obtain ⟨hA0, hB0⟩ := modSq_nonneg x
  have hs : 0 < A + B := by rw [modSq_add]; positivity
  have hd : 0 < 1 + A + B := by linarith
  have e : ∀ t : ℝ, modSq (t • x) = (t ^ 2 * A, t ^ 2 * B) := fun t => by
    simp only [modSq, hA, hB, PiLp.smul_apply, smul_eq_mul]
    ext <;> ring
  have hq : ∀ C : ℝ, HasDerivAt (fun t : ℝ => (t ^ 2 * C - 1) / (1 + t ^ 2 * A + t ^ 2 * B))
      (2 * (C + (A + B)) / (1 + A + B) ^ 2) 1 := fun C => by
    have hn : HasDerivAt (fun t : ℝ => t ^ 2 * C - 1) (2 * C) 1 := by
      simpa using ((hasDerivAt_pow 2 (1 : ℝ)).mul_const C).sub_const 1
    have hm : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * A + t ^ 2 * B) (2 * A + 2 * B) 1 :=
      ((((hasDerivAt_pow 2 (1 : ℝ)).mul_const A).const_add 1).fun_add
        ((hasDerivAt_pow 2 (1 : ℝ)).mul_const B)).congr_deriv (by norm_num)
    refine (hn.fun_div hm (by rw [one_pow, one_mul, one_mul]; exact hd.ne')).congr_deriv ?_
    field_simp
    ring
  have h := (hasFDerivAt_softMax ε _).comp_hasDerivAt (1 : ℝ) ((hq A).prodMk (hq B))
  refine ⟨_, ?_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)⟩
  · set u := softSign ε ((((1 : ℝ) ^ 2 * A - 1) / (1 + 1 ^ 2 * A + 1 ^ 2 * B) -
      (1 ^ 2 * B - 1) / (1 + 1 ^ 2 * A + 1 ^ 2 * B)) / 2)
    obtain ⟨u1, u2⟩ := abs_le.1 (abs_softSign_le_one ε ((((1 : ℝ) ^ 2 * A - 1) /
      (1 + 1 ^ 2 * A + 1 ^ 2 * B) - (1 ^ 2 * B - 1) / (1 + 1 ^ 2 * A + 1 ^ 2 * B)) / 2))
    have ha : 0 < 2 * (A + (A + B)) / (1 + A + B) ^ 2 := by positivity
    have hb : 0 < 2 * (B + (A + B)) / (1 + A + B) ^ 2 := by positivity
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    have u1' : -1 ≤ u := u1
    have u2' : u ≤ 1 := u2
    rcases le_or_gt u 0 with hu | hu <;> nlinarith
  · simp only [level, e, Function.comp_apply]

/-- The square of the factor: `1` near the centre, `(level + 1)/‖x‖²` away from it. -/
def radialSq (ε : ℝ) (x : E4) : ℝ :=
  (1 - Real.smoothTransition (4 * ‖x‖ ^ 2 - 1)) +
    Real.smoothTransition (4 * ‖x‖ ^ 2 - 1) * ((level ε x + 1) / ‖x‖ ^ 2)

/-- The squared norm of the image. -/
def radialLevel (ε : ℝ) (x : E4) : ℝ :=
  (1 - Real.smoothTransition (4 * ‖x‖ ^ 2 - 1)) * ‖x‖ ^ 2 +
    Real.smoothTransition (4 * ‖x‖ ^ 2 - 1) * (level ε x + 1)

theorem norm_sq_le_level_add_one {ε : ℝ} (hε : 0 < ε) {x : E4} (hx : ‖x‖ ^ 2 ≤ 1 / 2) :
    ‖x‖ ^ 2 ≤ level ε x + 1 := by
  refine le_trans ?_ (show (‖x‖ ^ 2 - 2) / (2 * (1 + ‖x‖ ^ 2)) + 1 ≤ level ε x + 1 by
    linarith [le_level hε x])
  have h : (0 : ℝ) < 2 * (1 + ‖x‖ ^ 2) := by positivity
  rw [div_add_one h.ne', le_div_iff₀ h]
  nlinarith [sq_nonneg ‖x‖]

theorem level_add_one_pos {ε : ℝ} (hε : 0 < ε) {x : E4} (hx : x ≠ 0) : 0 < level ε x + 1 := by
  refine lt_of_lt_of_le ?_ (show (‖x‖ ^ 2 - 2) / (2 * (1 + ‖x‖ ^ 2)) + 1 ≤ level ε x + 1 by
    linarith [le_level hε x])
  have h : (0 : ℝ) < 2 * (1 + ‖x‖ ^ 2) := by positivity
  rw [div_add_one h.ne']
  exact div_pos (by nlinarith [pow_pos (norm_pos_iff.2 hx) 2]) h

theorem radialSq_pos {ε : ℝ} (hε : 0 < ε) (x : E4) : 0 < radialSq ε x := by
  unfold radialSq
  set χ := Real.smoothTransition (4 * ‖x‖ ^ 2 - 1) with hχ
  have h0 : 0 ≤ χ := Real.smoothTransition.nonneg _
  have h1 : χ ≤ 1 := Real.smoothTransition.le_one _
  rcases h0.eq_or_lt with h | h
  · rw [← h]; norm_num
  have hx : x ≠ 0 := fun e => by
    rw [hχ, e, norm_zero, Real.smoothTransition.zero_of_nonpos (by norm_num)] at h
    exact lt_irrefl _ h
  have := div_pos (level_add_one_pos hε hx) (pow_pos (norm_pos_iff.2 hx) 2)
  nlinarith

theorem radialSq_mul_norm_sq (ε : ℝ) (x : E4) : radialSq ε x * ‖x‖ ^ 2 = radialLevel ε x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialLevel, Real.smoothTransition.zero_of_nonpos]
  · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    rw [radialSq, radialLevel]
    field_simp

theorem contDiff_radialSq (ε : ℝ) : ContDiff ℝ ∞ (radialSq ε) := by
  have hn : ContDiff ℝ ∞ fun x : E4 => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
  have hχ : ContDiff ℝ ∞ fun x : E4 => Real.smoothTransition (4 * ‖x‖ ^ 2 - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hn).sub contDiff_const)
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge (‖x‖ ^ 2) (1 / 4) with h | h
  · refine contDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Iio.preimage hn.continuous).mem_nhds h] with y hy
    have hy' : ‖y‖ ^ 2 < 1 / 4 := hy
    simp [radialSq, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * ‖y‖ ^ 2 - 1 ≤ 0)]
  · exact (contDiffAt_const.sub hχ.contDiffAt).add (hχ.contDiffAt.mul
      (((contDiff_level ε).contDiffAt.add contDiffAt_const).div hn.contDiffAt
        (show ‖x‖ ^ 2 ≠ 0 by intro e; linarith)))

theorem hasDerivAt_radialLevel_ray {ε : ℝ} (hε : 0 < ε) {x : E4} (hx : x ≠ 0) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t : ℝ => radialLevel ε (t • x)) d 1 := by
  obtain ⟨d, hd, hL⟩ := hasDerivAt_level_ray ε hx
  set s := ‖x‖ ^ 2 with hsdef
  have hs : 0 < s := pow_pos (norm_pos_iff.2 hx) 2
  have e : ∀ t : ℝ, ‖t • x‖ ^ 2 = t ^ 2 * s := fun t => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hσ : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (4 * (1 ^ 2 * s) - 1)) (4 * (1 ^ 2 * s) - 1) :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero _).hasDerivAt
  have hmono : Monotone Real.smoothTransition := Real.smoothTransition.monotone
  have hσ0 : 0 ≤ deriv Real.smoothTransition (4 * (1 ^ 2 * s) - 1) := hmono.deriv_nonneg
  have hsd : HasDerivAt (fun t : ℝ => t ^ 2 * s) (2 * s) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const s
  have hχd := hσ.comp (h := fun t : ℝ => 4 * (t ^ 2 * s) - 1) (1 : ℝ)
    ((hsd.const_mul 4).sub_const 1)
  have h := ((hχd.const_sub 1).mul hsd).add (hχd.mul (hL.add_const 1))
  refine ⟨_, ?_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)⟩
  · simp only [Function.comp_apply, one_pow, one_mul, one_smul]
    set χ := Real.smoothTransition (4 * s - 1) with hχ
    set χ' := deriv Real.smoothTransition (4 * (1 ^ 2 * s) - 1) with hχ'
    simp only [one_pow, one_mul] at hχ'
    have h0 : 0 ≤ χ := Real.smoothTransition.nonneg _
    have h1 : χ ≤ 1 := Real.smoothTransition.le_one _
    have hkey : 0 ≤ χ' * (4 * (2 * s)) * (level ε x + 1 - s) := by
      rcases le_or_gt s (1 / 2) with hle | hgt
      · exact mul_nonneg (mul_nonneg hσ0 (by positivity))
          (sub_nonneg.2 (norm_sq_le_level_add_one hε hle))
      · have : χ' = 0 := by
          have hev : Real.smoothTransition =ᶠ[𝓝 (4 * s - 1)] fun _ => (1 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) < 4 * s - 1 by linarith)] with u hu
            exact Real.smoothTransition.one_of_one_le (le_of_lt hu)
          rw [hχ', hev.deriv_eq, deriv_const]
        rw [this]; simp
    have hmain : 0 < (1 - χ) * (2 * s) + χ * d := by
      rcases h0.eq_or_lt with h | h
      · rw [← h]; simpa using hs
      · nlinarith
    rw [hχ'] at hkey
    linarith
  · simp only [radialLevel, e, Function.comp_apply, Pi.add_apply, Pi.mul_apply]

theorem radialLevel_le_one_iff {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 20) (x : E4) :
    radialLevel ε x ≤ 1 ↔ level ε x ≤ 0 := by
  unfold radialLevel
  set χ := Real.smoothTransition (4 * ‖x‖ ^ 2 - 1)
  rcases le_or_gt (‖x‖ ^ 2) (1 / 2) with h | h
  · have hl := level_neg hε hε' h
    refine iff_of_true ?_ hl.le
    have h0 : 0 ≤ χ := Real.smoothTransition.nonneg _
    have h1 : χ ≤ 1 := Real.smoothTransition.le_one _
    nlinarith
  · rw [show χ = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
    constructor <;> intro <;> linarith

/-- The radial map onto part of four-space. -/
def radialMap (ε : ℝ) (x : E4) : E4 := √(radialSq ε x) • x

theorem norm_radialMap_sq {ε : ℝ} (hε : 0 < ε) (x : E4) :
    ‖radialMap ε x‖ ^ 2 = radialLevel ε x := by
  rw [radialMap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (radialSq_pos hε x).le,
    radialSq_mul_norm_sq]

theorem contDiff_sqrt_radialSq {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ fun x : E4 => √(radialSq ε x) :=
  (contDiff_radialSq ε).sqrt fun x => (radialSq_pos hε x).ne'

theorem contDiff_radialMap {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (radialMap ε) :=
  (contDiff_sqrt_radialSq hε).smul contDiff_id

/-- Along every ray the length of the image grows with nonzero speed. -/
theorem radial_speed_pos {ε : ℝ} (hε : 0 < ε) (x : E4) :
    0 < √(radialSq ε x) + fderiv ℝ (fun x : E4 => √(radialSq ε x)) x x := by
  set φ := fun x : E4 => √(radialSq ε x) with hφdef
  have hφ : 0 < φ x := Real.sqrt_pos.2 (radialSq_pos hε x)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, add_zero]; exact hφ
  obtain ⟨d, hd, hψ⟩ := hasDerivAt_radialLevel_ray hε hx
  have hray : HasDerivAt (fun t : ℝ => φ (t • x)) (fderiv ℝ φ x x) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    exact
      (((contDiff_sqrt_radialSq hε).differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq
      (1 : ℝ) h1 (one_smul ℝ x).symm
  have h2 : HasDerivAt (fun t : ℝ => (t * φ (t • x)) ^ 2 * ‖x‖ ^ 2)
      (2 * φ x * (φ x + fderiv ℝ φ x x) * ‖x‖ ^ 2) 1 := by
    have := (((hasDerivAt_id (1 : ℝ)).mul hray).pow 2).mul_const (‖x‖ ^ 2)
    simpa [one_smul, mul_assoc] using this
  have e : (fun t : ℝ => (t * φ (t • x)) ^ 2 * ‖x‖ ^ 2) = fun t => radialLevel ε (t • x) := by
    funext t
    rw [← norm_radialMap_sq hε, radialMap, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hφdef]
    simp only [mul_pow, sq_abs]
    ring
  rw [e] at h2
  have := h2.unique hψ
  rw [← this] at hd
  have hs : 0 < 2 * φ x * ‖x‖ ^ 2 := by positivity
  have : 0 < (2 * φ x * ‖x‖ ^ 2) * (φ x + fderiv ℝ φ x x) := by linarith
  exact (pos_iff_pos_of_mul_pos this).1 hs

theorem isLocalDiffeomorph_radialMap {ε : ℝ} (hε : 0 < ε) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (radialMap ε) := fun x => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => (contDiff_radialMap hε).contDiffAt.contMDiffAt) ?_
  set φ := fun x : E4 => √(radialSq ε x) with hφdef
  have hd : HasFDerivAt (radialMap ε)
      (φ x • ContinuousLinearMap.id ℝ E4 + (fderiv ℝ φ x).smulRight x) x :=
    (((contDiff_sqrt_radialSq hε).differentiable (by simp) x).hasFDerivAt).smul (hasFDerivAt_id x)
  rw [mfderiv_eq_fderiv, hd.fderiv]
  set L := φ x • ContinuousLinearMap.id ℝ E4 + (fderiv ℝ φ x).smulRight x
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    have hφ : 0 < φ x := Real.sqrt_pos.2 (radialSq_pos hε x)
    simp only [L, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply] at hv
    set a := fderiv ℝ φ x v with ha
    have hv' : v = (-(a / φ x)) • x := by
      refine smul_right_injective E4 hφ.ne' ?_
      change φ x • v = φ x • (-(a / φ x)) • x
      rw [eq_neg_of_add_eq_zero_left hv, smul_smul, mul_neg, mul_div_cancel₀ _ hφ.ne', neg_smul]
    have h0 := congrArg (fderiv ℝ φ x) hv'
    rw [map_smul, smul_eq_mul, ← ha] at h0
    have : a * (φ x + fderiv ℝ φ x x) = 0 := by
      field_simp at h0
      linarith
    rcases mul_eq_zero.1 this with h | h
    · rw [hv', h, zero_div, neg_zero, zero_smul]
    · exact absurd h (radial_speed_pos hε x).ne'
  exact ⟨hinj, LinearMap.surjective_of_injective (f := L.toLinearMap) hinj⟩

theorem injective_radialMap {ε : ℝ} (hε : 0 < ε) : Injective (radialMap ε) := by
  intro x y h
  have hx : 0 < √(radialSq ε x) := Real.sqrt_pos.2 (radialSq_pos hε x)
  have hy : 0 < √(radialSq ε y) := Real.sqrt_pos.2 (radialSq_pos hε y)
  set c := √(radialSq ε x) / √(radialSq ε y)
  have hc : 0 < c := div_pos hx hy
  have hyx : y = c • x := by
    refine smul_right_injective E4 hy.ne' ?_
    simp only [smul_smul, c, mul_div_cancel₀ _ hy.ne']
    exact h.symm
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [hyx]
  have hmono : StrictMonoOn (fun t : ℝ => t * √(radialSq ε (t • x))) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun t ht => ?_
    · exact (continuous_id.mul ((contDiff_sqrt_radialSq hε).continuous.comp
        (continuous_id.smul continuous_const))).continuousOn
    rw [interior_Ioi] at ht
    have h1 : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have hd := (hasDerivAt_id t).mul
      ((((contDiff_sqrt_radialSq hε).differentiable (by simp) (t • x)).hasFDerivAt).comp_hasDerivAt
        t h1)
    rw [show (fun t : ℝ => t * √(radialSq ε (t • x))) =
      id * ((fun x : E4 => √(radialSq ε x)) ∘ fun s : ℝ => s • x) from rfl, hd.deriv]
    have hk := radial_speed_pos hε (t • x)
    simp only [map_smul, smul_eq_mul] at hk
    simpa [Function.comp_apply] using hk
  have he := congrArg (fun v => ‖v‖) h
  simp only [radialMap, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hyx,
    Real.norm_of_nonneg hc.le] at he
  have h1 : (fun t : ℝ => t * √(radialSq ε (t • x))) 1 =
      (fun t : ℝ => t * √(radialSq ε (t • x))) c := by
    simp only [one_smul, one_mul]
    refine mul_right_cancel₀ (norm_ne_zero_iff.2 hx0) ?_
    linear_combination he
  rw [hyx, ← hmono.injOn (mem_Ioi.2 one_pos) (mem_Ioi.2 hc) h1, one_smul]

theorem closedBall_subset_range_radialMap {ε : ℝ} (hε : 0 < ε) :
    closedBall (0 : E4) 1 ⊆ range (radialMap ε) := fun y hy => by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, by simp [radialMap]⟩
  set g := fun t : ℝ => t * √(radialSq ε (t • y)) with hg
  have hc : Continuous g := continuous_id.mul ((contDiff_sqrt_radialSq hε).continuous.comp
    (continuous_id.smul continuous_const))
  set M := 2 / ‖y‖ with hM
  have hyn : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
  have hy' := norm_pos_iff.2 hy0
  have hM0 : 0 ≤ M := by positivity
  have hbig : 1 ≤ g M := by
    have hn : ‖M • y‖ ^ 2 = 4 := by
      rw [norm_smul, Real.norm_of_nonneg hM0, hM, div_mul_cancel₀ _ hy'.ne']
      norm_num
    have hl : 1 ≤ radialLevel ε (M • y) := by
      rw [radialLevel, hn, Real.smoothTransition.one_of_one_le (by norm_num)]
      have := le_level hε (M • y)
      rw [hn] at this
      norm_num at this
      linarith
    have e : g M ^ 2 * ‖y‖ ^ 2 = radialLevel ε (M • y) := by
      rw [← norm_radialMap_sq hε, radialMap, norm_smul, norm_smul, hg,
        Real.norm_of_nonneg hM0, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      ring
    have hg0 : 0 ≤ g M := mul_nonneg hM0 (Real.sqrt_nonneg _)
    nlinarith [pow_le_one₀ (n := 2) hy'.le hyn]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hM0 hc.continuousOn
    (show (1 : ℝ) ∈ Icc (g 0) (g M) from ⟨by simp [hg], hbig⟩)
  refine ⟨t • y, ?_⟩
  rw [radialMap, smul_smul, mul_comm]
  exact (congrArg (· • y) ht).trans (one_smul ℝ y)

/-- **The smoothed bidisc is a ball.** -/
theorem exists_ball_level {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 20) :
    ∃ g : E4 → E4, IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (closedBall 0 1) ∧
      InjOn g (closedBall 0 1) ∧ g '' closedBall 0 1 = {x | level ε x ≤ 0} := by
  set R := radialMap ε with hR
  have hinj := injective_radialMap hε
  have hleft : ∀ x, invFun R (R x) = x := leftInverse_invFun hinj
  have hball : ∀ x, R x ∈ closedBall (0 : E4) 1 ↔ level ε x ≤ 0 := fun x => by
    rw [mem_closedBall_zero_iff, ← radialLevel_le_one_iff hε hε', ← norm_radialMap_sq hε,
      pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  refine ⟨invFun R, ?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := closedBall_subset_range_radialMap hε hy
    obtain ⟨Ψ, hx, hΨ⟩ := isLocalDiffeomorph_radialMap hε x
    have hmem : R x ∈ Ψ.target := by
      rw [show R x = Ψ.toPartialEquiv x from hΨ hx]
      exact Ψ.map_source hx
    refine ⟨Ψ.symm, hmem, fun z hz => ?_⟩
    have hz' := Ψ.map_target hz
    show invFun R z = Ψ.symm z
    conv_lhs => rw [← Ψ.right_inv hz]
    exact (congrArg (invFun R) (hΨ hz').symm).trans (hleft _)
  · intro a ha b hb e
    obtain ⟨x, rfl⟩ := closedBall_subset_range_radialMap hε ha
    obtain ⟨y, rfl⟩ := closedBall_subset_range_radialMap hε hb
    rw [hleft, hleft] at e
    exact congrArg R e
  · ext x
    refine ⟨?_, fun hx => ⟨R x, (hball x).2 hx, hleft x⟩⟩
    rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := closedBall_subset_range_radialMap hε hy
    rw [hleft]
    exact (hball z).1 hy

end HandleCalculus

end
