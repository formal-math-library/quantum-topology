/-
Shrunk spun discs: the radial function on them is Morse without local maxima.
-/
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.FoldedTrefoil
import Canon.Lemmas.Knot.RibbonDisc
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Spun discs of small symmetric knots

Let `P` be the profile of a symmetric knot of `ℝ³` and `m(a) = P₀(a)² (1 - a²)`, the squared
distance of the knot from its plane of symmetry.  If `m'` and `m''` have no common zero on
`[-1, 1]`, then after shrinking by a small factor `c > 0` the spun disc, carried into the ball,
misses the centre and the radial function is Morse on it without local maxima: its critical points
lie on the middle arc `b = 0`, where they are near those of `m`, and none of them is a maximum,
because the distance from the centre grows with `|b|`.

## Main statements

* `Knot.exists_small_spunDisc`: that shrunk disc.
* `Knot.exists_small_foldedTrefoil`: the case of the folded trefoil, a knotted example.
-/

open scoped Manifold ContDiff Topology
open Metric Set

namespace Knot

namespace RibbonSpun

variable {P : ℝ → EuclideanSpace ℝ (Fin 3)} {r ε : ℝ}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The squared distance of the knot from its plane of symmetry, as a function of `a = cos s`. -/
def offPlane (P : ℝ → EuclideanSpace ℝ (Fin 3)) (a : ℝ) : ℝ := P a 0 ^ 2 * (1 - a ^ 2)

/-- The squared distance of the knot from the origin, as a function of `a = cos s`. -/
def sqDist (P : ℝ → EuclideanSpace ℝ (Fin 3)) (a : ℝ) : ℝ :=
  offPlane P a + P a 1 ^ 2 + P a 2 ^ 2

/-- A positive multiple of the derivative of the profile of the radial function, at the factor
`√ε`. -/
noncomputable def slope (P : ℝ → EuclideanSpace ℝ (Fin 3)) (ε a : ℝ) : ℝ :=
  deriv (offPlane P) a * (1 + ε * sqDist P a) - 2 * ε * deriv (sqDist P) a * offPlane P a

/-- The derivative of `slope`. -/
noncomputable def slope' (P : ℝ → EuclideanSpace ℝ (Fin 3)) (ε a : ℝ) : ℝ :=
  deriv (deriv (offPlane P)) a * (1 + ε * sqDist P a) -
    ε * deriv (sqDist P) a * deriv (offPlane P) a -
    2 * ε * deriv (deriv (sqDist P)) a * offPlane P a

theorem contDiffOn_profile_coord (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun a => P a i) (Ioo (-r) r) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hP

theorem contDiffOn_offPlane (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r)) :
    ContDiffOn ℝ ∞ (offPlane P) (Ioo (-r) r) :=
  ((contDiffOn_profile_coord hP 0).pow 2).mul (by fun_prop)

theorem contDiffOn_sqDist (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r)) :
    ContDiffOn ℝ ∞ (sqDist P) (Ioo (-r) r) :=
  ((contDiffOn_offPlane hP).add ((contDiffOn_profile_coord hP 1).pow 2)).add
    ((contDiffOn_profile_coord hP 2).pow 2)

theorem hasDerivAt_slope (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r)) {a : ℝ} (ha : a ∈ Ioo (-r) r) :
    HasDerivAt (slope P ε) (slope' P ε a) a := by
  have hd : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Ioo (-r) r) →
      HasDerivAt f (deriv f a) a ∧ HasDerivAt (deriv f) (deriv (deriv f) a) a := by
    intro f hf
    have h1 : ContDiffOn ℝ 1 (deriv f) (Ioo (-r) r) :=
      hf.deriv_of_isOpen isOpen_Ioo (WithTop.coe_le_coe.2 le_top)
    exact ⟨((hf.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds ha)).hasDerivAt,
      ((h1.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds ha)).hasDerivAt⟩
  obtain ⟨hm, hm'⟩ := hd (contDiffOn_offPlane hP)
  obtain ⟨hn, hn'⟩ := hd (contDiffOn_sqDist hP)
  refine ((hm'.fun_mul ((hn.const_mul ε).const_add 1)).fun_sub
    ((hn'.const_mul (2 * ε)).fun_mul hm)).congr_deriv ?_
  rw [slope']
  ring

/-- For small `ε` the function `slope` has only simple zeros, and `ε m < 1`. -/
theorem eventually_simple_zeros (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hm : ∀ a ∈ Icc (-1 : ℝ) 1, deriv (offPlane P) a ≠ 0 ∨ deriv (deriv (offPlane P)) a ≠ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ a ∈ Icc (-1 : ℝ) 1,
      (slope P ε a ≠ 0 ∨ slope' P ε a ≠ 0) ∧ ε * offPlane P a < 1 := by
  have hsub : Icc (-1 : ℝ) 1 ⊆ Ioo (-r) r := fun a ha => ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hcl : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ioo (-r) r) →
      Continuous fun a : ℝ => f (max (-1) (min 1 a)) := fun hf =>
    hf.comp_continuous (by fun_prop) fun a =>
      hsub ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hd1 : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Ioo (-r) r) →
      Continuous (fun a : ℝ => f (max (-1) (min 1 a))) ∧
        Continuous (fun a : ℝ => deriv f (max (-1) (min 1 a))) ∧
        Continuous (fun a : ℝ => deriv (deriv f) (max (-1) (min 1 a))) := by
    intro f hf
    have h1 : ContDiffOn ℝ 1 (deriv f) (Ioo (-r) r) :=
      hf.deriv_of_isOpen isOpen_Ioo (WithTop.coe_le_coe.2 le_top)
    exact ⟨hcl hf.continuousOn, hcl h1.continuousOn,
      hcl (h1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)⟩
  obtain ⟨c0, c1, c2⟩ := hd1 (contDiffOn_offPlane hP)
  obtain ⟨d0, d1, d2⟩ := hd1 (contDiffOn_sqDist hP)
  refine (isCompact_Icc.eventually_forall_of_forall_eventually (P := fun ε a => a ∈ Icc (-1 : ℝ) 1 →
    (slope P ε a ≠ 0 ∨ slope' P ε a ≠ 0) ∧ ε * offPlane P a < 1) fun a ha => ?_).mono
      fun ε h a ha => h a ha ha
  set C : ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    (slope P q.1 (max (-1) (min 1 q.2)), slope' P q.1 (max (-1) (min 1 q.2)),
      q.1 * offPlane P (max (-1) (min 1 q.2))) with hC
  have hCc : Continuous C := by
    have e0 := c0.comp (continuous_snd (X := ℝ))
    have e1 := c1.comp (continuous_snd (X := ℝ))
    have e2 := c2.comp (continuous_snd (X := ℝ))
    have f0 := d0.comp (continuous_snd (X := ℝ))
    have f1 := d1.comp (continuous_snd (X := ℝ))
    have f2 := d2.comp (continuous_snd (X := ℝ))
    simp only [Function.comp_def] at e0 e1 e2 f0 f1 f2
    simp only [C, slope, slope']
    fun_prop
  have hopen : IsOpen {q : ℝ × ℝ × ℝ | (q.1 ≠ 0 ∨ q.2.1 ≠ 0) ∧ q.2.2 < 1} :=
    ((isOpen_ne_fun (f := fun q : ℝ × ℝ × ℝ => q.1) continuous_fst continuous_const).union
      (isOpen_ne_fun (f := fun q : ℝ × ℝ × ℝ => q.2.1) (by fun_prop) continuous_const)).inter
      (isOpen_lt (f := fun q : ℝ × ℝ × ℝ => q.2.2) (by fun_prop) continuous_const)
  have hmem : C (0, a) ∈ {q : ℝ × ℝ × ℝ | (q.1 ≠ 0 ∨ q.2.1 ≠ 0) ∧ q.2.2 < 1} := by
    simp [C, slope, slope', clamp_eq ha, hm a ha]
  have hev := hCc.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)
  filter_upwards [hev] with q hq hqa
  simpa [C, clamp_eq hqa] using hq

/-- The profile `B`: the radial function along the disc shrunk by `√ε` is a decreasing function
of `B(a) (1 - a² - b²)`. -/
noncomputable def weight (P : ℝ → EuclideanSpace ℝ (Fin 3)) (ε a : ℝ) : ℝ :=
  ε * P a 0 ^ 2 / (1 + ε * sqDist P a) ^ 2

/-- The function of which the radial function along the shrunk disc is a decreasing function. -/
noncomputable def level (P : ℝ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  weight P ε z.1 * (1 - z.1 ^ 2 - z.2 ^ 2)

theorem sqDist_nonneg {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) : 0 ≤ sqDist P a := by
  have : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  rw [sqDist, offPlane]
  positivity

theorem den_pos (hε : 0 < ε) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) : 0 < 1 + ε * sqDist P a := by
  nlinarith [mul_nonneg hε.le (sqDist_nonneg (P := P) ha)]

theorem weight_pos (hε : 0 < ε) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hpos : 0 < P a 0) :
    0 < weight P ε a :=
  div_pos (by positivity) (pow_pos (den_pos hε ha) 2)

theorem contDiffAt_weight (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r)) (hε : 0 < ε) {a : ℝ}
    (ha : a ∈ Ioo (-r) r) (ha1 : a ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ 2 (weight P ε) a := by
  have h0 := ((contDiffOn_profile_coord hP 0).contDiffAt (isOpen_Ioo.mem_nhds ha)).of_le
    (m := 2) (WithTop.coe_le_coe.2 le_top)
  have hn := ((contDiffOn_sqDist hP).contDiffAt (isOpen_Ioo.mem_nhds ha)).of_le
    (m := 2) (WithTop.coe_le_coe.2 le_top)
  exact (contDiffAt_const.mul (h0.pow 2)).div ((contDiffAt_const.add (contDiffAt_const.mul hn)).pow 2)
    (pow_ne_zero 2 (den_pos hε ha1).ne')

theorem mem_Ioo_of_lt_one {a b : ℝ} (hz : a ^ 2 + b ^ 2 < 1) : a ∈ Ioo (-1 : ℝ) 1 := by
  constructor <;> nlinarith [sq_nonneg b]

theorem contDiffAt_level (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r)) (hε : 0 < ε)
    {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 < 1) : ContDiffAt ℝ 2 (level P ε) z := by
  have h := mem_Ioo_of_lt_one hz
  exact ((contDiffAt_weight hP hε ⟨by linarith [h.1], by linarith [h.2]⟩
    (Ioo_subset_Icc_self h)).comp z contDiffAt_fst).mul (by fun_prop)

theorem level_pos (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0) (hε : 0 < ε) {z : ℝ × ℝ}
    (hz : z.1 ^ 2 + z.2 ^ 2 < 1) : 0 < level P ε z :=
  mul_pos (weight_pos hε (Ioo_subset_Icc_self (mem_Ioo_of_lt_one hz))
    (hpos _ (Ioo_subset_Icc_self (mem_Ioo_of_lt_one hz)))) (by linarith)

theorem hasFDerivAt_level (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r)) (hε : 0 < ε)
    {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 < 1) :
    HasFDerivAt (level P ε)
      ((deriv (weight P ε) z.1 * (1 - z.1 ^ 2 - z.2 ^ 2) - 2 * z.1 * weight P ε z.1) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(2 * z.2 * weight P ε z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h := mem_Ioo_of_lt_one hz
  have hw : HasDerivAt (weight P ε) (deriv (weight P ε) z.1) z.1 :=
    ((contDiffAt_weight hP hε ⟨by linarith [h.1], by linarith [h.2]⟩
      (Ioo_subset_Icc_self h)).differentiableAt (by norm_num)).hasDerivAt
  have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  refine ((hw.comp_hasFDerivAt z hf).fun_mul
    (((hf.pow 2).const_sub 1).fun_sub (hs.pow 2))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp
  ring

/-- The derivative of the profile `B(a) (1 - a²)` is a positive multiple of `slope`. -/
theorem hasDerivAt_profile (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r)) (hε : 0 < ε) {a : ℝ}
    (ha : a ∈ Ioo (-r) r) (ha1 : a ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun a => weight P ε a * (1 - a ^ 2))
      (ε * slope P ε a / (1 + ε * sqDist P a) ^ 3) a := by
  have hm : HasDerivAt (offPlane P) (deriv (offPlane P) a) a :=
    (((contDiffOn_offPlane hP).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds ha)).hasDerivAt
  have hn : HasDerivAt (sqDist P) (deriv (sqDist P) a) a :=
    (((contDiffOn_sqDist hP).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds ha)).hasDerivAt
  have hd := den_pos (P := P) hε ha1
  have h := (hm.const_mul ε).fun_div (((hn.const_mul ε).const_add 1).pow 2) (pow_ne_zero 2 hd.ne')
  have he : (fun a => weight P ε a * (1 - a ^ 2)) =
      fun a => ε * offPlane P a / (1 + ε * sqDist P a) ^ 2 := by
    funext t
    rw [weight, offPlane]
    ring
  rw [he]
  refine h.congr_deriv ?_
  rw [slope]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

/-- At a critical point the Hessian of `level` is non-degenerate. -/
theorem hessian_level_injective (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0) (hε : 0 < ε)
    (hsimple : ∀ a ∈ Icc (-1 : ℝ) 1, slope P ε a ≠ 0 ∨ slope' P ε a ≠ 0)
    {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 < 1) (hcrit : fderiv ℝ (level P ε) z = 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ (level P ε)) z) := by
  obtain ⟨a, b⟩ := z
  simp only at hz
  have hI := mem_Ioo_of_lt_one hz
  have haI : a ∈ Ioo (-r) r := ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have ha1 := Ioo_subset_Icc_self hI
  rw [(hasFDerivAt_level hr hP hε hz).fderiv] at hcrit
  have hX := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (1, 0)) hcrit
  have hY := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (0, 1)) hcrit
  simp at hX hY
  have hwpos := weight_pos hε ha1 (hpos a ha1)
  have hb : b = 0 := by
    rcases hY with h | h
    · exact h
    · exact absurd h hwpos.ne'
  subst hb
  -- the derivative along the middle arc
  have hprof : ∀ᶠ t in 𝓝 a, deriv (weight P ε) t * (1 - t ^ 2) - 2 * t * weight P ε t =
      ε * slope P ε t / (1 + ε * sqDist P t) ^ 3 := by
    filter_upwards [isOpen_Ioo.mem_nhds hI] with t ht
    have hw : HasDerivAt (weight P ε) (deriv (weight P ε) t) t :=
      ((contDiffAt_weight hP hε ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (Ioo_subset_Icc_self ht)).differentiableAt (by norm_num)).hasDerivAt
    have h2 := hw.fun_mul ((((hasDerivAt_id t).fun_pow 2)).const_sub 1)
    have h3 := h2.unique (hasDerivAt_profile hP hε
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (Ioo_subset_Icc_self ht))
    rw [← h3]
    simp
    ring
  have hd := den_pos (P := P) hε ha1
  have hslope : slope P ε a = 0 := by
    have h0 : ε * slope P ε a / (1 + ε * sqDist P a) ^ 3 = 0 := by
      rw [← hprof.self_of_nhds]
      linarith
    rcases div_eq_zero_iff.1 h0 with h | h
    · exact (mul_eq_zero.1 h).resolve_left hε.ne'
    · exact absurd h (pow_ne_zero 3 hd.ne')
  have hslope' := (hsimple a ha1).resolve_left (not_not.2 hslope)
  have hn : HasDerivAt (sqDist P) (deriv (sqDist P) a) a :=
    (((contDiffOn_sqDist hP).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds haI)).hasDerivAt
  have hquot : HasDerivAt (fun t => ε * slope P ε t / (1 + ε * sqDist P t) ^ 3)
      (ε * slope' P ε a / (1 + ε * sqDist P a) ^ 3) a := by
    refine (((hasDerivAt_slope hP haI).const_mul ε).fun_div
      (((hn.const_mul ε).const_add 1).pow 3) (pow_ne_zero 3 hd.ne')).congr_deriv ?_
    simp only [Pi.pow_apply]
    rw [hslope]
    field_simp
    ring
  have hp := hquot.congr_of_eventuallyEq hprof
  -- the partial derivatives
  have hw : HasDerivAt (weight P ε) (deriv (weight P ε) a) a :=
    ((contDiffAt_weight hP hε haI ha1).differentiableAt (by norm_num)).hasDerivAt
  have hw' : HasDerivAt (deriv (weight P ε)) (deriv (deriv (weight P ε)) a) a :=
    (((contDiffAt_weight hP hε haI ha1).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt
  have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (a, 0) :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (a, 0) :=
    hasFDerivAt_snd
  have hXd : HasFDerivAt (fun z : ℝ × ℝ =>
      deriv (weight P ε) z.1 * (1 - z.1 ^ 2 - z.2 ^ 2) - 2 * z.1 * weight P ε z.1)
      ((ε * slope' P ε a / (1 + ε * sqDist P a) ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ) (a, 0) := by
    have h1 := hp.comp_hasFDerivAt (a, (0 : ℝ)) hf
    have h2 := h1.fun_sub ((hw'.comp_hasFDerivAt (a, (0 : ℝ)) hf).fun_mul (hs.pow 2))
    have he : (fun z : ℝ × ℝ =>
        deriv (weight P ε) z.1 * (1 - z.1 ^ 2 - z.2 ^ 2) - 2 * z.1 * weight P ε z.1) =
        fun z : ℝ × ℝ => (deriv (weight P ε) z.1 * (1 - z.1 ^ 2) - 2 * z.1 * weight P ε z.1) -
          deriv (weight P ε) z.1 * z.2 ^ 2 := by
      funext z
      ring
    rw [he]
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  have hYd : HasFDerivAt (fun z : ℝ × ℝ => -(2 * z.2 * weight P ε z.1))
      ((-(2 * weight P ε a)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, 0) := by
    refine (((hs.const_mul 2).fun_mul (hw.comp_hasFDerivAt (a, (0 : ℝ)) hf)).fun_neg).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp
    ring
  have hev : fderiv ℝ (level P ε) =ᶠ[𝓝 (a, (0 : ℝ))] fun z : ℝ × ℝ =>
      (deriv (weight P ε) z.1 * (1 - z.1 ^ 2 - z.2 ^ 2) - 2 * z.1 * weight P ε z.1) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(2 * z.2 * weight P ε z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    filter_upwards [(isOpen_lt (f := fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) (by fun_prop)
      continuous_const).mem_nhds (show (a, (0 : ℝ)).1 ^ 2 + (a, (0 : ℝ)).2 ^ 2 < 1 from hz)] with w hw
    exact (hasFDerivAt_level hr hP hε hw).fderiv
  rw [hev.fderiv_eq, ((hXd.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).fun_add
    (hYd.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).fderiv, injective_iff_map_eq_zero]
  intro u hu
  have h1 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (1, 0)) hu
  have h2 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (0, 1)) hu
  simp [hε.ne', hslope', hd.ne', hwpos.ne'] at h1 h2
  exact Prod.ext h1 h2

/-- The radius as a function of `level`. -/
noncomputable def radiusOfLevel (t : ℝ) : ℝ := √(2 / (1 + 2 * √t) - 1)

/-- Above the middle arc the parameter `level` decreases as `|b|` grows. -/
theorem not_isLocalMin_level (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0) (hε : 0 < ε) {z : ℝ × ℝ}
    (hz : z.1 ^ 2 + z.2 ^ 2 < 1) : ¬ IsLocalMin (level P ε) z := by
  intro h
  obtain ⟨a, b⟩ := z
  have hI := Ioo_subset_Icc_self (mem_Ioo_of_lt_one hz)
  have hw := weight_pos (P := P) hε hI (hpos a hI)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ t > 0, b ^ 2 < (b + t * σ) ^ 2 := by
    by_cases hb : 0 ≤ b
    · exact ⟨1, fun t ht => by nlinarith⟩
    · exact ⟨-1, fun t ht => by nlinarith⟩
  have hc : Continuous fun t : ℝ => ((a, b + t * σ) : ℝ × ℝ) := by fun_prop
  have ht : Filter.Tendsto (fun t : ℝ => ((a, b + t * σ) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (a, b)) := by
    have := hc.tendsto 0
    simp only [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, hle, ht0⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  simp only [level] at hle
  nlinarith [hσ t ht0]

/-- The square root of one minus the squares of the two parameters. -/
noncomputable def third (z : ℝ × ℝ) : ℝ := √(1 - z.1 ^ 2 - z.2 ^ 2)

/-- The parametrization of the inside of the shrunk disc in the ball. -/
noncomputable def param (P : ℝ → EuclideanSpace ℝ (Fin 3)) (z : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  halfSpaceToBall (spunPoint P z.1 z.2 (third z))

theorem third_pos {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 < 1) : 0 < third z :=
  Real.sqrt_pos.2 (by linarith)

theorem third_sq {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 1) : third z ^ 2 = 1 - z.1 ^ 2 - z.2 ^ 2 :=
  Real.sq_sqrt (by linarith)

theorem radicand_eq {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    1 - 4 * y / (x + 2 * y) = 2 / (1 + 2 * (y / x)) - 1 := by
  have h1 : x + 2 * y ≠ 0 := by positivity
  have h2 : 1 + 2 * (y / x) ≠ 0 := by positivity
  field_simp
  ring

/-- A knot with a symmetric profile never has zero velocity, so the parametrization of the disc
is an immersion. -/
theorem injective_fderiv_spun (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hK : ∀ s, K 0 s = !₂[P (Real.cos s) 0 * Real.sin s, P (Real.cos s) 1, P (Real.cos s) 2])
    {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 < 1) :
    Function.Injective (fderiv ℝ (fun z => spunPoint P z.1 z.2 (third z)) z) := by
  obtain ⟨a, b⟩ := z
  simp only at hz
  have hI := mem_Ioo_of_lt_one hz
  have haI : a ∈ Ioo (-r) r := ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hPd : ∀ i, HasDerivAt (fun t => P t i) (deriv (fun t => P t i) a) a := fun i =>
    (((contDiffOn_profile_coord hP i).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds haI)).hasDerivAt
  have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (a, b) :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) :=
    hasFDerivAt_snd
  have ht : HasFDerivAt third _ (a, b) :=
    (Real.hasDerivAt_sqrt (show (1 - (a, b).1 ^ 2 - (a, b).2 ^ 2 : ℝ) ≠ 0 by
      simp only; linarith)).comp_hasFDerivAt (a, b) (((hf.pow 2).const_sub 1).fun_sub (hs.pow 2))
  have hd : 0 < √(1 - a ^ 2 - b ^ 2) := third_pos (z := (a, b)) hz
  have hPf : ∀ i, HasFDerivAt (fun z : ℝ × ℝ => P z.1 i)
      (deriv (fun t => P t i) a • ContinuousLinearMap.fst ℝ ℝ ℝ) (a, b) :=
    fun i => HasDerivAt.comp_hasFDerivAt (h₂ := fun t => P t i) (a, b) (hPd i) hf
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hdiff : DifferentiableAt ℝ (fun z => spunPoint P z.1 z.2 (third z)) (a, b) := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact ((hPf 0).fun_mul hs).differentiableAt
    · exact (hPf 1).differentiableAt
    · exact (hPf 2).differentiableAt
    · exact ((hPf 0).fun_mul ht).differentiableAt
  have hcoord : ∀ (i : Fin 4) (D : ℝ × ℝ →L[ℝ] ℝ),
      HasFDerivAt (fun z => spunPoint P z.1 z.2 (third z) i) D (a, b) → D u = 0 := by
    intro i D hD
    have h1 := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp (a, b)
      hdiff.hasFDerivAt).unique hD
    rw [← h1]
    simp [hu]
  have e0 := hcoord 0 _ ((hPf 0).fun_mul hs)
  have e1 := hcoord 1 _ (hPf 1)
  have e2 := hcoord 2 _ (hPf 2)
  have e3 := hcoord 3 _ ((hPf 0).fun_mul ht)
  simp [third] at e0 e1 e2 e3
  set p := P a 0 with hp
  set p' := deriv (fun t => P t 0) a
  have hp0 : 0 < p := hpos a (Ioo_subset_Icc_self hI)
  set d := √(1 - a ^ 2 - b ^ 2) with hdd
  have hd2 : d ^ 2 = 1 - a ^ 2 - b ^ 2 := Real.sq_sqrt (by linarith)
  have key : (p' * (1 - a ^ 2) - p * a) * u.1 = 0 := by
    field_simp at e3
    linear_combination b * e0 + e3 - (p' * u.1) * hd2
  by_cases hu1 : u.1 = 0
  · rw [hu1] at e0
    simp at e0
    exact Prod.ext hu1 (e0.resolve_left hp0.ne')
  · exfalso
    have hk := (mul_eq_zero.1 key).resolve_right hu1
    have hd1 := e1.resolve_right hu1
    have hd2' := e2.resolve_right hu1
    -- then the knot stops at the parameter `arccos a`
    set s := Real.arccos a
    have hcos : Real.cos s = a := Real.cos_arccos hI.1.le hI.2.le
    have hc : HasDerivAt (fun s => Real.cos s) (-Real.sin s) s := Real.hasDerivAt_cos s
    apply K.deriv_ne_zero 0 s
    have hKd : DifferentiableAt ℝ (K 0) s := ((K.contDiff 0).differentiable (by simp)) s
    ext i
    have h1 := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      (x := K 0 s)).comp_hasDerivAt s hKd.hasDerivAt
    have hfun : (fun t => K 0 t i) =
        fun t => (!₂[P (Real.cos t) 0 * Real.sin t, P (Real.cos t) 1, P (Real.cos t) 2] :
          EuclideanSpace ℝ (Fin 3)) i := funext fun t => by rw [hK]
    have h2 : HasDerivAt (fun t => K 0 t i) (deriv (K 0) s i) s := h1
    rw [hfun] at h2
    have hPi : ∀ j, HasDerivAt (fun t => P (Real.cos t) j)
        (deriv (fun t => P t j) a * -Real.sin s) s := fun j =>
      HasDerivAt.comp (h₂ := fun t => P t j) s (by rw [hcos]; exact hPd j) hc
    have hsin : Real.sin s ^ 2 = 1 - a ^ 2 := by rw [← hcos]; linarith [Real.sin_sq_add_cos_sq s]
    fin_cases i
    · have h3 := h2.unique (by simpa using (hPi 0).fun_mul (Real.hasDerivAt_sin s))
      simp [hcos] at h3 ⊢
      rw [h3]
      linear_combination (-1 : ℝ) * hk - p' * hsin
    · have h3 := h2.unique (by simpa using hPi 1)
      simpa [hd1] using h3
    · have h3 := h2.unique (by simpa using hPi 2)
      simpa [hd2'] using h3

/-- **The shrunk disc.**  Its interior, its centre and the radial function on it. -/
theorem conditions_of_small {c : ℝ} (hc : 0 < c) (hr : 1 < r) (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r))
    (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hK : ∀ s, K 0 s = !₂[c * P (Real.cos s) 0 * Real.sin s, c * P (Real.cos s) 1,
      c * P (Real.cos s) 2])
    (hsimple : ∀ a ∈ Icc (-1 : ℝ) 1,
      (slope P (c ^ 2) a ≠ 0 ∨ slope' P (c ^ 2) a ≠ 0) ∧ c ^ 2 * offPlane P a < 1) :
    IsSlice.IsSurface K.toSphere (halfSpaceToBall '' spunDisc fun a => c • P a) 0 ∧
      (0 : EuclideanSpace ℝ (Fin 4)) ∉ halfSpaceToBall '' spunDisc (fun a => c • P a) ∧
      (∀ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)),
        IsOpen V → ContDiffOn ℝ ∞ φ V → MapsTo φ V (halfSpaceToBall '' spunDisc fun a => c • P a) →
          ∀ q ∈ V, Function.Injective (fderiv ℝ φ q) → fderiv ℝ (fun r => ‖φ r‖) q = 0 →
            Function.Injective (fderiv ℝ (fderiv ℝ fun r => ‖φ r‖) q)) ∧
      ∀ p ∈ halfSpaceToBall '' spunDisc (fun a => c • P a), ‖p‖ < 1 →
        ¬ IsLocalMaxOn (fun x => ‖x‖) (halfSpaceToBall '' spunDisc fun a => c • P a) p := by
  set Q := fun a => c • P a with hQdef
  have hQ : ContDiffOn ℝ ∞ Q (Ioo (-r) r) := hP.const_smul c
  have hQ0 : ∀ a i, Q a i = c * P a i := fun a i => rfl
  have hQpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < Q a 0 := fun a ha => mul_pos hc (hpos a ha)
  have hQK : ∀ s, K 0 s = !₂[Q (Real.cos s) 0 * Real.sin s, Q (Real.cos s) 1, Q (Real.cos s) 2] :=
    hK
  have hS : IsSlice.IsSurface K.toSphere (halfSpaceToBall '' spunDisc Q) 0 :=
    isSliceSurface_spunDisc hr hQ hQpos hQK
  have hε : 0 < c ^ 2 := by positivity
  -- the squared length of a point of the disc
  have hnormsq : ∀ a b d : ℝ, a ^ 2 + b ^ 2 + d ^ 2 = 1 →
      ‖spunPoint Q a b d‖ ^ 2 = c ^ 2 * sqDist P a := by
    intro a b d h
    rw [norm_sq_eq_sum_four]
    simp [spunPoint, hQ0, sqDist, offPlane]
    linear_combination (c ^ 2 * P a 0 ^ 2) * h
  have h3 : ∀ {a b d : ℝ}, a ^ 2 + b ^ 2 + d ^ 2 = 1 → 0 ≤ d → (-1 : ℝ) < spunPoint Q a b d 3 :=
    fun h hd => by
      rw [spunPoint_apply_three]
      nlinarith [mul_nonneg (hQpos _ (mem_Icc_of_sq_add_sq_add_sq h)).le hd]
  have hz0 : (0 : EuclideanSpace ℝ (Fin 4)) ∉ halfSpaceToBall '' spunDisc Q := by
    rintro ⟨p, ⟨a, b, d, h, hd, rfl⟩, h0⟩
    have h1 := norm_sq_halfSpaceToBall (h3 h hd)
    have hden := halfSpaceToBall_den_pos (h3 h hd)
    rw [h0, hnormsq a b d h, spunPoint_apply_three, hQ0] at h1
    rw [hnormsq a b d h, spunPoint_apply_three, hQ0] at hden
    have h1' : 4 * (c * P a 0 * d) / (c ^ 2 * sqDist P a + 2 * (c * P a 0 * d) + 1) = 1 := by
      rw [norm_zero] at h1
      linarith
    rw [div_eq_one_iff_eq hden.ne'] at h1'
    have hI := mem_Icc_of_sq_add_sq_add_sq h
    have hlt : c ^ 2 * P a 0 ^ 2 * d ^ 2 < 1 := by
      refine lt_of_le_of_lt ?_ (hsimple a hI).2
      rw [offPlane, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg b]) (sq_nonneg _)) hε.le
    have hn : c ^ 2 * P a 0 ^ 2 * d ^ 2 ≤ c ^ 2 * sqDist P a := by
      rw [sqDist, offPlane, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      have : P a 0 ^ 2 * d ^ 2 ≤ P a 0 ^ 2 * (1 - a ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg b]) (sq_nonneg _)
      nlinarith [sq_nonneg (P a 1), sq_nonneg (P a 2)]
    have hx : c * P a 0 * d = 1 := by nlinarith [sq_nonneg (c * P a 0 * d - 1)]
    nlinarith [congrArg (fun x : ℝ => x ^ 2) hx]
  have hU : IsOpen {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1} := isOpen_lt (by fun_prop) continuous_const
  have h3' : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < 1 → (-1 : ℝ) < spunPoint Q z.1 z.2 (third z) 3 :=
    fun z hz => h3 (by rw [third_sq hz.le]; ring) (third_pos hz).le
  have hspun : ContDiffOn ℝ ∞ (fun z => spunPoint Q z.1 z.2 (third z))
      {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1} := by
    have hq : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => Q z.1 i) {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1} :=
      fun i => (contDiffOn_profile_coord hQ i).comp contDiffOn_fst fun z hz => by
        have := mem_Ioo_of_lt_one hz
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have ht : ContDiffOn ℝ ∞ third {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1} :=
      ContDiffOn.sqrt (by fun_prop) fun z (hz : z.1 ^ 2 + z.2 ^ 2 < 1) => by linarith
    refine contDiffOn_euclidean.2 fun i => ?_
    fin_cases i
    · exact (hq 0).mul contDiffOn_snd
    · exact hq 1
    · exact hq 2
    · exact (hq 0).mul ht
  have hG : ContDiffOn ℝ ∞ (param Q) {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1} :=
    contDiffOn_halfSpaceToBall.comp hspun fun z hz => h3' z hz
  have himm : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < 1 → Function.Injective (fderiv ℝ (param Q) z) := by
    intro z hz
    have hd1 : DifferentiableAt ℝ halfSpaceToBall (spunPoint Q z.1 z.2 (third z)) :=
      (contDiffOn_halfSpaceToBall.contDiffAt
        (isOpen_setOf_neg_one_lt_apply_three.mem_nhds (h3' z hz))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun z => spunPoint Q z.1 z.2 (third z)) z :=
      (hspun.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    rw [show param Q = halfSpaceToBall ∘ fun z => spunPoint Q z.1 z.2 (third z) from rfl,
      fderiv_comp z hd1 hd2, ContinuousLinearMap.coe_comp]
    exact (injective_fderiv_halfSpaceToBall (h3' z hz)).comp
      (injective_fderiv_spun hr hQ hQpos hQK hz)
  have hmaps : MapsTo (param Q) {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}
      (halfSpaceToBall '' spunDisc Q) := fun z (hz : z.1 ^ 2 + z.2 ^ 2 < 1) =>
    ⟨_, ⟨z.1, z.2, third z, by rw [third_sq hz.le]; ring, (third_pos hz).le, rfl⟩, rfl⟩
  have hsurj : halfSpaceToBall '' spunDisc Q ∩ ball 0 1 ⊆
      param Q '' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1} := by
    rintro _ ⟨⟨p, ⟨a, b, d, h, hd, rfl⟩, rfl⟩, hlt⟩
    have hd0 : 0 < d := by
      refine hd.lt_of_ne fun h0 => ?_
      subst h0
      exact (mem_ball_zero_iff.1 hlt).ne (mem_sphere_zero_iff_norm.1
        ((halfSpaceToBall_mem_sphere_iff (h3 h le_rfl)).2 (by simp [spunPoint])))
    refine ⟨(a, b), show a ^ 2 + b ^ 2 < 1 by nlinarith, ?_⟩
    have ht : third (a, b) = d := by
      show √(1 - a ^ 2 - b ^ 2) = d
      rw [show 1 - a ^ 2 - b ^ 2 = d ^ 2 by linarith, Real.sqrt_sq hd]
    rw [param, ht]
  have hnorm : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < 1 →
      ‖param Q z‖ = radiusOfLevel (level P (c ^ 2) z) := by
    intro z hz
    have h : z.1 ^ 2 + z.2 ^ 2 + third z ^ 2 = 1 := by rw [third_sq hz.le]; ring
    have hI := mem_Icc_of_sq_add_sq_add_sq h
    have hy : 0 ≤ c * P z.1 0 * third z :=
      mul_nonneg (hQpos _ hI).le (third_pos hz).le
    have hsq : √(level P (c ^ 2) z) = c * P z.1 0 * third z / (1 + c ^ 2 * sqDist P z.1) := by
      rw [show level P (c ^ 2) z =
        (c * P z.1 0 * third z / (1 + c ^ 2 * sqDist P z.1)) ^ 2 by
          rw [level, weight, div_pow, mul_pow, mul_pow, third_sq hz.le]; ring,
        Real.sqrt_sq (div_nonneg hy (den_pos hε hI).le)]
    rw [radiusOfLevel, hsq, ← radicand_eq (den_pos hε hI) hy, ← Real.sqrt_sq (norm_nonneg _),
      param, norm_sq_halfSpaceToBall (h3' z hz), hnormsq _ _ _ h, spunPoint_apply_three, hQ0]
    congr 1
    ring
  have hrad : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < 1 →
      0 < 2 / (1 + 2 * √(level P (c ^ 2) z)) - 1 := by
    intro z hz
    have : 0 < ‖param Q z‖ := norm_pos_iff.2 fun h => hz0 (h ▸ hmaps hz)
    rw [hnorm z hz, radiusOfLevel, Real.sqrt_pos] at this
    exact this
  refine ⟨hS, hz0, ?_, ?_⟩
  · refine radial_nondegenerate_of_param hS hU hG himm hsurj ?_
      (F := level P (c ^ 2)) (ψ := radiusOfLevel) (fun z hz => contDiffAt_level hr hP hε hz)
      ?_ ?_ hnorm
      (fun z hz h => hessian_level_injective hr hP hpos hε (fun a ha => (hsimple a ha).1) hz h)
    · intro z (hz : z.1 ^ 2 + z.2 ^ 2 < 1) N hN
      have hsum : z.1 ^ 2 + z.2 ^ 2 + third z ^ 2 = 1 := by rw [third_sq hz.le]; ring
      have hU' : (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) ⁻¹' N ∈ 𝓝 (z.1, z.2, third z) := by
        have hc' : Continuous fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1) : ℝ × ℝ) := by fun_prop
        exact hc'.continuousAt.preimage_mem_nhds (by simpa using hN)
      obtain ⟨W, hW, hWS⟩ := exists_nhds_spunDisc hr hQ hQpos hQK hsum hU'
      have hcont : ContinuousAt ballToHalfSpace (param Q z) :=
        (contDiffOn_ballToHalfSpace.contDiffAt (isOpen_setOf_apply_three_lt_one.mem_nhds
          (halfSpaceToBall_apply_three_lt (h3' z hz)))).continuousAt
      have hpre : ballToHalfSpace ⁻¹' W ∈ 𝓝 (param Q z) := hcont.preimage_mem_nhds (by
        rw [param, ballToHalfSpace_halfSpaceToBall (h3' z hz)]
        exact hW)
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, hpre, ?_⟩
      rintro x ⟨hxW, p, hp, rfl⟩
      obtain ⟨a', b', d', h', hd', rfl⟩ := id hp
      have hpW : spunPoint Q a' b' d' ∈ W := by
        have := hxW
        rwa [mem_preimage, ballToHalfSpace_halfSpaceToBall (h3 h' hd')] at this
      obtain ⟨a, b, d, hN', habd, hd, he⟩ := hWS _ ⟨hp, hpW⟩
      refine ⟨(a, b), hN', ?_⟩
      have ht : third (a, b) = d := by
        show √(1 - a ^ 2 - b ^ 2) = d
        rw [show 1 - a ^ 2 - b ^ 2 = d ^ 2 by linarith, Real.sqrt_sq hd]
      rw [param, ht, he]
    · intro z hz
      have hl := level_pos hpos hε hz
      have h1 : ContDiffAt ℝ 2 (fun t => √t) (level P (c ^ 2) z) := Real.contDiffAt_sqrt hl.ne'
      have h2 : ContDiffAt ℝ 2 (fun t => 2 / (1 + 2 * √t) - 1) (level P (c ^ 2) z) :=
        (contDiffAt_const.div (contDiffAt_const.add (contDiffAt_const.mul h1))
          (by have := Real.sqrt_nonneg (level P (c ^ 2) z); positivity)).sub contDiffAt_const
      exact ContDiffAt.comp (g := fun t : ℝ => √t) (f := fun t => 2 / (1 + 2 * √t) - 1) _
        (Real.contDiffAt_sqrt (hrad z hz).ne') h2
    · intro z hz
      have hl := level_pos hpos hε hz
      have hsp := Real.sqrt_pos.2 hl
      have hden : 1 + 2 * √(level P (c ^ 2) z) ≠ 0 := by positivity
      have h := (Real.hasDerivAt_sqrt (hrad z hz).ne').comp (level P (c ^ 2) z)
        (((hasDerivAt_const (level P (c ^ 2) z) (2 : ℝ)).fun_div
          (((Real.hasDerivAt_sqrt hl.ne').const_mul 2).const_add 1) hden).sub_const 1)
      rw [show deriv radiusOfLevel (level P (c ^ 2) z) = _ from h.deriv]
      refine mul_ne_zero (div_ne_zero one_ne_zero (by have := Real.sqrt_pos.2 (hrad z hz); positivity)) ?_
      refine div_ne_zero ?_ (pow_ne_zero 2 hden)
      simp only [zero_mul, zero_sub, ne_eq, neg_eq_zero]
      positivity
  · refine not_isLocalMaxOn_of_param hU hG hmaps hsurj fun z hz hmax => ?_
    refine not_isLocalMin_level hpos hε hz ?_
    filter_upwards [hmax, hU.mem_nhds hz] with w hw hwU
    rw [hnorm w hwU, hnorm z hz, radiusOfLevel, radiusOfLevel,
      Real.sqrt_le_sqrt_iff (hrad z hz).le] at hw
    have hw1 := Real.sqrt_nonneg (level P (c ^ 2) w)
    have hz1 := Real.sqrt_nonneg (level P (c ^ 2) z)
    have h2 : 2 / (1 + 2 * √(level P (c ^ 2) w)) ≤ 2 / (1 + 2 * √(level P (c ^ 2) z)) := by
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
    exact (Real.sqrt_le_sqrt_iff (level_pos hpos hε hwU).le).1 (by linarith)

/-- The polynomial `X'`, the derivative of the first coordinate `X` of the trefoil curve as a
function of the cosine of its parameter, has simple zeros. -/
theorem simple_zeros_level_deriv (c : ℝ) (h1 : 40 * c ^ 4 - 30 * c ^ 2 + 8 * c + 3 = 0)
    (h2 : 160 * c ^ 3 - 60 * c + 8 = 0) : False := by
  have : (1 : ℝ) = 0 := by
    linear_combination (395 / 1929 + 1040 / 1929 * c + 40 / 643 * c ^ 2) * h1 +
      (31 / 643 - 175 / 3858 * c - 260 / 1929 * c ^ 2 - 10 / 643 * c ^ 3) * h2
  exact one_ne_zero this

/-- The squared distance of the folded trefoil from its plane of symmetry is Morse. -/
theorem offPlane_foldedTrefoil (a : ℝ) :
    deriv (offPlane FoldedTrefoil.profile) a ≠ 0 ∨
      deriv (deriv (offPlane FoldedTrefoil.profile)) a ≠ 0 := by
  have he : offPlane FoldedTrefoil.profile = fun a => FoldedTrefoil.level -
      (2 + (4 * (49 / 25 * a ^ 2 - 1) ^ 3 - 3 * (49 / 25 * a ^ 2 - 1))) *
        (2 * (49 / 25 * a ^ 2 - 1) ^ 2 - 1) := by
    funext t
    rw [FoldedTrefoil.level_sub, offPlane, FoldedTrefoil.profile_apply_zero, mul_pow,
      Real.sq_sqrt (FoldedTrefoil.quartic_pos _).le, FoldedTrefoil.cosT]
    ring
  have hc : ∀ a : ℝ, HasDerivAt (fun a : ℝ => 49 / 25 * a ^ 2 - 1) (98 / 25 * a) a := fun a => by
    refine (((hasDerivAt_id a).fun_pow 2).const_mul (49 / 25)).sub_const 1 |>.congr_deriv ?_
    simp
    ring
  set X' : ℝ → ℝ := fun c => 40 * c ^ 4 - 30 * c ^ 2 + 8 * c + 3 with hX'
  have hd : ∀ a : ℝ, HasDerivAt (offPlane FoldedTrefoil.profile)
      (-(X' (49 / 25 * a ^ 2 - 1) * (98 / 25 * a))) a := by
    intro a
    rw [he]
    have h := hc a
    refine (((((h.fun_pow 3).const_mul 4).fun_sub (h.const_mul 3)).const_add 2).fun_mul
      (((h.fun_pow 2).const_mul 2).sub_const 1)).const_sub FoldedTrefoil.level |>.congr_deriv ?_
    simp [X']
    ring
  have hd2 : HasDerivAt (deriv (offPlane FoldedTrefoil.profile))
      (-((160 * (49 / 25 * a ^ 2 - 1) ^ 3 - 60 * (49 / 25 * a ^ 2 - 1) + 8) * (98 / 25 * a) *
        (98 / 25 * a) + X' (49 / 25 * a ^ 2 - 1) * (98 / 25))) a := by
    rw [show deriv (offPlane FoldedTrefoil.profile) =
      fun a => -(X' (49 / 25 * a ^ 2 - 1) * (98 / 25 * a)) from funext fun t => (hd t).deriv]
    have h := hc a
    simp only [X']
    refine ((((((h.fun_pow 4).const_mul 40).fun_sub ((h.fun_pow 2).const_mul 30)).fun_add
      (h.const_mul 8)).add_const 3).fun_mul ((hasDerivAt_id a).const_mul (98 / 25))).fun_neg
      |>.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat]
    ring
  rw [(hd a).deriv, hd2.deriv]
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [neg_eq_zero] at h1 h2
  rcases mul_eq_zero.1 h1 with hX | ha
  · rw [hX, zero_mul, add_zero] at h2
    by_cases ha : a = 0
    · subst ha
      norm_num [X'] at hX
    · exact simple_zeros_level_deriv _ hX (by simpa [ha] using h2)
  · have ha0 : a = 0 := by simpa using ha
    subst ha0
    norm_num [X'] at h2

end RibbonSpun

open RibbonSpun

/-- **Shrunk spun discs.**  A symmetric knot whose squared distance from its plane of symmetry is
Morse bounds, after shrinking by a small factor, a slice disc that misses the centre, on which the
radial function is Morse without local maxima. -/
theorem exists_small_spunDisc {P : ℝ → EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hr : 1 < r)
    (hP : ContDiffOn ℝ ∞ P (Ioo (-r) r)) (hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < P a 0)
    (hK : ∀ s, K 0 s = !₂[P (Real.cos s) 0 * Real.sin s, P (Real.cos s) 1, P (Real.cos s) 2])
    (hm : ∀ a ∈ Icc (-1 : ℝ) 1,
      deriv (offPlane P) a ≠ 0 ∨ deriv (deriv (offPlane P)) a ≠ 0) :
    ∃ (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (S : Set (EuclideanSpace ℝ (Fin 4))),
      K.IsotopicB K' ∧ IsSlice.IsSurface K'.toSphere S 0 ∧ (0 : EuclideanSpace ℝ (Fin 4)) ∉ S ∧
      (∀ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)),
        IsOpen V → ContDiffOn ℝ ∞ φ V → MapsTo φ V S → ∀ q ∈ V,
          Function.Injective (fderiv ℝ φ q) → fderiv ℝ (fun r => ‖φ r‖) q = 0 →
            Function.Injective (fderiv ℝ (fderiv ℝ fun r => ‖φ r‖) q)) ∧
      ∀ p ∈ S, ‖p‖ < 1 → ¬ IsLocalMaxOn (fun x => ‖x‖) S p := by
  obtain ⟨ε, hε, hε0⟩ := (((eventually_simple_zeros hr hP hm).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  set c := √ε
  have hc : 0 < c := Real.sqrt_pos.2 hε0
  have hinj : Function.Injective (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
    fun x y h => smul_right_injective _ hc.ne' h
  refine ⟨K.mapAffine _ hinj 0, halfSpaceToBall '' spunDisc (fun a => c • P a), ?_,
    conditions_of_small hc hr hP hpos (fun s => ?_) ?_⟩
  · refine Link.isotopic_of_linearFamily K K _
      (fun u => (1 + u * (c - 1)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun _ => 0) (by simp; fun_prop) contDiff_const (fun u hu x y h => ?_) (fun i t => by simp)
      (fun i t => by simp)
    have hne : 1 + u * (c - 1) ≠ 0 := by
      rcases le_total 1 c with h1 | h1 <;> nlinarith [hu.1, hu.2, mul_nonneg hu.1 hc.le]
    exact smul_right_injective _ hne h
  · ext i
    fin_cases i <;> simp [hK, mul_assoc]
  · rw [Real.sq_sqrt hε0.le]
    exact hε

/-- **A knotted example.**  The folded trefoil, shrunk, bounds a slice disc that misses the
centre, on which the radial function is Morse without local maxima, and it is not isotopic to the
unknot. -/
theorem exists_small_foldedTrefoil :
    ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (S : Set (EuclideanSpace ℝ (Fin 4))),
      ¬ K.toSphere.IsotopicB unknot.toSphere ∧ IsSlice.IsSurface K.toSphere S 0 ∧
      (0 : EuclideanSpace ℝ (Fin 4)) ∉ S ∧
      (∀ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)),
        IsOpen V → ContDiffOn ℝ ∞ φ V → MapsTo φ V S → ∀ q ∈ V,
          Function.Injective (fderiv ℝ φ q) → fderiv ℝ (fun r => ‖φ r‖) q = 0 →
            Function.Injective (fderiv ℝ (fderiv ℝ fun r => ‖φ r‖) q)) ∧
      ∀ p ∈ S, ‖p‖ < 1 → ¬ IsLocalMaxOn (fun x => ‖x‖) S p := by
  obtain ⟨K, S, hiso, h⟩ := exists_small_spunDisc (K := foldedTrefoil) (r := 101 / 100)
    (by norm_num) FoldedTrefoil.contDiffOn_profile (fun a _ => FoldedTrefoil.profile_pos a)
    (fun _ => rfl) fun a _ => offPlane_foldedTrefoil a
  exact ⟨K, S, fun hK => not_isotopic_foldedTrefoil_unknot
    (hiso.trans (Link.isotopic_toSphere_iff.1 hK)), h⟩

end Knot
