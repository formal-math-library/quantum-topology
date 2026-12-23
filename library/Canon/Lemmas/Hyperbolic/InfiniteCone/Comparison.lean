/-
The cone of infinite angle has curvature at most `-1`.
-/
import Canon.Lemmas.Hyperbolic.InfiniteCone.Basic
import Canon.Lemmas.Hyperbolic.InfiniteCone.Interp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Segments of the cone of infinite angle

Two points seen from the axis under less than `π` are joined as in hyperbolic space, others by a
path that bends at the axis.  Along both the distance to any point is hyperbolically convex.

## Main results

* `Hyperbolic.InfiniteCone.isHypBall`: every ball is hyperbolically convex.
-/

open Real Set Metric

noncomputable section

namespace Hyperbolic.InfiniteCone

open HypConvex ConeModel

/-- The time coordinate. -/
def coordA (p : InfiniteCone) : ℝ :=
  cosh p.rad * cosh p.height

/-- The coordinate along the axis. -/
def coordB (p : InfiniteCone) : ℝ :=
  cosh p.rad * sinh p.height

/-- The size of the coordinates across the axis. -/
def coordS (p : InfiniteCone) : ℝ :=
  sinh p.rad

theorem coordS_nonneg (p : InfiniteCone) : 0 ≤ coordS p :=
  sinh_nonneg_iff.2 p.rad_nonneg

theorem coordA_pos (p : InfiniteCone) : 0 < coordA p :=
  mul_pos (cosh_pos _) (cosh_pos _)

theorem coord_sq (p : InfiniteCone) : coordA p ^ 2 - coordB p ^ 2 - coordS p ^ 2 = 1 := by
  simp only [coordA, coordB, coordS, mul_pow, sinh_sq]
  ring

theorem cosh_dist_coord (p q : InfiniteCone) : cosh (dist p q) =
    coordA p * coordA q - coordB p * coordB q - coordS p * coordS q * cos (gap p.ang q.ang) := by
  rw [cosh_dist, coshDist, cylCosh, cosh_sub, coordA, coordA, coordB, coordB, coordS, coordS]
  ring

/-- The point with given coordinates along the axis, across it and angle. -/
def ofCoord (b w θ : ℝ) : InfiniteCone :=
  ofPolar (arsinh |w|) θ (arsinh (b / √(1 + w ^ 2))) (arsinh_nonneg_iff.2 (abs_nonneg w))

theorem coord_ofCoord {a b w : ℝ} (θ : ℝ) (ha : 0 < a) (h : a ^ 2 - b ^ 2 - w ^ 2 = 1) :
    coordA (ofCoord b w θ) = a ∧ coordB (ofCoord b w θ) = b ∧ coordS (ofCoord b w θ) = |w| := by
  have hk : 0 < √(1 + w ^ 2) := sqrt_pos.2 (by positivity)
  have hc : cosh (arsinh |w|) = √(1 + w ^ 2) := by rw [cosh_arsinh, sq_abs]
  refine ⟨?_, ?_, sinh_arsinh _⟩
  · rw [coordA, ofCoord, ofPolar, hc, cosh_arsinh, ← sqrt_mul (by positivity), div_pow,
      sq_sqrt (by positivity), mul_add, mul_one, mul_div_cancel₀ _ (by positivity),
      show 1 + w ^ 2 + b ^ 2 = a ^ 2 by linarith, sqrt_sq ha.le]
  · rw [coordB, ofCoord, ofPolar, hc, sinh_arsinh, mul_div_cancel₀ _ hk.ne']

theorem cosh_dist_ofCoord {a b w a' b' w' : ℝ} (θ θ' : ℝ) (ha : 0 < a)
    (h : a ^ 2 - b ^ 2 - w ^ 2 = 1) (ha' : 0 < a') (h' : a' ^ 2 - b' ^ 2 - w' ^ 2 = 1) :
    cosh (dist (ofCoord b w θ) (ofCoord b' w' θ')) =
      a * a' - b * b' - |w| * |w'| * cos (gap θ θ') := by
  obtain ⟨hA, hB, hS⟩ := coord_ofCoord θ ha h
  obtain ⟨hA', hB', hS'⟩ := coord_ofCoord θ' ha' h'
  conv_lhs => rw [ofCoord, ofCoord]
  rw [cosh_dist_ofPolar, cylCosh, cosh_sub]
  simp only [coordA, coordB, coordS, ofCoord, ofPolar] at hA hB hS hA' hB' hS'
  generalize arsinh |w| = R, arsinh |w'| = R', arsinh (b / √(1 + w ^ 2)) = Z,
    arsinh (b' / √(1 + w' ^ 2)) = Z' at *
  rw [← hA, ← hA', ← hB, ← hB', ← hS, ← hS']
  ring

theorem cosh_dist_ofCoord_right {a b w : ℝ} (θ : ℝ) (ha : 0 < a)
    (h : a ^ 2 - b ^ 2 - w ^ 2 = 1) (z : InfiniteCone) :
    cosh (dist z (ofCoord b w θ)) =
      coordA z * a - coordB z * b - coordS z * |w| * cos (gap z.ang θ) := by
  obtain ⟨hA, hB, hS⟩ := coord_ofCoord θ ha h
  conv_lhs => rw [← ofPolar_rad_ang_height z, ofCoord]
  rw [cosh_dist_ofPolar, cylCosh, cosh_sub]
  simp only [coordA, coordB, coordS, ofCoord, ofPolar] at hA hB hS
  simp only [coordA, coordB, coordS]
  generalize arsinh |w| = R, arsinh (b / √(1 + w ^ 2)) = Z at *
  rw [← hA, ← hB, ← hS]
  ring

theorem interp_pos {L a b t : ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < interp L a b t := by
  have h1 := weight_nonneg hL.le ht
  have h2 := weight_nonneg hL.le (t := 1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  simp only [interp, smul_eq_mul]
  rcases h1.eq_or_lt with h | h
  · rcases h2.eq_or_lt with h' | h'
    · have := weight_inner hL t t
      rw [← h, ← h'] at this
      simp at this
    · rw [← h, zero_mul, zero_add]
      exact mul_pos h' hb
  · linarith [mul_pos h ha, mul_nonneg h2 hb.le]

theorem interp_inner {L : ℝ} (hL : 0 < L) {a b c a' b' c' : ℝ} (h : a * a - b * b - c = 1)
    (h' : a' * a' - b' * b' - c' = 1) {d : ℝ} (hd : cosh L = a * a' - b * b' - d) (s t : ℝ) :
    interp L a a' s * interp L a a' t - interp L b b' s * interp L b b' t -
      (weight L s * weight L t * c + weight L (1 - s) * weight L (1 - t) * c' +
        (weight L s * weight L (1 - t) + weight L (1 - s) * weight L t) * d) =
      cosh ((s - t) * L) := by
  rw [← weight_inner hL s t]
  simp only [interp, smul_eq_mul]
  linear_combination (weight L s * weight L t) * h +
    (weight L (1 - s) * weight L (1 - t)) * h' -
      (weight L s * weight L (1 - t) + weight L (1 - s) * weight L t) * hd

/-- The two quantities that bound the distance from a point are hyperbolically linear and
convex; a bound equal to one of them at each time gives convexity. -/
theorem below_of_midpoint {p q : InfiniteCone} {c : ℝ → InfiniteCone} (hc : IsSegment c p q)
    (z : InfiniteCone)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ ε > 0, ∀ h, 0 < h → h < ε →
      2 * cosh (h * dist p q) * cosh (dist z (c t)) ≤
        cosh (dist z (c (t - h))) + cosh (dist z (c (t + h)))) : Below z c (dist p q) :=
  fun t ht => le_sinh_interp_of_midpoint (f := fun s => cosh (dist z (c s)))
    (continuous_cosh.comp_continuousOn
      (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hc.continuousOn)))
    (fun s hs => by
      obtain ⟨ε, hε, hh⟩ := h s hs
      set d := min (ε / 2) (min s (1 - s))
      have hd : 0 < d := lt_min (half_pos hε) (lt_min hs.1 (sub_pos.2 hs.2))
      have h1 : d ≤ s := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : d ≤ 1 - s := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨d, hd, ⟨sub_nonneg.2 h1, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩,
        hh d hd ((min_le_left _ _).trans_lt (half_lt_self hε))⟩)
    dist_nonneg ht

theorem abs_lt_pi_div_two_sub {a b : ℝ} (ha : |a| < π / 2) (hb : |b| < π / 2) : |a - b| < π :=
  (abs_sub _ _).trans_lt (by linarith)

theorem re_mul_cos_add (u : ℂ) (x : ℝ) :
    u.re * cos x + u.im * sin x = ‖u‖ * cos (Complex.arg u - x) := by
  rw [cos_sub, mul_add, ← mul_assoc, ← mul_assoc, Complex.norm_mul_cos_arg,
    Complex.norm_mul_sin_arg]

/-- A segment between two points seen from the axis under less than `π`. -/
theorem exists_below_near {p q : InfiniteCone} (hne : p ≠ q) {m : ℝ}
    (hp : coordS p = 0 ∨ |p.ang - m| < π / 2) (hq : coordS q = 0 ∨ |q.ang - m| < π / 2) :
    ∃ c, IsSegment c p q ∧ ∀ z, Below z c (dist p q) := by
  have hL : 0 < dist p q := dist_pos.2 hne
  set L := dist p q with hLdef
  set δ : InfiniteCone → ℝ := fun P => if coordS P = 0 then 0 else P.ang - m with hδdef
  have hδ : ∀ P : InfiniteCone, (coordS P = 0 ∨ |P.ang - m| < π / 2) → |δ P| < π / 2 := by
    intro P hP
    simp only [hδdef]
    split_ifs with h
    · simpa using pi_div_two_pos
    · exact hP.resolve_left h
  have hδS : ∀ (P : InfiniteCone) (x : ℝ),
      coordS P * cos (δ P - x) = coordS P * cos (P.ang - m - x) := fun P x => by
    simp only [hδdef]
    split_ifs with h
    · simp [h]
    · rfl
  set U : InfiniteCone → ℂ := fun P => ⟨coordS P * cos (δ P), coordS P * sin (δ P)⟩ with hU
  set u : ℝ → ℂ := fun t => interp L (U p) (U q) t with hu
  set A : ℝ → ℝ := fun t => interp L (coordA p) (coordA q) t
  set B : ℝ → ℝ := fun t => interp L (coordB p) (coordB q) t
  have hdot : ∀ P Q : InfiniteCone, (coordS P = 0 ∨ |P.ang - m| < π / 2) →
      (coordS Q = 0 ∨ |Q.ang - m| < π / 2) → (U P).re * (U Q).re + (U P).im * (U Q).im =
        coordS P * coordS Q * cos (gap P.ang Q.ang) := fun P Q hP hQ => by
    have e : (U P).re * (U Q).re + (U P).im * (U Q).im =
        coordS P * coordS Q * cos (δ P - δ Q) := by
      simp only [hU]; rw [cos_sub]; ring
    rw [e]
    rcases hP with h | h
    · simp [h]
    rcases hQ with h' | h'
    · simp [h']
    rcases eq_or_ne (coordS P) 0 with hP0 | hP0
    · simp [hP0]
    rcases eq_or_ne (coordS Q) 0 with hQ0 | hQ0
    · simp [hQ0]
    simp only [hδdef, if_neg hP0, if_neg hQ0]
    have := abs_lt_pi_div_two_sub h h'
    rw [sub_sub_sub_cancel_right] at this ⊢
    rw [gap, min_eq_left this.le, cos_abs]
  have hcLd : cosh L = coordA p * coordA q - coordB p * coordB q -
      ((U p).re * (U q).re + (U p).im * (U q).im) := by
    rw [hdot p q hp hq, ← cosh_dist_coord]
  have hself : ∀ P : InfiniteCone, coordA P * coordA P - coordB P * coordB P -
      ((U P).re * (U P).re + (U P).im * (U P).im) = 1 := fun P => by
    have e : (U P).re * (U P).re + (U P).im * (U P).im = coordS P ^ 2 := by
      simp only [hU]; linear_combination coordS P ^ 2 * sin_sq_add_cos_sq (δ P)
    rw [e, ← coord_sq P]
    ring
  have hform : ∀ s t : ℝ, A s * A t - B s * B t - ((u s).re * (u t).re + (u s).im * (u t).im) =
      cosh ((s - t) * L) := fun s t => by
    rw [← interp_inner hL (hself p) (hself q) hcLd s t]
    simp only [A, B, hu, interp, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im]
    ring
  have hsq : ∀ t, A t ^ 2 - B t ^ 2 - ‖u t‖ ^ 2 = 1 := fun t => by
    have := hform t t
    rw [sub_self, zero_mul, cosh_zero] at this
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, 0 < A t :=
    fun t ht => interp_pos hL (coordA_pos p) (coordA_pos q) ht
  have harg : ∀ t ∈ Icc (0 : ℝ) 1, |Complex.arg (u t)| < π / 2 := fun t ht => by
    refine Complex.abs_arg_lt_pi_div_two_iff.2 ?_
    have h1 := weight_nonneg hL.le ht
    have h2 := weight_nonneg hL.le (t := 1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    have hre : (u t).re =
        weight L t * coordS p * cos (δ p) + weight L (1 - t) * coordS q * cos (δ q) := by
      simp only [hu, hU, interp, Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
    have him : (u t).im =
        weight L t * coordS p * sin (δ p) + weight L (1 - t) * coordS q * sin (δ q) := by
      simp only [hu, hU, interp, Complex.add_im, Complex.smul_im, smul_eq_mul]; ring
    have cp := cos_pos_of_mem_Ioo (abs_lt.1 (hδ p hp))
    have cq := cos_pos_of_mem_Ioo (abs_lt.1 (hδ q hq))
    have m1 := mul_nonneg h1 (coordS_nonneg p)
    have m2 := mul_nonneg h2 (coordS_nonneg q)
    rcases (m1.eq_or_lt) with e | e
    · rcases (m2.eq_or_lt) with e' | e'
      · right
        apply Complex.ext
        · rw [hre, ← e, ← e']; simp
        · rw [him, ← e, ← e']; simp
      · left
        rw [hre, ← e]
        simpa using mul_pos e' cq
    · left
      rw [hre]
      linarith [mul_pos e cp, mul_nonneg m2 cq.le]
  set γ : ℝ → InfiniteCone := fun t => ofCoord (B t) ‖u t‖ (m + Complex.arg (u t)) with hγ
  have hend : ∀ (P : InfiniteCone) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (coordS P = 0 ∨ |P.ang - m| < π / 2) →
      A t = coordA P → B t = coordB P → u t = U P → γ t = P := fun P t ht hP eA eB eu => by
    refine (dist_eq_zero.1 (eq_zero_of_cosh_eq_one ?_)).symm
    simp only [hγ]
    rw [cosh_dist_ofCoord_right _ (hA t ht) (hsq t), eA, eB, abs_of_nonneg (norm_nonneg (u t))]
    have e : coordS P * ‖u t‖ * cos (gap P.ang (m + Complex.arg (u t))) =
        coordS P ^ 2 := by
      rcases eq_or_ne (coordS P) 0 with h | h
      · simp [h]
      have hlt : |P.ang - (m + Complex.arg (u t))| < π := by
        rw [show P.ang - (m + Complex.arg (u t)) = (P.ang - m) - Complex.arg (u t) by ring]
        exact abs_lt_pi_div_two_sub (hP.resolve_left h) (harg t ht)
      rw [gap, min_eq_left hlt.le, cos_abs,
        show P.ang - (m + Complex.arg (u t)) = -(Complex.arg (u t) - (P.ang - m)) by ring, cos_neg,
        mul_assoc, ← re_mul_cos_add, eu]
      simp only [hU, hδdef, if_neg h]
      linear_combination coordS P ^ 2 * sin_sq_add_cos_sq (P.ang - m)
    rw [e, ← coord_sq P]
    ring
  have hseg : IsSegment γ p q := by
    refine isSegment_of_interp hL
      (hend p 0 (left_mem_Icc.2 zero_le_one) hp (interp_zero hL _ _) (interp_zero hL _ _)
        (interp_zero hL _ _))
      (hend q 1 (right_mem_Icc.2 zero_le_one) hq (interp_one hL _ _) (interp_one hL _ _)
        (interp_one hL _ _)) fun s hs t ht => ?_
    simp only [hγ]
    rw [cosh_dist_ofCoord _ _ (hA s hs) (hsq s) (hA t ht) (hsq t), ← hLdef, ← hform s t,
      abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    have hlt := abs_lt_pi_div_two_sub (harg s hs) (harg t ht)
    rw [gap, add_sub_add_left_eq_sub, min_eq_left hlt.le, cos_abs, cos_sub,
      ← Complex.norm_mul_cos_arg (u s), ← Complex.norm_mul_cos_arg (u t),
      ← Complex.norm_mul_sin_arg (u s), ← Complex.norm_mul_sin_arg (u t)]
    ring
  refine ⟨γ, hseg, fun z => below_of_midpoint hseg z fun t ht => ?_⟩
  set x := z.ang - m
  set lin : ℝ → ℝ := fun s => coordA z * A s - coordB z * B s -
    coordS z * ((u s).re * cos x + (u s).im * sin x) with hlindef
  set top : ℝ → ℝ := fun s => coordA z * A s - coordB z * B s + coordS z * ‖u s‖ with htopdef
  have hz := coordS_nonneg z
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, cosh (dist z (γ s)) = coordA z * A s - coordB z * B s -
      coordS z * ‖u s‖ * cos (gap z.ang (m + Complex.arg (u s))) := fun s hs => by
    simp only [hγ]
    rw [cosh_dist_ofCoord_right _ (hA s hs) (hsq s), abs_of_nonneg (norm_nonneg _)]
  have hlin : ∀ s, lin s = coordA z * A s - coordB z * B s -
      coordS z * ‖u s‖ * cos (z.ang - (m + Complex.arg (u s))) := fun s => by
    simp only [hlindef]
    rw [re_mul_cos_add, show z.ang - (m + Complex.arg (u s)) = -(Complex.arg (u s) - x) by
      simp only [x]; ring, cos_neg, mul_assoc]
  have hlinle : ∀ s ∈ Icc (0 : ℝ) 1, lin s ≤ cosh (dist z (γ s)) := fun s hs => by
    rw [hf s hs, hlin]
    refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hz (norm_nonneg _))) _
    rcases le_total |z.ang - (m + Complex.arg (u s))| π with h | h
    · rw [gap, min_eq_left h, cos_abs]
    · rw [gap, min_eq_right h, cos_pi]; exact neg_one_le_cos _
  have hmA : ∀ d, A (t - d) + A (t + d) = 2 * cosh (d * L) * A t := fun d => by
    simpa using interp_midpoint L (coordA p) (coordA q) t d
  have hmB : ∀ d, B (t - d) + B (t + d) = 2 * cosh (d * L) * B t := fun d => by
    simpa using interp_midpoint L (coordB p) (coordB q) t d
  have hmu : ∀ d, u (t - d) + u (t + d) = (2 * cosh (d * L)) • u t := fun d => by
    simpa [hu] using interp_midpoint L (U p) (U q) t d
  have hmlin : ∀ d, lin (t - d) + lin (t + d) = 2 * cosh (d * L) * lin t := fun d => by
    have e1 := congrArg Complex.re (hmu d)
    have e2 := congrArg Complex.im (hmu d)
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at e1 e2
    simp only [hlindef]
    linear_combination coordA z * hmA d - coordB z * hmB d - coordS z * cos x * e1 -
      coordS z * sin x * e2
  have hnear : ∀ d, 0 < d → d < min t (1 - t) →
      t - d ∈ Icc (0 : ℝ) 1 ∧ t + d ∈ Icc (0 : ℝ) 1 := fun d hd hd' => by
    have h1 := hd'.trans_le (min_le_left _ _)
    have h2 := hd'.trans_le (min_le_right _ _)
    exact ⟨⟨by linarith, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  have h01 := Ioo_subset_Icc_self ht
  have ht0 : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.2 ht.2)
  by_cases hcase : u t = 0 ∨ |z.ang - (m + Complex.arg (u t))| ≤ π
  · refine ⟨min t (1 - t), ht0, fun d hd hd' => ?_⟩
    obtain ⟨hl, hr⟩ := hnear d hd hd'
    have e : cosh (dist z (γ t)) = lin t := by
      rw [hf t h01, hlin]
      rcases hcase with h | h
      · simp [h]
      · rw [gap, min_eq_left h, cos_abs]
    rw [← hLdef, e, ← hmlin d]
    exact add_le_add (hlinle _ hl) (hlinle _ hr)
  · push Not at hcase
    obtain ⟨hu0, hbig⟩ := hcase
    have hucont : Continuous u := by
      simp only [hu, interp, weight]
      fun_prop
    have hcont : ContinuousAt (fun s => |z.ang - (m + Complex.arg (u s))|) t := by
      refine (continuousAt_const.sub (continuousAt_const.add ?_)).abs
      refine ContinuousAt.comp (Complex.continuousAt_arg ?_) hucont.continuousAt
      exact Or.inl ((Complex.abs_arg_lt_pi_div_two_iff.1 (harg t h01)).resolve_right hu0)
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hbig))
    refine ⟨min ε (min t (1 - t)), lt_min hε ht0, fun d hd hd' => ?_⟩
    obtain ⟨hl, hr⟩ := hnear d hd (hd'.trans_le (min_le_right _ _))
    have etop : ∀ s ∈ Icc (0 : ℝ) 1, π < |z.ang - (m + Complex.arg (u s))| →
        cosh (dist z (γ s)) = top s := fun s hs h => by
      rw [hf s hs, gap, min_eq_right h.le, cos_pi]
      simp only [htopdef]
      ring
    have hd1 := hd'.trans_le (min_le_left _ _)
    rw [← hLdef, etop t h01 hbig,
      etop _ hl (hεb (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd]; exact hd1)),
      etop _ hr (hεb (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]; exact hd1))]
    have hn : 2 * cosh (d * L) * ‖u t‖ ≤ ‖u (t - d)‖ + ‖u (t + d)‖ := by
      rw [← Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * cosh (d * L)), ← norm_smul, ← hmu d]
      exact norm_add_le _ _
    simp only [htopdef]
    have := mul_le_mul_of_nonneg_left hn hz
    linarith [congrArg (coordA z * ·) (hmA d), congrArg (coordB z * ·) (hmB d)]

/-- A segment that bends at the axis. -/
theorem exists_below_far {p q : InfiniteCone} (hne : p ≠ q) (hp : coordS p ≠ 0)
    (hq : coordS q ≠ 0) (hfar : π ≤ |p.ang - q.ang|) :
    ∃ c, IsSegment c p q ∧ ∀ z, Below z c (dist p q) := by
  have hL : 0 < dist p q := dist_pos.2 hne
  set L := dist p q with hLdef
  have hSp : 0 < coordS p := (coordS_nonneg p).lt_of_ne' hp
  have hSq : 0 < coordS q := (coordS_nonneg q).lt_of_ne' hq
  have hgap : gap p.ang q.ang = π := min_eq_right hfar
  set A : ℝ → ℝ := fun t => interp L (coordA p) (coordA q) t
  set B : ℝ → ℝ := fun t => interp L (coordB p) (coordB q) t
  set v : ℝ → ℝ := fun t => interp L (coordS p) (-coordS q) t with hv
  set θ : ℝ → ℝ := fun w => if 0 ≤ w then p.ang else q.ang with hθ
  have hcLd : cosh L = coordA p * coordA q - coordB p * coordB q - coordS p * -coordS q := by
    rw [hLdef, cosh_dist_coord, hgap, cos_pi]; ring
  have hform : ∀ s t : ℝ, A s * A t - B s * B t - v s * v t = cosh ((s - t) * L) := fun s t => by
    rw [← interp_inner hL (c := coordS p * coordS p) (c' := -coordS q * -coordS q)
      (by rw [← coord_sq p]; ring) (by rw [← coord_sq q]; ring) hcLd s t]
    simp only [A, B, hv, interp, smul_eq_mul]
    ring
  have hsq : ∀ t, A t ^ 2 - B t ^ 2 - v t ^ 2 = 1 := fun t => by
    have := hform t t
    rw [sub_self, zero_mul, cosh_zero] at this
    linarith
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, 0 < A t :=
    fun t ht => interp_pos hL (coordA_pos p) (coordA_pos q) ht
  set γ : ℝ → InfiniteCone := fun t => ofCoord (B t) (v t) (θ (v t)) with hγ
  have hpair : ∀ w w' : ℝ, |w| * |w'| * cos (gap (θ w) (θ w')) = w * w' := fun w w' => by
    simp only [hθ]
    split_ifs with h h' h'
    · rw [gap_self, cos_zero, mul_one, abs_of_nonneg h, abs_of_nonneg h']
    · rw [hgap, cos_pi, abs_of_nonneg h, abs_of_neg (not_le.1 h')]; ring
    · rw [gap_comm, hgap, cos_pi, abs_of_neg (not_le.1 h), abs_of_nonneg h']; ring
    · rw [gap_self, cos_zero, mul_one, abs_of_neg (not_le.1 h), abs_of_neg (not_le.1 h')]; ring
  have hend : ∀ (P : InfiniteCone) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → A t = coordA P → B t = coordB P →
      |v t| = coordS P → θ (v t) = P.ang → γ t = P := fun P t ht eA eB ev eθ => by
    refine (dist_eq_zero.1 (eq_zero_of_cosh_eq_one ?_)).symm
    simp only [hγ]
    rw [cosh_dist_ofCoord_right _ (hA t ht) (hsq t), eA, eB, ev, eθ, gap_self, cos_zero]
    linear_combination coord_sq P
  have hseg : IsSegment γ p q := by
    refine isSegment_of_interp hL
      (hend p 0 (left_mem_Icc.2 zero_le_one) (interp_zero hL _ _) (interp_zero hL _ _) ?_ ?_)
      (hend q 1 (right_mem_Icc.2 zero_le_one) (interp_one hL _ _) (interp_one hL _ _) ?_ ?_)
      fun s hs t ht => ?_
    · simp only [hv, interp_zero hL, abs_of_pos hSp]
    · simp only [hθ, hv, interp_zero hL, if_pos hSp.le]
    · simp only [hv, interp_one hL, abs_neg, abs_of_pos hSq]
    · simp only [hθ, hv, interp_one hL, if_neg (not_le.2 (neg_neg_of_pos hSq))]
    · simp only [hγ]
      rw [cosh_dist_ofCoord _ _ (hA s hs) (hsq s) (hA t ht) (hsq t), hpair, ← hLdef]
      exact hform s t
  refine ⟨γ, hseg, fun z => below_of_midpoint hseg z fun t ht => ?_⟩
  have hz := coordS_nonneg z
  set k : ℝ → ℝ := fun w => cos (gap z.ang (θ w)) with hk
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, cosh (dist z (γ s)) =
      coordA z * A s - coordB z * B s - coordS z * |v s| * k (v s) := fun s hs => by
    simp only [hγ, hk]
    rw [cosh_dist_ofCoord_right _ (hA s hs) (hsq s)]
  have hsum : cos (gap z.ang p.ang) + cos (gap z.ang q.ang) ≤ 0 := by
    have h1 := gap_triangle p.ang z.ang q.ang
    rw [hgap, gap_comm p.ang] at h1
    have h2 := cos_le_cos_of_nonneg_of_le_pi (by linarith [gap_le_pi z.ang p.ang])
      (gap_le_pi z.ang q.ang) (show π - gap z.ang p.ang ≤ gap z.ang q.ang by linarith)
    rw [cos_pi_sub] at h2
    linarith
  have hmA : ∀ d, A (t - d) + A (t + d) = 2 * cosh (d * L) * A t := fun d => by
    simpa using interp_midpoint L (coordA p) (coordA q) t d
  have hmB : ∀ d, B (t - d) + B (t + d) = 2 * cosh (d * L) * B t := fun d => by
    simpa using interp_midpoint L (coordB p) (coordB q) t d
  have hmv : ∀ d, v (t - d) + v (t + d) = 2 * cosh (d * L) * v t := fun d => by
    simpa using interp_midpoint L (coordS p) (-coordS q) t d
  have hnear : ∀ d, 0 < d → d < min t (1 - t) →
      t - d ∈ Icc (0 : ℝ) 1 ∧ t + d ∈ Icc (0 : ℝ) 1 := fun d hd hd' => by
    have h1 := hd'.trans_le (min_le_left _ _)
    have h2 := hd'.trans_le (min_le_right _ _)
    exact ⟨⟨by linarith, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  have h01 := Ioo_subset_Icc_self ht
  have ht0 : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.2 ht.2)
  have hvc : Continuous v := by
    simp only [hv, interp, weight]
    fun_prop
  rcases eq_or_ne (v t) 0 with h0 | h0
  · refine ⟨min t (1 - t), ht0, fun d hd hd' => ?_⟩
    obtain ⟨hl, hr⟩ := hnear d hd hd'
    have hneg : v (t + d) = -v (t - d) := by
      have := hmv d
      rw [h0, mul_zero] at this
      linarith
    rw [← hLdef, hf t h01, hf _ hl, hf _ hr, hneg, abs_neg, h0, abs_zero]
    have h3 : |v (t - d)| * (k (v (t - d)) + k (-v (t - d))) ≤ 0 := by
      rcases lt_trichotomy (v (t - d)) 0 with h | h | h
      · refine mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) ?_
        simp only [hk, hθ, if_neg (not_le.2 h), if_pos (neg_nonneg.2 h.le)]
        linarith
      · simp [h]
      · refine mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) ?_
        simp only [hk, hθ, if_pos h.le, if_neg (not_le.2 (neg_neg_of_pos h))]
        linarith
    have h4 := mul_nonpos_of_nonneg_of_nonpos hz h3
    linarith [congrArg (coordA z * ·) (hmA d), congrArg (coordB z * ·) (hmB d)]
  · obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1
      (hvc.continuousAt.eventually (eventually_sign_eq h0))
    refine ⟨min ε (min t (1 - t)), lt_min hε ht0, fun d hd hd' => ?_⟩
    obtain ⟨hl, hr⟩ := hnear d hd (hd'.trans_le (min_le_right _ _))
    have hd1 := hd'.trans_le (min_le_left _ _)
    have el := hεb (show dist (t - d) t < ε by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd]; exact hd1)
    have er := hεb (show dist (t + d) t < ε by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]; exact hd1)
    rw [← hLdef, hf t h01, hf _ hl, hf _ hr]
    rcases h0.lt_or_gt with h | h
    · have el' := el.2 h
      have er' := er.2 h
      simp only [hk, hθ, if_neg (not_le.2 h), if_neg (not_le.2 el'), if_neg (not_le.2 er'),
        abs_of_neg h, abs_of_neg el', abs_of_neg er']
      exact le_of_eq (by
        linear_combination -coordA z * hmA d + coordB z * hmB d -
          coordS z * cos (gap z.ang q.ang) * hmv d)
    · have el' := el.1 h
      have er' := er.1 h
      simp only [hk, hθ, if_pos h.le, if_pos el'.le, if_pos er'.le, abs_of_pos h, abs_of_pos el',
        abs_of_pos er']
      exact le_of_eq (by
        linear_combination -coordA z * hmA d + coordB z * hmB d +
          coordS z * cos (gap z.ang p.ang) * hmv d)
where
  eventually_sign_eq {x : ℝ} (hx : x ≠ 0) :
      ∀ᶠ y in nhds x, (0 < x → 0 < y) ∧ (x < 0 → y < 0) := by
    rcases hx.lt_or_gt with h | h
    · filter_upwards [gt_mem_nhds h] with y hy
      exact ⟨fun h' => absurd h' h.le.not_gt, fun _ => hy⟩
    · filter_upwards [lt_mem_nhds h] with y hy
      exact ⟨fun _ => hy, fun h' => absurd h' h.le.not_gt⟩

/-- Two points of the cone of infinite angle are joined by a segment along which all distances
are hyperbolically convex. -/
theorem exists_below_segment (p q : InfiniteCone) :
    ∃ c, IsSegment c p q ∧ ∀ z, Below z c (dist p q) := by
  rcases eq_or_ne p q with rfl | hne
  · exact ⟨fun _ => p, ⟨rfl, rfl, fun s _ t _ => by simp⟩, fun z t _ => by simp⟩
  rcases eq_or_ne (coordS p) 0 with hp | hp
  · exact exists_below_near hne (m := q.ang) (Or.inl hp) (Or.inr (by simpa using pi_div_two_pos))
  rcases eq_or_ne (coordS q) 0 with hq | hq
  · exact exists_below_near hne (m := p.ang) (Or.inr (by simpa using pi_div_two_pos)) (Or.inl hq)
  rcases lt_or_ge |p.ang - q.ang| π with h | h
  · refine exists_below_near hne (m := (p.ang + q.ang) / 2) (Or.inr ?_) (Or.inr ?_)
    · rw [show p.ang - (p.ang + q.ang) / 2 = (p.ang - q.ang) / 2 by ring, abs_div, abs_two]
      linarith
    · rw [show q.ang - (p.ang + q.ang) / 2 = -((p.ang - q.ang) / 2) by ring, abs_neg, abs_div,
        abs_two]
      linarith
  · exact exists_below_far hne hp hq h

/-- **Every ball of the cone of infinite angle is hyperbolically convex.** -/
theorem isHypBall (x : InfiniteCone) {r : ℝ} (hr : 0 < r) : IsHypBall x r :=
  isHypBall_of_segments exists_below_segment x hr

end Hyperbolic.InfiniteCone
