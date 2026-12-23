/-
The plane pictures of a change of winding round a point, as levels of one function.
-/
import Canon.Lemmas.Manifold.ZeroSetFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Sign
import Mathlib.Analysis.Complex.Basic

/-!
# Plane pictures of a change of winding

Let `h` be a cubic with the root `-4` and `k` a bump of the height.  The equation
`h x = c * k y` defines a curve of the plane that is the line `x = -4` outside the strip
`|y| ≤ 1`.  For `c = 8` it is a line left of the point `q = (1, 0)` and an oval round `q`, for
`c = 25` one line that passes `q` on the right, and the two are the levels on the sides of one
saddle.  So the band sum of a line with a meridian of the axis over `q` is, up to isotopies
that fix the axis, the line on the other side of it.

## Main definitions

* `Lasagna.Winding.cubic`, `Lasagna.Winding.heightBump`, `Lasagna.Winding.passDomain`.
* `Lasagna.Winding.straightLevel`, `Lasagna.Winding.graphLevel`: the straightened levels.

## Main results

* `Lasagna.Winding.exists_isSupportedFamily_straighten`: the line and the oval are carried to
  the straight line and the oval, by a family supported left of the oval.
* `Lasagna.Winding.exists_isSupportedFamily_pass`: the single line is carried to a graph over
  the height that passes on the right, by a family that fixes the axis and what lies beyond.
* `Lasagna.Winding.exists_isSupportedFamily_graph`: a graph over the height is carried to the
  straight line.

The families keep the side of the moving curve, not only its points, so orientations agree.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.Winding

/-- The cubic with the root `-4`. -/
def cubic (x : ℝ) : ℝ := (x + 4) * (x ^ 2 - 2 * x + 2)

/-- The bump of the height: positive inside `|y| < 1` and equal to `1 - y²` near `0`. -/
def heightBump (y : ℝ) : ℝ := (1 - y ^ 2) * Real.smoothTransition ((1 - y ^ 2) / (1 / 10))

/-- The open rectangle of the pictures without the two parts of the middle line that lie left of
`1` and right of `3`: the first holds the point `q`, and a meridian may meet the second. -/
def passDomain : Set ℂ :=
  (Ioo (-6) 5 ×ℂ Ioo (-2) 2) \ {z | z.im = 0 ∧ (z.re ≤ 1 ∨ 3 ≤ z.re)}

/-- The rectangle without the two rays is open. -/
theorem isOpen_passDomain : IsOpen passDomain :=
  ((isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)).sdiff
      ((isClosed_eq Complex.continuous_im continuous_const).inter
        ((isClosed_le Complex.continuous_re continuous_const).union
          (isClosed_le continuous_const Complex.continuous_re)))

theorem contDiff_cubic : ContDiff ℝ ∞ cubic := by
  unfold cubic
  fun_prop

theorem contDiff_heightBump : ContDiff ℝ ∞ heightBump :=
  (contDiff_const.sub (contDiff_id.pow 2)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))

theorem deriv_cubic (x : ℝ) : deriv cubic x = 3 * x ^ 2 + 4 * x - 6 := by
  have h : HasDerivAt cubic ((x ^ 2 - 2 * x + 2) + (x + 4) * (2 * x - 2)) x := by
    refine (((hasDerivAt_id x).add_const 4).mul
      ((((hasDerivAt_id x).pow 2).sub ((hasDerivAt_id x).const_mul 2)).add_const 2)).congr_deriv ?_
    simp
  rw [h.deriv]
  ring

theorem heightBump_eq_zero {y : ℝ} (h : 1 ≤ |y|) : heightBump y = 0 := by
  have : 1 - y ^ 2 ≤ 0 := by nlinarith [sq_abs y]
  rw [heightBump, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem heightBump_eq {y : ℝ} (h : 1 / 10 ≤ 1 - y ^ 2) : heightBump y = 1 - y ^ 2 := by
  rw [heightBump, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem heightBump_mem (y : ℝ) : heightBump y ∈ Icc (0 : ℝ) 1 := by
  rcases le_total (1 - y ^ 2) 0 with h | h
  · rw [heightBump, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨mul_nonneg h (Real.smoothTransition.nonneg _),
      mul_le_one₀ (by nlinarith [sq_nonneg y]) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩

/-- Where the bump is at least `3/5` it is `1 - y²`. -/
theorem heightBump_eq_of_le {y : ℝ} (h : 3 / 5 ≤ heightBump y) : heightBump y = 1 - y ^ 2 := by
  refine heightBump_eq ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 : heightBump y ≤ max (1 - y ^ 2) 0 := by
    rcases le_total (1 - y ^ 2) 0 with h0 | h0
    · rw [heightBump, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
      exact le_max_right _ _
    · exact (mul_le_of_le_one_right h0 (Real.smoothTransition.le_one _)).trans (le_max_left _ _)
  have h2 : max (1 - y ^ 2) 0 ≤ 1 / 10 := max_le hlt.le (by norm_num)
  linarith

/-- The bump falls away from the middle. -/
theorem mul_deriv_heightBump_neg {y : ℝ} (hy : y ≠ 0) (h : |y| < 1) :
    y * deriv heightBump y < 0 := by
  set u : ℝ → ℝ := fun y => 1 - y ^ 2
  have hu : 0 < u y := by
    simp only [u]
    nlinarith [sq_abs y, abs_nonneg y]
  have hs : Monotone fun t : ℝ => Real.smoothTransition (t / (1 / 10)) := fun a b hab =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab (by norm_num))
  set F : ℝ → ℝ := fun t => t * Real.smoothTransition (t / (1 / 10))
  have hFd : DifferentiableAt ℝ (fun t => Real.smoothTransition (t / (1 / 10))) (u y) :=
    ((Real.smoothTransition.contDiff (n := 1)).comp (contDiff_id.div_const _)).differentiable
      (by simp) _
  have hF : HasDerivAt F (Real.smoothTransition (u y / (1 / 10)) +
      u y * deriv (fun t => Real.smoothTransition (t / (1 / 10))) (u y)) (u y) := by
    simpa [F, Pi.mul_def] using (hasDerivAt_id (u y)).mul hFd.hasDerivAt
  have hpos : 0 < Real.smoothTransition (u y / (1 / 10)) +
      u y * deriv (fun t => Real.smoothTransition (t / (1 / 10))) (u y) :=
    add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos (by positivity))
      (mul_nonneg hu.le hs.deriv_nonneg)
  have hd : HasDerivAt u (-(2 * y)) y := by
    simpa [u] using (((hasDerivAt_id y).pow 2).const_sub 1)
  rw [show deriv heightBump y = _ from (hF.comp y hd).deriv,
    show y * (_ * -(2 * y)) = -(2 * y ^ 2 * (Real.smoothTransition (u y / (1 / 10)) +
      u y * deriv (fun t => Real.smoothTransition (t / (1 / 10))) (u y))) by ring]
  exact neg_lt_zero.2 (mul_pos (by positivity) hpos)

theorem heightBump_zero : heightBump 0 = 1 := by
  rw [heightBump_eq (by norm_num)]
  norm_num

theorem deriv_heightBump_eq_zero {y : ℝ} (h : 1 ≤ |y|) : deriv heightBump y = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun z => by
    rw [heightBump_eq_zero h]
    exact (heightBump_mem z).1)

theorem mul_deriv_heightBump_nonpos (y : ℝ) : y * deriv heightBump y ≤ 0 := by
  rcases le_or_gt 1 |y| with h | h
  · rw [deriv_heightBump_eq_zero h, mul_zero]
  · rcases eq_or_ne y 0 with rfl | hy
    · rw [zero_mul]
    · exact (mul_deriv_heightBump_neg hy h).le

/-- Left of `1` the cubic stays below `22`. -/
theorem cubic_le {x : ℝ} (hx : x ≤ 1) : cubic x ≤ 22 := by
  simp only [cubic]
  nlinarith [mul_nonneg (sq_nonneg (x + 9 / 4)) (show 0 ≤ 5 / 2 - x by linarith)]

/-- The line left of the oval, straightened, and the oval. -/
def straightLevel (w : ℂ) : ℝ :=
  cubic w.re - 8 * Real.smoothTransition ((w.re + 3) / 1) * heightBump w.im

/-- The graph `re w = -4 + c * heightBump (im w)`, as a level. -/
def graphLevel (c : ℝ) (w : ℂ) : ℝ := w.re + 4 - c * heightBump w.im

/-- The zeros of a family in the plane are moved, with their sides, inside an open set that holds
those in `B`, if the others stand still. -/
theorem exists_isSupportedFamily_of_zeros {G : ℝ → ℂ → ℝ}
    (hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2) {O B : Set ℂ} (hO : IsOpen O)
    (hB : IsCompact B) (hBO : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, G t x = 0 → x ∈ O)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G t x = 0 → x ∈ B ∨ ∀ s, G s x = 0)
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (htr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, G t x = 0 → fderiv ℝ (G t) x (v x) ≠ 0) :
    ∃ Θ, Manifold.IsSupportedFamily O Θ ∧
      ∀ x, Real.sign (G 1 (Θ 1 x)) = Real.sign (G 0 x) := by
  set C := Prod.snd '' ((Icc (0 : ℝ) 1 ×ˢ B) ∩ {p : ℝ × ℂ | G p.1 p.2 = 0})
  have hC : IsCompact C := ((isCompact_Icc.prod hB).inter_right
    (isClosed_eq hG.continuous continuous_const)).image continuous_snd
  have hCO : C ⊆ O := by
    rintro _ ⟨⟨t, x⟩, ⟨⟨ht, hx⟩, h0⟩, rfl⟩
    exact hBO t ht x hx h0
  obtain ⟨Θ, hΘ, hiff⟩ := Manifold.exists_isSupportedFamily_zeroSet hG hO hC hCO
    (fun t ht x h0 => (hfix t ht x h0).imp_left fun hx => ⟨(t, x), ⟨⟨ht, hx⟩, h0⟩, rfl⟩)
    hv fun t ht x hx h0 => by
      obtain ⟨⟨s, y⟩, ⟨⟨-, hy⟩, -⟩, rfl⟩ := hx
      exact htr t ht y hy h0
  refine ⟨Θ, hΘ, fun x => ?_⟩
  have hc : Continuous fun t => G t (Θ t x) :=
    hG.continuous.comp (continuous_id.prodMk
      (hΘ.1.continuous.comp (continuous_id.prodMk continuous_const)))
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases lt_trichotomy (G 0 x) 0 with h | h | h
  · have : G 1 (Θ 1 x) < 0 := by
      by_contra hge
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
        (show (0 : ℝ) ∈ Icc (G 0 (Θ 0 x)) (G 1 (Θ 1 x)) by
          rw [hΘ.2.1]; exact ⟨h.le, not_lt.1 hge⟩)
      exact h.ne ((hiff t ht x).1 ht0)
    rw [Real.sign_of_neg h, Real.sign_of_neg this]
  · rw [h, (hiff 1 h1 x).2 h]
  · have : 0 < G 1 (Θ 1 x) := by
      by_contra hle
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
        (show (0 : ℝ) ∈ Icc (G 1 (Θ 1 x)) (G 0 (Θ 0 x)) by
          rw [hΘ.2.1]; exact ⟨not_lt.1 hle, h.le⟩)
      exact h.ne' ((hiff t ht x).1 ht0)
    rw [Real.sign_of_pos h, Real.sign_of_pos this]

/-- The derivative of a function of the two coordinates separately along a vector. -/
theorem fderiv_separated {a b : ℝ → ℝ} {x : ℂ} (ha : DifferentiableAt ℝ a x.re)
    (hb : DifferentiableAt ℝ b x.im) (w : ℂ) :
    fderiv ℝ (fun z : ℂ => a z.re - b z.im) x w = w.re * deriv a x.re - w.im * deriv b x.im := by
  have h : HasFDerivAt (fun z : ℂ => a z.re - b z.im) _ x :=
    (ha.hasFDerivAt.comp x Complex.reCLM.hasFDerivAt).sub
      (hb.hasFDerivAt.comp x Complex.imCLM.hasFDerivAt)
  rw [h.fderiv]
  simp [fderiv_eq_smul_deriv]

/-- The weight that switches the bump off on the left. -/
def leftWeight (t x : ℝ) : ℝ :=
  1 - t * (1 - Real.smoothTransition ((x + 3) / 1))

/-- **Straightening the line left of the axis.**  A family supported left of the oval carries
the level `8` to the straight line on the left and the oval. -/
theorem exists_isSupportedFamily_straighten :
    ∃ Θ, Manifold.IsSupportedFamily (Ioo (-6) (-2) ×ℂ Ioo (-2) 2) Θ ∧
      ∀ x : ℂ, Real.sign (straightLevel (Θ 1 x)) =
        Real.sign (cubic x.re - 8 * heightBump x.im) := by
  set G : ℝ → ℂ → ℝ := fun t z => cubic z.re - 8 * leftWeight t z.re * heightBump z.im
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, leftWeight t x ∈ Icc (0 : ℝ) 1 := fun t ht x => by
    have h1 := Real.smoothTransition.nonneg ((x + 3) / 1)
    have h2 := Real.smoothTransition.le_one ((x + 3) / 1)
    constructor <;> simp only [leftWeight] <;> nlinarith [ht.1, ht.2]
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2 := by
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.smoothTransition ((p.2.1 + 3) / 1) :=
      Real.smoothTransition.contDiff.comp
        (((Complex.reCLM.contDiff.comp contDiff_snd).add contDiff_const).div_const _)
    exact (contDiff_cubic.comp (Complex.reCLM.contDiff.comp contDiff_snd)).sub
      ((contDiff_const.mul (contDiff_const.sub (contDiff_fst.mul (contDiff_const.sub hs)))).mul
        (contDiff_heightBump.comp (Complex.imCLM.contDiff.comp contDiff_snd)))
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, G t z = 0 → cubic z.re ∈ Icc (0 : ℝ) 8 :=
    fun t ht z h0 => by
      obtain ⟨a, b⟩ := hw t ht z.re
      obtain ⟨a', b'⟩ := heightBump_mem z.im
      simp only [G, sub_eq_zero] at h0
      rw [h0]
      constructor <;> nlinarith
  have hstill : ∀ z : ℂ, -2 < z.re → ∀ s, G s z = G 0 z := fun z hz s => by
    have : Real.smoothTransition ((z.re + 3) / 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [div_one]; linarith)
    simp only [G, leftWeight, this]
    ring
  have hleft : ∀ x : ℝ, cubic x ∈ Icc (0 : ℝ) 8 → x ∈ Icc (-4 : ℝ) (-7 / 2) ∨ -1 < x :=
    fun x hx => by
      simp only [cubic, mem_Icc] at hx
      rcases le_or_gt x (-1) with h | h
      · refine Or.inl ⟨by nlinarith [sq_nonneg (x - 1)], ?_⟩
        by_contra h'
        rw [not_le] at h'
        nlinarith [mul_pos (show 0 < x + 7 / 2 by linarith) (show 0 < 1 - x by linarith),
          mul_nonneg (mul_nonneg (show 0 ≤ x + 7 / 2 by linarith) (show 0 ≤ -1 - x by linarith))
            (show 0 ≤ 1 - x by linarith)]
      · exact Or.inr h
  obtain ⟨Θ, hΘ, hiff⟩ := exists_isSupportedFamily_of_zeros hG
    (B := Icc (-4 : ℝ) (-7 / 2) ×ℂ Icc (-1 : ℝ) 1) (O := Ioo (-6) (-2) ×ℂ Ioo (-2) 2)
    ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im))
    (isCompact_Icc.reProdIm isCompact_Icc)
    (fun t _ w hw' _ => ⟨Icc_subset_Ioo (by norm_num) (by norm_num) hw'.1,
      Icc_subset_Ioo (by norm_num) (by norm_num) hw'.2⟩)
    (fun t ht z h0 => by
      rcases hleft _ (hbound t ht z h0) with hz | hz
      · rcases le_or_gt |z.im| 1 with hy | hy
        · exact Or.inl ⟨hz, abs_le.1 hy⟩
        · refine Or.inr fun s => ?_
          simp only [G, heightBump_eq_zero hy.le, mul_zero, sub_zero] at h0 ⊢
          exact h0
      · exact Or.inr fun s => by rw [hstill z (by linarith) s, ← hstill z (by linarith) t, h0])
    (v := fun _ => (1 : ℂ)) contDiff_const fun t ht z hz h0 => by
      have he : G t =ᶠ[𝓝 z] fun w => cubic w.re - 8 * (1 - t) * heightBump w.im := by
        filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
          (show z.re < -3 by linarith [hz.1.2])] with w hw'
        have : Real.smoothTransition ((w.re + 3) / 1) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by rw [div_one]; linarith [show w.re < -3 from hw'])
        simp only [G, leftWeight, this]
        ring
      rw [he.fderiv_eq, fderiv_separated (a := cubic) (b := fun y => 8 * (1 - t) * heightBump y)
        (contDiff_cubic.differentiable (by simp) _)
        ((contDiff_heightBump.differentiable (by simp) _).const_mul _), deriv_cubic]
      have := hz.1.2
      simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, sub_zero]
      nlinarith
  refine ⟨Θ, hΘ, fun x => ?_⟩
  simpa [G, leftWeight, straightLevel] using hiff x

/-- The straightened level is the straight line left of `-1` and the oval right of it. -/
theorem straightLevel_eq_zero_iff {w : ℂ} : straightLevel w = 0 ↔
    w.re = -4 ∨ (-1 < w.re ∧ cubic w.re = 8 * heightBump w.im) := by
  obtain ⟨k0, k1⟩ := heightBump_mem w.im
  have t0 := Real.smoothTransition.nonneg ((w.re + 3) / 1)
  have t1 := Real.smoothTransition.le_one ((w.re + 3) / 1)
  constructor
  · intro h
    rw [straightLevel, sub_eq_zero] at h
    have h8 : cubic w.re ≤ 8 := h ▸ by nlinarith
    rcases lt_or_ge (-1) w.re with hw | hw
    · refine Or.inr ⟨hw, ?_⟩
      rwa [Real.smoothTransition.one_of_one_le (by rw [div_one]; linarith), mul_one] at h
    · left
      have hw3 : w.re ≤ -3 := by
        by_contra hlt
        simp only [cubic] at h8
        nlinarith [mul_pos (show 0 < w.re + 3 by linarith) (show 0 < 1 - w.re by linarith),
          mul_nonneg (mul_nonneg (show 0 ≤ w.re + 3 by linarith) (show 0 ≤ -1 - w.re by linarith))
            (show 0 ≤ 1 - w.re by linarith)]
      rw [Real.smoothTransition.zero_of_nonpos (by rw [div_one]; linarith), mul_zero, zero_mul,
        cubic, mul_eq_zero] at h
      exact h.elim (fun h => by linarith) fun h => absurd h (by nlinarith [sq_nonneg (w.re - 1)])
  · rintro (h | ⟨h, h'⟩)
    · rw [straightLevel, h, Real.smoothTransition.zero_of_nonpos (by norm_num)]
      simp [cubic]
    · rw [straightLevel, Real.smoothTransition.one_of_one_le (by rw [div_one]; linarith), h']
      ring

/-- **Passing on the right.**  A family supported away from the rays carries the level `25` to the
graph `x = -4 + 25 k / 4` over the height, which passes the point of the axis on the right. -/
theorem exists_isSupportedFamily_pass :
    ∃ Θ, Manifold.IsSupportedFamily passDomain Θ ∧
      ∀ x : ℂ, Real.sign (graphLevel (25 / 4) (Θ 1 x)) =
        Real.sign (cubic x.re - 25 * heightBump x.im) := by
  set a : ℝ → ℝ → ℝ := fun t x => (1 - t) * cubic x + t * (4 * (x + 4))
  set G : ℝ → ℂ → ℝ := fun t z => a t z.re - 25 * heightBump z.im
  have hfac : ∀ t x, a t x = (x + 4) * ((1 - t) * (x ^ 2 - 2 * x + 2) + t * 4) := fun t x => by
    simp only [a, cubic]
    ring
  have hfacpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, 1 ≤ (1 - t) * (x ^ 2 - 2 * x + 2) + t * 4 :=
    fun t ht x => by nlinarith [ht.1, ht.2, sq_nonneg (x - 1)]
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2 :=
    (((contDiff_const.sub contDiff_fst).mul
      (contDiff_cubic.comp (Complex.reCLM.contDiff.comp contDiff_snd))).add
        (contDiff_fst.mul (contDiff_const.mul
          ((Complex.reCLM.contDiff.comp contDiff_snd).add contDiff_const)))).sub
      (contDiff_const.mul (contDiff_heightBump.comp (Complex.imCLM.contDiff.comp contDiff_snd)))
  have hbox : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, G t z = 0 → z.re ∈ Icc (-4 : ℝ) 3 :=
    fun t ht z h0 => by
    obtain ⟨k0, k1⟩ := heightBump_mem z.im
    simp only [G, sub_eq_zero, hfac] at h0
    have hf := hfacpos t ht z.re
    constructor
    · by_contra h
      rw [not_le] at h
      nlinarith
    · by_contra h
      rw [not_le] at h
      have : 4 ≤ (1 - t) * (z.re ^ 2 - 2 * z.re + 2) + t * 4 := by
        nlinarith [ht.1, ht.2, mul_pos (sub_pos.2 h) (show 0 < z.re + 1 by linarith)]
      nlinarith
  obtain ⟨Θ, hΘ, hiff⟩ := exists_isSupportedFamily_of_zeros hG
    (B := Icc (-4 : ℝ) 3 ×ℂ Icc (-1 : ℝ) 1) isOpen_passDomain
    (isCompact_Icc.reProdIm isCompact_Icc)
    (fun t ht w hw' h0 => by
      refine ⟨⟨Icc_subset_Ioo (by norm_num) (by norm_num) hw'.1,
        Icc_subset_Ioo (by norm_num) (by norm_num) hw'.2⟩, ?_⟩
      rintro ⟨hy, hx⟩
      simp only [G, sub_eq_zero, hy, heightBump_zero] at h0
      rcases hx with hx | hx
      · simp only [a] at h0
        nlinarith [cubic_le hx, ht.1, ht.2]
      · have e : w.re = 3 := le_antisymm hw'.1.2 hx
        simp only [a, cubic, e] at h0
        nlinarith [ht.1, ht.2])
    (fun t ht z h0 => by
      rcases le_or_gt |z.im| 1 with hy | hy
      · exact Or.inl ⟨hbox t ht z h0, abs_le.1 hy⟩
      · refine Or.inr fun s => ?_
        simp only [G, hfac, heightBump_eq_zero hy.le, mul_zero, sub_zero, mul_eq_zero] at h0 ⊢
        exact Or.inl (h0.resolve_right (by linarith [hfacpos t ht z.re])))
    (v := fun z => ⟨expNegInvGlue (3 * z.re ^ 2 + 4 * z.re - 6), z.im⟩)
    (Complex.equivRealProdCLM.symm.contDiff.comp
      ((expNegInvGlue.contDiff.comp (((contDiff_const.mul (Complex.reCLM.contDiff.pow 2)).add
        (contDiff_const.mul Complex.reCLM.contDiff)).sub contDiff_const)).prodMk
          Complex.imCLM.contDiff))
    fun t ht z hz h0 => by
      have hd : deriv (a t) z.re = (1 - t) * (3 * z.re ^ 2 + 4 * z.re - 6) + t * 4 := by
        have h : HasDerivAt (a t) _ z.re :=
          ((contDiff_cubic.differentiable (by simp) z.re).hasDerivAt.const_mul (1 - t)).add
            ((((hasDerivAt_id z.re).add_const 4).const_mul 4).const_mul t)
        rw [h.deriv, deriv_cubic]
        ring
      rw [fderiv_separated (a := a t) (b := fun y => 25 * heightBump y)
        ((((contDiff_const.mul contDiff_cubic).add (contDiff_const.mul
          (contDiff_const.mul (contDiff_id.add contDiff_const)))).differentiable (n := ∞)
            (by simp)) z.re)
        ((contDiff_heightBump.differentiable (by simp) _).const_mul _), hd,
        deriv_const_mul _ (contDiff_heightBump.differentiable (by simp) _)]
      simp only
      set p := 3 * z.re ^ 2 + 4 * z.re - 6 with hp
      have hk := mul_deriv_heightBump_nonpos z.im
      have hη : 0 ≤ expNegInvGlue p * ((1 - t) * p + t * 4) := by
        rcases le_or_gt p 0 with hp0 | hp0
        · rw [expNegInvGlue.zero_of_nonpos hp0, zero_mul]
        · exact mul_nonneg (expNegInvGlue.nonneg p) (by nlinarith [ht.1, ht.2])
      by_cases hmid : z.im ≠ 0 ∧ |z.im| < 1
      · have := mul_deriv_heightBump_neg hmid.1 hmid.2
        nlinarith
      · have hp0 : 0 < p := by
          simp only [G, sub_eq_zero] at h0
          rw [not_and_or, not_ne_iff, not_lt] at hmid
          rcases hmid with hy | hy
          · have hx : 1 < z.re := by
              by_contra hx
              rw [not_lt] at hx
              simp only [hy, heightBump_zero, a] at h0
              nlinarith [cubic_le hx, ht.1, ht.2]
            nlinarith
          · rw [heightBump_eq_zero hy, mul_zero, hfac, mul_eq_zero] at h0
            rcases h0 with h0 | h0
            · rw [hp, show z.re = -4 by linarith]; norm_num
            · linarith [hfacpos t ht z.re]
        have : 0 < expNegInvGlue p * ((1 - t) * p + t * 4) :=
          mul_pos (expNegInvGlue.pos_of_pos hp0) (by
            rcases le_or_gt t (1 / 2) with ht' | ht'
            · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hp0) (by linarith [ht.1])
            · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) hp0.le)
                (by linarith))
        nlinarith
  refine ⟨Θ, hΘ, fun x => ?_⟩
  have h4 : ∀ r : ℝ, Real.sign (4 * r) = Real.sign r := fun r => by
    rcases lt_trichotomy r 0 with h | rfl | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (by linarith)]
    · simp
    · rw [Real.sign_of_pos h, Real.sign_of_pos (by linarith)]
  have e := hiff x
  simp only [G, a, sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero] at e
  rw [← e, ← h4, graphLevel]
  congr 1
  ring

/-- **Straightening a graph over the height.**  A family supported near the rectangle under the
graph `x = a + c k` carries it to the straight line `x = a`. -/
theorem exists_isSupportedFamily_graph {a c : ℝ} (hc : 0 ≤ c) {O : Set ℂ} (hO : IsOpen O)
    (hcO : Icc a (a + c) ×ℂ Icc (-1) 1 ⊆ O) :
    ∃ Θ, Manifold.IsSupportedFamily O Θ ∧
      ∀ x : ℂ, Real.sign ((Θ 1 x).re - a) = Real.sign (x.re - a - c * heightBump x.im) := by
  set G : ℝ → ℂ → ℝ := fun t z => z.re - a - (1 - t) * c * heightBump z.im
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2 :=
    ((Complex.reCLM.contDiff.comp contDiff_snd).sub contDiff_const).sub
      (((contDiff_const.sub contDiff_fst).mul contDiff_const).mul
        (contDiff_heightBump.comp (Complex.imCLM.contDiff.comp contDiff_snd)))
  obtain ⟨Θ, hΘ, hiff⟩ := exists_isSupportedFamily_of_zeros hG hO
    (B := Icc a (a + c) ×ℂ Icc (-1) 1) (isCompact_Icc.reProdIm isCompact_Icc)
    (fun _ _ _ hx _ => hcO hx)
    (fun t ht z h0 => by
      rcases le_or_gt |z.im| 1 with hy | hy
      · simp only [G, sub_eq_zero] at h0
        obtain ⟨k0, k1⟩ := heightBump_mem z.im
        have h1 : (1 - t) * c * heightBump z.im ≤ c :=
          (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.2 ht.2) hc) k1).trans
            (mul_le_of_le_one_left hc (by linarith [ht.1]))
        have h2 : 0 ≤ (1 - t) * c * heightBump z.im :=
          mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hc) k0
        exact Or.inl ⟨⟨by linarith, by linarith⟩, abs_le.1 hy⟩
      · refine Or.inr fun s => ?_
        simp only [G, heightBump_eq_zero hy.le, mul_zero, sub_zero] at h0 ⊢
        exact h0)
    (v := fun _ => (1 : ℂ)) contDiff_const fun t _ z _ _ => by
      rw [fderiv_separated (a := fun x => x - a) (b := fun y => (1 - t) * c * heightBump y)
        (differentiableAt_id.sub_const a)
        ((contDiff_heightBump.differentiable (by simp) _).const_mul _)]
      simp
  exact ⟨Θ, hΘ, fun x => by simpa [G] using hiff x⟩

end Lasagna.Winding

end
