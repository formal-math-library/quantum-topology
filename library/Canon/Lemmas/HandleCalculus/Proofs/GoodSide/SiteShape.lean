/-
The shape of the good domain of a slide in the plane.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SiteSteps
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The shape of the good domain of a slide in the plane

For a graph `g` passing the unit circle on one side a function of the plane is defined which is
`64` times the square of the distance to the graph, measured vertically, near the graph and far
out, and `64` times that to the circle near the circle. Besides these two curves its only critical
points outside the radius `1 / 2` and in `|x| < 3` are saddles on the axis `x = 0`.

## Main definitions and results

* `HandleCalculus.Site.IsSiteGraph g`, `HandleCalculus.Site.shape g b x y`;
* `exists_hasDerivAt_shape_vertical`, `exists_hasDerivAt_shape_radial`: where it increases away
  from the curves; `eq_saddle_of_shape`: the other critical points.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace HandleCalculus.Site

/-- A graph which is `-3` for `3 ≤ |x|`, constantly `3` or `-3` for `|x| ≤ 2`, and monotone on
either side in between. -/
structure IsSiteGraph (g : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  mem : ∀ x, g x ∈ Icc (-3 : ℝ) 3
  outer : ∀ x, 3 ≤ |x| → g x = -3
  inner : ∀ x, |x| ≤ 2 → g x = g 0
  centre : g 0 = 3 ∨ g 0 = -3
  descends : ∀ x, x * deriv g x ≤ 0

/-- One up to `b`, zero from the middle between `b` and `1` on. -/
def bump (b u : ℝ) : ℝ := smoothTransition (((1 + b) / 2 - u) / ((1 - b) / 2))

/-- Zero for `|x| ≤ 5`, one for `6 ≤ |x|`. -/
def farWeight (x : ℝ) : ℝ := smoothTransition ((x ^ 2 - 25) / 11)

/-- Vanishes on the graph and on the circle. -/
def crossCore (g : ℝ → ℝ) (x y : ℝ) : ℝ := 8 * ((y - g x) * (x ^ 2 + y ^ 2 - 1)) ^ 2

/-- The shape. -/
def shape (g : ℝ → ℝ) (b x y : ℝ) : ℝ :=
  (1 - farWeight x) *
      (crossCore g x y + bump b (64 * (y - g x) ^ 2) * (64 * (y - g x) ^ 2 - crossCore g x y) +
        bump b (64 * (√(x ^ 2 + y ^ 2) - 1) ^ 2) *
          (64 * (√(x ^ 2 + y ^ 2) - 1) ^ 2 - crossCore g x y)) +
    farWeight x * (64 * (y - g x) ^ 2)

variable {g : ℝ → ℝ} {b x y u : ℝ}

/-- Up to `b` the bump is one. -/
theorem bump_eq_one (hb : b < 1) (hu : u ≤ b) : bump b u = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

/-- From the middle on the bump is zero. -/
theorem bump_eq_zero (hb : b < 1) (hu : (1 + b) / 2 ≤ u) : bump b u = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The bump is smooth. -/
theorem contDiff_bump (b : ℝ) : ContDiff ℝ ∞ (bump b) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The bump is antitone, and constant from the middle on. -/
theorem deriv_bump (hb : b < 1) :
    deriv (bump b) u ≤ 0 ∧ ((1 + b) / 2 ≤ u → deriv (bump b) u = 0) := by
  refine ⟨Antitone.deriv_nonpos fun v w h => smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith)), fun hu => ?_⟩
  have : IsLocalMin (bump b) u := Eventually.of_forall fun v => by
    rw [bump_eq_zero hb hu]
    exact smoothTransition.nonneg _
  exact this.deriv_eq_zero

/-- In the strip `|x| ≤ 5` the weight is zero. -/
theorem farWeight_eq_zero (h : |x| ≤ 5) : farWeight x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [sq_abs x, abs_nonneg x]) (by norm_num))

/-- From `|x| = 6` on the weight is one. -/
theorem farWeight_eq_one (h : 6 ≤ |x|) : farWeight x = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; nlinarith [sq_abs x])

/-- The shape is smooth off the origin. -/
theorem contDiffAt_shape (hg : IsSiteGraph g) {p : ℝ × ℝ} (hp : 0 < p.1 ^ 2 + p.2 ^ 2) (b : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => shape g b p.1 p.2) p := by
  have hx : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1) p := contDiffAt_fst
  have hy : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2) p := contDiffAt_snd
  have hσ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2 - g p.1) p :=
    hy.sub (hg.contDiff.contDiffAt.comp p hx)
  have hm : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) p := (hx.pow 2).add (hy.pow 2)
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => crossCore g p.1 p.2) p :=
    contDiffAt_const.mul ((hσ.mul (hm.sub contDiffAt_const)).pow 2)
  have hu : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 64 * (p.2 - g p.1) ^ 2) p :=
    contDiffAt_const.mul (hσ.pow 2)
  have hv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 64 * (√(p.1 ^ 2 + p.2 ^ 2) - 1) ^ 2) p :=
    contDiffAt_const.mul ((((contDiffAt_sqrt hp.ne').comp p hm).sub contDiffAt_const).pow 2)
  have hw : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => farWeight p.1) p :=
    smoothTransition.contDiff.contDiffAt.comp p (((hx.pow 2).sub contDiffAt_const).div_const _)
  exact ((contDiffAt_const.sub hw).mul ((hc.add
    (((contDiff_bump b).contDiffAt.comp p hu).mul (hu.sub hc))).add
    (((contDiff_bump b).contDiffAt.comp p hv).mul (hv.sub hc)))).add (hw.mul hu)

/-- Near the circle one is far from the graph. -/
theorem IsSiteGraph.dist_of_radius_le (hg : IsSiteGraph g) (h : √(x ^ 2 + y ^ 2) ≤ 9 / 8) :
    |x| < 2 ∧ g x = g 0 ∧ 15 / 8 ≤ |y - g x| ∧ |y| ≤ √(x ^ 2 + y ^ 2) := by
  have hy : |y| ≤ √(x ^ 2 + y ^ 2) := abs_le_sqrt (by nlinarith [sq_nonneg x])
  have hx : |x| ≤ √(x ^ 2 + y ^ 2) := abs_le_sqrt (by nlinarith [sq_nonneg y])
  have hgx := hg.inner x (by linarith)
  refine ⟨by linarith, hgx, ?_, hy⟩
  have := abs_le.1 (hy.trans h)
  rcases hg.centre with e | e <;> rw [hgx, e, le_abs] <;> [right; left] <;> linarith

/-- The bump of the circle vanishes away from it. -/
theorem bump_circle_eq_zero (hb : b < 1) (h : 9 / 8 ≤ √(x ^ 2 + y ^ 2)) :
    bump b (64 * (√(x ^ 2 + y ^ 2) - 1) ^ 2) = 0 :=
  bump_eq_zero hb (by nlinarith)

/-- At one point at most one of the bumps is not zero. -/
theorem IsSiteGraph.bump_eq_zero_or (hg : IsSiteGraph g) (hb : b < 1) :
    bump b (64 * (y - g x) ^ 2) = 0 ∨ bump b (64 * (√(x ^ 2 + y ^ 2) - 1) ^ 2) = 0 := by
  rcases le_or_gt (9 / 8) (√(x ^ 2 + y ^ 2)) with h | h
  · exact Or.inr (bump_circle_eq_zero hb h)
  · refine Or.inl (bump_eq_zero hb ?_)
    have := (hg.dist_of_radius_le h.le).2.2.1
    nlinarith [sq_abs (y - g x)]

/-- The shape is not negative and bounded in the square. -/
theorem shape_mem (hg : IsSiteGraph g) (hb : b < 1) (hx : |x| ≤ 8) (hy : |y| ≤ 8) :
    shape g b x y ∈ Icc (0 : ℝ) 20000000 := by
  set σ := y - g x
  set c := crossCore g x y
  set u := 64 * σ ^ 2
  set v := 64 * (√(x ^ 2 + y ^ 2) - 1) ^ 2
  have hx2 : x ^ 2 ≤ 64 := by nlinarith [sq_abs x, abs_nonneg x]
  have hy2 : y ^ 2 ≤ 64 := by nlinarith [sq_abs y, abs_nonneg y]
  have hσ : σ ^ 2 ≤ 121 := by
    have := hg.mem x
    have := abs_le.1 hy
    exact (sq_le_sq' (b := 11) (by simp only [σ]; linarith [this.1, (hg.mem x).2])
      (by simp only [σ]; linarith [this.2, (hg.mem x).1])).trans (by norm_num)
  have hs := sqrt_nonneg (x ^ 2 + y ^ 2)
  have hs2 : √(x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := sq_sqrt (by positivity)
  have hv : v ≤ 20000000 := by simp only [v]; nlinarith
  have hv0 : 0 ≤ v := by positivity
  have hu : u ≤ 20000000 := by simp only [u]; linarith
  have hu0 : 0 ≤ u := by positivity
  have hm : (x ^ 2 + y ^ 2 - 1) ^ 2 ≤ 128 ^ 2 := by nlinarith
  have hc : c ≤ 20000000 := by
    have := mul_le_mul hσ hm (by positivity) (by norm_num)
    simp only [c, crossCore, mul_pow]
    linarith
  have hc0 : 0 ≤ c := by simp only [c, crossCore]; positivity
  set φ := bump b u
  set ψ := bump b v
  have hφ : φ ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hψ : ψ ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hmid : c + φ * (u - c) + ψ * (v - c) ∈ Icc (0 : ℝ) 20000000 := by
    rcases hg.bump_eq_zero_or (x := x) (y := y) hb with e | e
    · rw [show φ = 0 from e]
      simpa using convex_Icc (0 : ℝ) 20000000 |>.add_smul_sub_mem ⟨hc0, hc⟩ ⟨hv0, hv⟩ hψ
    · rw [show ψ = 0 from e]
      simpa using convex_Icc (0 : ℝ) 20000000 |>.add_smul_sub_mem ⟨hc0, hc⟩ ⟨hu0, hu⟩ hφ
  have hw : farWeight x ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have := (convex_Icc (0 : ℝ) 20000000).add_smul_sub_mem hmid ⟨hu0, hu⟩ hw
  simp only [smul_eq_mul] at this
  convert this using 1
  simp only [shape, u, v, c, φ, ψ, σ]
  ring

/-- Near the graph the shape is `64` times the square of the vertical distance. -/
theorem shape_eq_of_near_graph (hg : IsSiteGraph g) (hb : b < 1) (h : 64 * (y - g x) ^ 2 ≤ b) :
    shape g b x y = 64 * (y - g x) ^ 2 := by
  have h2 : bump b (64 * (√(x ^ 2 + y ^ 2) - 1) ^ 2) = 0 := by
    refine (hg.bump_eq_zero_or (x := x) (y := y) hb).resolve_left ?_
    rw [bump_eq_one hb h]
    exact one_ne_zero
  rw [shape, h2, bump_eq_one hb h]
  ring

/-- Near the circle the shape is `64` times the square of the distance to it. -/
theorem shape_eq_of_near_circle (hg : IsSiteGraph g) (hb : b < 1)
    (h : 64 * (√(x ^ 2 + y ^ 2) - 1) ^ 2 ≤ b) :
    shape g b x y = 64 * (√(x ^ 2 + y ^ 2) - 1) ^ 2 := by
  have h1 : bump b (64 * (y - g x) ^ 2) = 0 := by
    refine (hg.bump_eq_zero_or (x := x) (y := y) hb).resolve_right ?_
    rw [bump_eq_one hb h]
    exact one_ne_zero
  have hr : √(x ^ 2 + y ^ 2) ≤ 9 / 8 := by nlinarith
  rw [shape, h1, bump_eq_one hb h,
    farWeight_eq_zero ((hg.dist_of_radius_le hr).1.le.trans (by norm_num))]
  ring

/-- Far out the shape is `64` times the square of the vertical distance to the line. -/
theorem shape_eq_of_far (hg : IsSiteGraph g) (h : 6 ≤ |x|) :
    shape g b x y = 64 * (y + 3) ^ 2 := by
  rw [shape, farWeight_eq_one h, hg.outer x (by linarith)]
  ring

/-- The shape increases vertically away from the graph. -/
theorem exists_hasDerivAt_shape_vertical (hb : b < 1) (hr : 9 / 8 < √(x ^ 2 + y ^ 2))
    (hσ : y - g x ≠ 0) (hm : 0 < x ^ 2 + y ^ 2 - 1)
    (hk : 0 < x ^ 2 + y ^ 2 - 1 + 2 * y * (y - g x))
    (hcore : 64 * (y - g x) ^ 2 < 1 → 8 ≤ (x ^ 2 + y ^ 2 - 1) ^ 2) :
    ∃ d, HasDerivAt (fun η => shape g b x η) d y ∧ 0 < (y - g x) * d := by
  set σ := y - g x
  set m := x ^ 2 + y ^ 2 - 1
  set k := m + 2 * y * σ
  set u := 64 * σ ^ 2
  set w := farWeight x
  set φ := bump b u
  set φ' := deriv (bump b) u
  have hev : (fun η => shape g b x η) =ᶠ[𝓝 y] fun η => (1 - w) * (crossCore g x η +
      bump b (64 * (η - g x) ^ 2) * (64 * (η - g x) ^ 2 - crossCore g x η)) +
      w * (64 * (η - g x) ^ 2) := by
    have hc : Continuous fun η : ℝ => √(x ^ 2 + η ^ 2) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hr)] with η hη
    rw [shape, bump_circle_eq_zero hb hη.le]
    ring
  have hs : HasDerivAt (fun η : ℝ => η - g x) 1 y := (hasDerivAt_id' y).sub_const _
  have hu : HasDerivAt (fun η : ℝ => 64 * (η - g x) ^ 2) (128 * σ) y :=
    ((hs.pow 2).const_mul 64).congr_deriv (by simp only [σ]; ring)
  have hc : HasDerivAt (fun η : ℝ => crossCore g x η) (16 * (σ * m) * k) y :=
    (((hs.mul ((((hasDerivAt_id' y).pow 2).const_add (x ^ 2)).sub_const 1)).pow 2).const_mul 8
      ).congr_deriv (by simp [σ, m, k]; ring)
  have hφ : HasDerivAt (fun η : ℝ => bump b (64 * (η - g x) ^ 2)) (φ' * (128 * σ)) y :=
    ((contDiff_bump b).differentiable (by simp) _).hasDerivAt.comp y hu
  have hd := ((hc.add (hφ.mul (hu.sub hc))).const_mul (1 - w)).add (hu.const_mul w)
  refine ⟨_, hd.congr_of_eventuallyEq hev, ?_⟩
  have hφ01 : 0 ≤ φ ∧ φ ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hw01 : 0 ≤ w ∧ w ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hcc : crossCore g x y = 8 * (σ * m) ^ 2 := rfl
  have h1 : 0 ≤ φ' * (u - 8 * (σ * m) ^ 2) := by
    rcases lt_or_ge u 1 with hu1 | hu1
    · refine mul_nonneg_of_nonpos_of_nonpos (deriv_bump hb).1 ?_
      nlinarith [hcore hu1, sq_nonneg σ]
    · rw [show φ' = 0 from (deriv_bump hb).2 (by linarith)]
      simp
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hmid : 0 < (1 - φ) * (16 * (m * k)) + φ * 128 := by
    rcases hφ01.2.lt_or_eq with h | h
    · have : 0 < (1 - φ) * (16 * (m * k)) := mul_pos (sub_pos.2 h) (by positivity)
      linarith [hφ01.1]
    · rw [h]; norm_num
  have hgoal : 0 < σ ^ 2 * ((1 - w) * ((1 - φ) * (16 * (m * k)) + φ * 128 +
      128 * (φ' * (u - 8 * (σ * m) ^ 2))) + w * 128) := by
    refine mul_pos hσ2 ?_
    rcases hw01.2.lt_or_eq with h | h
    · have : 0 < (1 - w) * ((1 - φ) * (16 * (m * k)) + φ * 128 +
          128 * (φ' * (u - 8 * (σ * m) ^ 2))) := mul_pos (sub_pos.2 h) (by positivity)
      linarith [hw01.1]
    · rw [h]; norm_num
  refine hgoal.trans_eq ?_
  simp only [Pi.sub_apply, hcc, φ, φ', u, σ]
  ring

/-- Between the radius `1 / 2` and `9 / 8` the shape increases along rays away from the
circle. -/
theorem exists_hasDerivAt_shape_radial (hg : IsSiteGraph g) (hb : b < 1)
    (h₁ : 1 / 2 < √(x ^ 2 + y ^ 2)) (h₂ : √(x ^ 2 + y ^ 2) < 9 / 8)
    (hq : √(x ^ 2 + y ^ 2) ≠ 1) :
    ∃ d, HasDerivAt (fun s => shape g b (s * x) (s * y)) d 1 ∧
      0 < (√(x ^ 2 + y ^ 2) - 1) * d := by
  obtain ⟨-, hgx, hσ, hy⟩ := hg.dist_of_radius_le h₂.le
  set r := √(x ^ 2 + y ^ 2)
  set q := r - 1
  set σ := y - g x
  set v := 64 * q ^ 2
  set φ := bump b v
  set φ' := deriv (bump b) v
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := sq_sqrt (by positivity)
  have hev : (fun s => shape g b (s * x) (s * y)) =ᶠ[𝓝 (1 : ℝ)] fun s =>
      8 * ((s * y - g 0) * ((s * r) ^ 2 - 1)) ^ 2 + bump b (64 * (s * r - 1) ^ 2) *
        (64 * (s * r - 1) ^ 2 - 8 * ((s * y - g 0) * ((s * r) ^ 2 - 1)) ^ 2) := by
    have h0 : ∀ᶠ s in 𝓝 (1 : ℝ), 0 < s := eventually_gt_nhds one_pos
    have h1 : ∀ᶠ s in 𝓝 (1 : ℝ), s * r < 9 / 8 :=
      ((continuous_id.mul continuous_const).tendsto' _ _ (one_mul r)).eventually
        (eventually_lt_nhds h₂)
    filter_upwards [h0, h1] with s hs hsr
    have e2 : (s * r) ^ 2 = (s * x) ^ 2 + (s * y) ^ 2 := by rw [mul_pow, hr2]; ring
    have e : √((s * x) ^ 2 + (s * y) ^ 2) = s * r := by
      rw [← e2, sqrt_sq (by positivity)]
    obtain ⟨hsx, hsg, hsσ, -⟩ := hg.dist_of_radius_le (x := s * x) (y := s * y) (e ▸ hsr.le)
    have hz : bump b (64 * (s * y - g (s * x)) ^ 2) = 0 :=
      bump_eq_zero hb (by nlinarith [sq_abs (s * y - g (s * x))])
    rw [shape, hz, farWeight_eq_zero (hsx.le.trans (by norm_num)), e, crossCore, ← e2, hsg]
    ring
  have hs : HasDerivAt (fun s : ℝ => s * r - 1) r 1 := by
    simpa using ((hasDerivAt_id' (1 : ℝ)).mul_const r).sub_const 1
  have hv : HasDerivAt (fun s : ℝ => 64 * (s * r - 1) ^ 2) (128 * q * r) 1 :=
    ((hs.pow 2).const_mul 64).congr_deriv (by simp [q]; ring)
  have hσd : HasDerivAt (fun s : ℝ => s * y - g 0) y 1 := by
    simpa using ((hasDerivAt_id' (1 : ℝ)).mul_const y).sub_const (g 0)
  have hmd : HasDerivAt (fun s : ℝ => (s * r) ^ 2 - 1) (2 * r ^ 2) 1 :=
    ((((hasDerivAt_id' (1 : ℝ)).mul_const r).pow 2).sub_const 1).congr_deriv (by simp; ring)
  have hc : HasDerivAt (fun s : ℝ => 8 * ((s * y - g 0) * ((s * r) ^ 2 - 1)) ^ 2)
      (16 * (σ * (r ^ 2 - 1)) * (y * (r ^ 2 - 1) + σ * (2 * r ^ 2))) 1 :=
    (((hσd.mul hmd).pow 2).const_mul 8).congr_deriv (by simp [σ, hgx]; ring)
  have hφ : HasDerivAt (fun s : ℝ => bump b (64 * (s * r - 1) ^ 2)) (φ' * (128 * q * r)) 1 := by
    have := ((contDiff_bump b).differentiable (by simp) v).hasDerivAt.comp_of_eq (1 : ℝ) hv
      (by simp [v, q])
    exact this
  have hd := hc.add (hφ.mul (hv.sub hc))
  refine ⟨_, hd.congr_of_eventuallyEq hev, ?_⟩
  have hy' := abs_le.1 hy
  have hr1 : 0 < r + 1 := by linarith
  have hbr : 0 < σ * (y * (r ^ 2 - 1) + σ * (2 * r ^ 2)) := by
    have h3 : |y * (r ^ 2 - 1)| ≤ r * (3 / 4) := by
      rw [abs_mul]
      refine mul_le_mul hy ?_ (abs_nonneg _) (by linarith)
      rw [abs_le]
      constructor <;> nlinarith
    have h4 : |σ| * (y * (r ^ 2 - 1)) ≥ -(|σ| * (r * (3 / 4))) := by
      have := mul_le_mul_of_nonneg_left (abs_le.1 h3).1 (abs_nonneg σ)
      linarith
    have h5 : |σ| * (r * (3 / 4)) < σ ^ 2 * (2 * r ^ 2) := by
      rw [← sq_abs σ]
      have : r * (3 / 4) < |σ| * (2 * r ^ 2) := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left this (show 0 < |σ| by linarith)]
    rcases le_or_gt 0 σ with h | h
    · rw [abs_of_nonneg h] at h4 h5; nlinarith
    · have h6 := mul_le_mul_of_nonneg_left (abs_le.1 h3).2 (neg_nonneg.2 h.le)
      rw [abs_of_neg h] at h5; nlinarith
  have hφ01 : 0 ≤ φ ∧ φ ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have h1 : 0 ≤ φ' * (v - 8 * (σ * (r ^ 2 - 1)) ^ 2) := by
    rcases lt_or_ge v 1 with hv1 | hv1
    · refine mul_nonneg_of_nonpos_of_nonpos (deriv_bump hb).1 ?_
      have hr8 : 7 / 8 ≤ r := by nlinarith
      have h8 : (15 / 8) ^ 2 * (15 / 8) ^ 2 ≤ σ ^ 2 * (r + 1) ^ 2 := by
        rw [← sq_abs σ]; gcongr; linarith
      have := mul_le_mul_of_nonneg_left h8 (sq_nonneg q)
      have e : (σ * (r ^ 2 - 1)) ^ 2 = q ^ 2 * (σ ^ 2 * (r + 1) ^ 2) := by simp [q]; ring
      rw [e]
      nlinarith [sq_nonneg q]
    · rw [show φ' = 0 from (deriv_bump hb).2 (by linarith)]
      simp
  have hq2 : 0 < q ^ 2 := by have : q ≠ 0 := sub_ne_zero.2 hq; positivity
  have hgoal : 0 < q ^ 2 * ((1 - φ) * (16 * (r + 1) * (σ * (y * (r ^ 2 - 1) + σ * (2 * r ^ 2)))) +
      φ * (128 * r) + 128 * r * (φ' * (v - 8 * (σ * (r ^ 2 - 1)) ^ 2))) := by
    refine mul_pos hq2 ?_
    have hr0 : 0 < r := by linarith
    rcases hφ01.2.lt_or_eq with h | h
    · have : 0 < (1 - φ) * (16 * (r + 1) * (σ * (y * (r ^ 2 - 1) + σ * (2 * r ^ 2)))) :=
        mul_pos (sub_pos.2 h) (by positivity)
      have := mul_nonneg hφ01.1 (show (0 : ℝ) ≤ 128 * r by positivity)
      have := mul_nonneg (show (0 : ℝ) ≤ 128 * r by positivity) h1
      linarith
    · rw [h]; nlinarith
  refine hgoal.trans_eq ?_
  simp only [Pi.sub_apply, φ, φ', v, q, σ, hgx, one_mul]
  ring

/-- Off both curves, for `|x| < 3` and outside the radius `1`, the critical points of the shape
lie on the axis. -/
theorem eq_saddle_of_shape (hg : IsSiteGraph g) (hb : b < 1) (hx : |x| < 3)
    (hσ : 1 ≤ 64 * (y - g x) ^ 2) (hq : 1 ≤ 64 * (√(x ^ 2 + y ^ 2) - 1) ^ 2)
    (hr : 1 < √(x ^ 2 + y ^ 2)) (hdx : HasDerivAt (fun ξ => shape g b ξ y) 0 x)
    (hdy : HasDerivAt (fun η => shape g b x η) 0 y) :
    x = 0 ∧ 3 * y ^ 2 - 2 * g 0 * y - 1 = 0 := by
  set σ := y - g x
  set m := x ^ 2 + y ^ 2 - 1
  have hm : 0 < m := by
    have := sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
    simp only [m]; nlinarith
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  have hev : (fun p : ℝ × ℝ => shape g b p.1 p.2) =ᶠ[𝓝 (x, y)]
      fun p => crossCore g p.1 p.2 := by
    have hgc := hg.contDiff.continuous
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y), (1 + b) / 2 < 64 * (p.2 - g p.1) ^ 2 :=
      (continuous_const.mul ((continuous_snd.sub (hgc.comp continuous_fst)).pow 2)
        ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (show _ < 64 * σ ^ 2 by linarith))
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y),
        (1 + b) / 2 < 64 * (√(p.1 ^ 2 + p.2 ^ 2) - 1) ^ 2 :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => 64 * (√(p.1 ^ 2 + p.2 ^ 2) - 1) ^ 2
        ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by show _ < (_ : ℝ); linarith))
    have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y), |p.1| < 5 :=
      continuous_fst.abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [h1, h2, h3] with p a c d
    rw [shape, bump_eq_zero hb a.le, bump_eq_zero hb c.le, farWeight_eq_zero d.le]
    ring
  have hgd : HasDerivAt g (deriv g x) x := (hg.contDiff.differentiable (by simp) x).hasDerivAt
  have ex : HasDerivAt (fun ξ => crossCore g ξ y)
      (16 * (σ * m) * (-deriv g x * m + σ * (2 * x))) x :=
    ((((hgd.const_sub y).mul ((((hasDerivAt_id' x).pow 2).add_const (y ^ 2)).sub_const 1)).pow 2
      ).const_mul 8).congr_deriv (by simp [σ, m]; ring)
  have ey : HasDerivAt (fun η => crossCore g x η) (16 * (σ * m) * (m + 2 * y * σ)) y :=
    (((((hasDerivAt_id' y).sub_const (g x)).mul
      ((((hasDerivAt_id' y).pow 2).const_add (x ^ 2)).sub_const 1)).pow 2).const_mul 8
      ).congr_deriv (by simp [σ, m]; ring)
  have hevx : (fun ξ => shape g b ξ y) =ᶠ[𝓝 x] fun ξ => crossCore g ξ y :=
    ((continuous_id.prodMk continuous_const).tendsto' x (x, y) rfl).eventually hev
  have hevy : (fun η => shape g b x η) =ᶠ[𝓝 y] fun η => crossCore g x η :=
    ((continuous_const.prodMk continuous_id).tendsto' y (x, y) rfl).eventually hev
  have hh : 16 * (σ * m) ≠ 0 := by positivity
  have fx : -deriv g x * m + σ * (2 * x) = 0 :=
    (mul_eq_zero.1 ((ex.congr_of_eventuallyEq hevx).unique hdx)).resolve_left hh
  have fy : m + 2 * y * σ = 0 :=
    (mul_eq_zero.1 ((ey.congr_of_eventuallyEq hevy).unique hdy)).resolve_left hh
  have hxy : x = -(y * deriv g x) := by
    have : σ * (2 * (x + y * deriv g x)) = 0 := by linear_combination fx + deriv g x * fy
    linarith [(mul_eq_zero.1 this).resolve_left hσ0]
  rcases le_or_gt |x| 2 with h | h
  · have hloc : deriv g x = 0 := by
      rcases hg.centre with e | e
      · have : IsLocalMax g x := Eventually.of_forall fun t => by
          rw [hg.inner x h, e]; exact (hg.mem t).2
        exact this.deriv_eq_zero
      · have : IsLocalMin g x := Eventually.of_forall fun t => by
          rw [hg.inner x h, e]; exact (hg.mem t).1
        exact this.deriv_eq_zero
    have hx0 : x = 0 := by rw [hxy, hloc]; simp
    refine ⟨hx0, ?_⟩
    simp only [m, σ, hx0] at fy
    linear_combination fy
  · exfalso
    have hx4 : 4 < x ^ 2 := by nlinarith [sq_abs x]
    have hyx : x * x = -(y * (x * deriv g x)) := by
      nth_rewrite 2 [hxy]
      ring
    have hy : 0 < y := by
      by_contra! hy
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hy (hg.descends x)]
    have := (hg.mem x).2
    simp only [m, σ] at fy
    nlinarith [sq_nonneg (y - 1)]

end HandleCalculus.Site

end
