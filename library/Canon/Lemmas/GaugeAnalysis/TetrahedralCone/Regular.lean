/-
Height and levels are coordinates off the axes.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.Levels

/-!
# Height and levels are coordinates

At a point off the axes a vector tangent to the stratum of the point is zero if it keeps the height
and moves all levels at the same speed.  For if they grow, so does each coordinate that is not zero,
and with them the height, or at a point of height zero the amount by which a level is below zero.

## Main results

* `GaugeAnalysis.TetrahedralCone.eq_zero_of_fderiv`
-/

open Finset Function Filter InstantonWeb InstantonWeb.FlatModel
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis.TetrahedralCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x u w : Coord 4}

theorem hasDerivAt_line {f : Coord 4 → E} (hf : DifferentiableAt ℝ f x) (u : Coord 4) :
    HasDerivAt (fun t : ℝ => f (x + t • u)) (fderiv ℝ f x u) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • u) := by simpa using hf.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- A function that grows at least at the speed `m` along a half-line has at least this slope. -/
theorem le_fderiv_of_le {f : Coord 4 → ℝ} (hf : DifferentiableAt ℝ f x) {m : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → f x + t * m ≤ f (x + t • u)) : m ≤ fderiv ℝ f x u := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0 : ℝ)) (by simp)).1
    (hasDerivAt_line hf u).hasDerivWithinAt
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have := h t ht.le
  rw [slope_def_field, le_div_iff₀ (by linarith)]
  simp only [zero_smul, add_zero]
  linarith

/-- The derivative along the radius of a map which is homogeneous of degree two. -/
theorem fderiv_self_eq {f : Coord 4 → E} (hf : DifferentiableAt ℝ f x)
    (h : ∀ r : ℝ, 0 < r → f (r • x) = r ^ 2 • f x) : fderiv ℝ f x x = (2 : ℝ) • f x := by
  refine (hasDerivAt_line hf x).unique (HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ =>
    (1 + t) ^ 2 • f x) ?_ ?_)
  · have := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).smul_const (f x)
    simpa using this
  · filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t (ht : -1 < t)
    rw [← h _ (by linarith), add_smul, one_smul]

theorem hasFDerivAt_squares (x : Coord 4) (k : Fin 4) : HasFDerivAt (fun v => squares v k)
    ((2 * x k) • (EuclideanSpace.proj k : Coord 4 →L[ℝ] ℝ)) x := by
  exact ((EuclideanSpace.proj k : Coord 4 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2 |>.congr_fderiv
    (by ext; simp)

theorem fderiv_squares (x w : Coord 4) (k : Fin 4) :
    fderiv ℝ (fun v => squares v k) x w = 2 * x k * w k := by
  rw [(hasFDerivAt_squares x k).fderiv]
  simp

theorem single_eq_smul {l : Fin 4} (h : x l ≠ 0) (r : ℝ) :
    (EuclideanSpace.single l r : Coord 4) = (r / x l) • EuclideanSpace.single l (x l) :=
  coord_ext fun k => by
    rcases eq_or_ne k l with rfl | hk
    · simp [h]
    · simp [hk]

/-- Moving a point along an axis. -/
theorem squares_add_single (x : Coord 4) (l : Fin 4) (t : ℝ) :
    squares (x + t • EuclideanSpace.single l (x l)) =
      update (squares x) l ((1 + t) ^ 2 * squares x l) :=
  funext fun k => by
    rcases eq_or_ne k l with rfl | hk
    · simp [squares]
      ring
    · simp [squares, hk]

theorem add_single_mem_offAxes (hx : x ∈ offAxes) (l : Fin 4) {t : ℝ} (ht : -1 < t) :
    x + t • EuclideanSpace.single l (x l) ∈ offAxes := by
  obtain ⟨i, j, hij, hi, hj⟩ := hx
  have h : ∀ k, x k ≠ 0 → (x + t • EuclideanSpace.single l (x l)) k ≠ 0 := fun k hk => by
    rcases eq_or_ne k l with rfl | hkl
    · have : x k + t * x k = (1 + t) * x k := by ring
      simpa [this] using ⟨by linarith, hk⟩
    · simpa [hkl] using hk
  exact ⟨i, j, hij, h i hi, h j hj⟩

/-- Shares grow with each coordinate. -/
theorem fderiv_share_nonneg (hx : x ∈ offAxes) {S : Finset (Fin 4)} (hS : ∀ l ∉ S, x l = 0)
    (l : Fin 4) :
    0 ≤ fderiv ℝ (fun v => share (squares v) S) x (EuclideanSpace.single l (x l)) := by
  refine le_fderiv_of_le ((contDiffAt_share hx S).differentiableAt (by simp)) fun t ht => ?_
  rw [mul_zero, add_zero, share, share, div_le_div_iff₀ (pairSum_squares_pos hx)
    (pairSum_squares_pos (add_single_mem_offAxes hx l (by linarith))), squares_add_single,
    mul_comm, mul_comm (∏ k ∈ S, _)]
  have h1 : squares x l ≤ (1 + t) ^ 2 * squares x l :=
    le_mul_of_one_le_left (squares_nonneg x l) (by nlinarith)
  refine pairSum_mul_prod_le (squares_nonneg x) S (fun k => ?_) fun k hk => ?_
  · rcases eq_or_ne k l with rfl | hkl
    · simpa using h1
    · simp [hkl]
  · rcases eq_or_ne k l with rfl | hkl
    · simp [squares, hS k hk]
    · simp [hkl]

variable {a : Fin 4 → ℝ} {o : Fin 4}

theorem rest_update (a : Fin 4 → ℝ) (o : Fin 4) (y : ℝ) : rest (update a o y) o = rest a o := by
  rw [rest, rest, sum_update_of_mem (mem_univ o), ← erase_eq, update_self,
    ← sum_erase_eq_sub (mem_univ o)]
  ring

theorem sum_eq_rest_add (a : Fin 4 → ℝ) (o : Fin 4) : ∑ l, a l = rest a o + a o := by
  rw [rest]
  ring

/-- Where the other numbers are small, shares do not depend on the large one. -/
theorem fderiv_share_eq_zero (hx : x ∈ offAxes) (ho : near (squares x) o ≠ 0)
    {S : Finset (Fin 4)} (hS : o ∈ S) :
    fderiv ℝ (fun v => share (squares v) S) x (EuclideanSpace.single o (x o)) = 0 := by
  obtain ⟨h0, h1⟩ := rest_lt_of_near (squares_nonneg x) ho
  refine (hasDerivAt_line ((contDiffAt_share hx S).differentiableAt (by simp)) _).unique
    ((hasDerivAt_const (0 : ℝ) (share (squares x) S)).congr_of_eventuallyEq ?_)
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, 70 * rest (squares x) o <
      rest (squares x) o + (1 + t) ^ 2 * squares x o := by
    have hc : Continuous fun t : ℝ => rest (squares x) o + (1 + t) ^ 2 * squares x o := by
      fun_prop
    exact continuousAt_const.eventually_lt hc.continuousAt (by
      rw [add_zero, one_pow, one_mul, ← sum_eq_rest_add]
      exact h1)
  filter_upwards [h2] with t ht
  have e := squares_add_single x o t
  have hr := e ▸ rest_update (squares x) o ((1 + t) ^ 2 * squares x o)
  have hu := e ▸ update_self o ((1 + t) ^ 2 * squares x o) (squares x)
  rw [share_eq_of_small (squares_nonneg _) (hr.symm ▸ h0) (by
    rw [sum_eq_rest_add _ o, hr, hu]
    exact ht.le) hS, share_eq_of_small (squares_nonneg x) h0 h1.le hS, hr, e]
  congr 1
  exact prod_congr rfl fun l hl => update_of_ne (ne_of_mem_erase hl) _ _

/-- Where the other numbers are small, the changed level grows with the large one. -/
theorem sub_le_coef_sub (ha : ∀ k, 0 ≤ a k) (ho : near a o ≠ 0) {y : ℝ} (hy : a o ≤ y) :
    y - a o ≤ coef (update a o y) o - coef a o := by
  obtain ⟨h0, h1⟩ := rest_lt_of_near ha ho
  set b := update a o y with hb
  have hbr : rest b o = rest a o := rest_update a o y
  have hbo : b o = y := update_self ..
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    rcases eq_or_ne k o with rfl | hk
    · exact hbo ▸ (ha k).trans hy
    · simpa [hb, hk] using ha k
  have hs : ∑ l, a l ≤ ∑ l, b l := by
    rw [sum_eq_rest_add a o, sum_eq_rest_add b o, hbr, hbo]
    linarith
  have hao : 0 < a o := by
    rw [sum_eq_rest_add a o] at h1
    linarith
  have hb1 : 70 * rest b o ≤ ∑ l, b l := hbr ▸ h1.le.trans hs
  have hn : near a o ≤ near b o := by
    rw [near, near, hbr]
    exact ramp_monotone (div_le_div_of_nonneg_right hs (by positivity))
  have hn1 : near b o ≤ 1 := ramp_le_one _
  -- the sum of the other levels stays
  have hr : (∑ l ∈ univ.erase o, level b l) / rest b o =
      (∑ l ∈ univ.erase o, level a l) / rest a o := by
    rw [sum_level_eq hb0 (hbr ▸ h0) hb1, sum_level_eq ha h0 h1.le, hbr, hb, update_idem]
  have hr1 := le_sum_level ha h0 h1.le
  set r := (∑ l ∈ univ.erase o, level a l) / rest a o
  -- the level itself grows
  have hp : ∏ l ∈ univ.erase o, b l = ∏ l ∈ univ.erase o, a l :=
    prod_congr rfl fun l hl => update_of_ne (ne_of_mem_erase hl) _ _
  have hp0 : 0 ≤ ∏ l ∈ univ.erase o, a l := prod_nonneg fun l _ => ha l
  have hl : y - a o ≤ level b o - level a o := by
    have h2 : share b (univ.erase o) ≤ share a (univ.erase o) := by
      rw [share, share, pairSum_eq_of_small hb0 hb1, pairSum_eq_of_small ha h1.le, hp]
      change _ / (b o * rest b o) ≤ _ / (a o * rest a o)
      rw [hbr, hbo]
      exact div_le_div_of_nonneg_left hp0 (by positivity) (by gcongr)
    rw [level, level, hbo]
    linarith
  have hla : level a o ≤ a o := sub_le_self _ (div_nonneg hp0
    (by rw [pairSum_eq_of_small ha h1.le]; exact mul_nonneg hao.le h0.le))
  rw [coef, coef, hr, hbo]
  have h3 : a o ≤ 3 / 2 * a o * r := by nlinarith
  have h4 : y - a o ≤ 3 / 2 * y * r - 3 / 2 * a o * r := by nlinarith
  have h5 := mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 (hla.trans h3))
  have h6 := mul_le_mul_of_nonneg_left hl (sub_nonneg.2 hn1)
  have h7 := mul_le_mul_of_nonneg_left h4 (near_nonneg b o)
  linarith

theorem fderiv_coef_pos (hx : x ∈ offAxes) (ho : near (squares x) o ≠ 0) :
    0 < fderiv ℝ (fun v => coef (squares v) o) x (EuclideanSpace.single o (x o)) := by
  obtain ⟨h0, h1⟩ := rest_lt_of_near (squares_nonneg x) ho
  have hxo : 0 < squares x o := by
    rw [sum_eq_rest_add _ o] at h1
    linarith
  refine hxo.trans_le (le_fderiv_of_le ((contDiffAt_coef hx o).differentiableAt (by simp))
    fun t ht => ?_)
  have h2 : squares x o ≤ (1 + t) ^ 2 * squares x o :=
    le_mul_of_one_le_left hxo.le (by nlinarith)
  have h3 := sub_le_coef_sub (squares_nonneg x) ho h2
  rw [squares_add_single]
  nlinarith

theorem height_sq (hx : x ∈ offAxes) : height x ^ 2 = share (squares x) univ := by
  rw [height, div_pow, Real.sq_sqrt (pairSum_squares_pos hx).le, share, ← prod_pow]
  rfl

/-- At most one level is changed. -/
theorem near_eq_zero (ha : ∀ k, 0 ≤ a k) (ho : near a o ≠ 0) {k : Fin 4} (hk : k ≠ o) :
    near a k = 0 := by
  by_contra h
  obtain ⟨h0, h1⟩ := rest_lt_of_near ha ho
  obtain ⟨h2, h3⟩ := rest_lt_of_near ha h
  have := le_rest ha hk
  have := le_rest ha hk.symm
  rw [sum_eq_rest_add a o] at h1
  rw [sum_eq_rest_add a k] at h3
  linarith

/-- A level that is not changed at a point has the derivative of the level there. -/
theorem fderiv_coef_eq (hx : x ∈ offAxes) {k : Fin 4} (hk : near (squares x) k = 0) :
    fderiv ℝ (fun v => coef (squares v) k) x = fderiv ℝ (fun v => level (squares v) k) x := by
  have hl := ((contDiffAt_level hx k).differentiableAt (by simp)).hasFDerivAt
  have hn : HasFDerivAt (fun v => near (squares v) k) (0 : Coord 4 →L[ℝ] ℝ) x := by
    rw [← IsLocalMin.fderiv_eq_zero (f := fun v => near (squares v) k) (a := x)
      (.of_forall fun v => by simpa only [hk] using near_nonneg (squares v) k)]
    exact ((contDiffAt_near hx k).differentiableAt (by simp)).hasFDerivAt
  have hg := ((((contDiffAt_const (c := (3 / 2 : ℝ))).mul (contDiffAt_squares x k)).mul
    ((ContDiffAt.sum (s := univ.erase k) fun l _ => contDiffAt_level hx l).div
      (contDiffAt_rest x k) (rest_squares_pos hx k).ne')).sub
        (contDiffAt_level hx k)).differentiableAt (by simp) |>.hasFDerivAt
  exact ((hl.add (hn.mul hg)).congr_fderiv (by simp [hk])).fderiv

/-- The derivative of a level along a vector that keeps the height. -/
theorem fderiv_level (hx : x ∈ offAxes) {k : Fin 4} (hk : x k ≠ 0)
    (hh : fderiv ℝ height x w = 0) : fderiv ℝ (fun v => level (squares v) k) x w =
      2 * x k * w k * (1 + share (squares x) (univ.erase k) / squares x k) := by
  have h1 := (contDiffAt_share hx (univ.erase k)).differentiableAt (by simp) |>.hasFDerivAt
  have h2 := ((contDiffAt_height hx).differentiableAt (by simp)).hasFDerivAt.pow 2
  have h3 := (h1.mul (hasFDerivAt_squares x k)).congr_of_eventuallyEq (f₁ := fun v => height v ^ 2)
    (by
      filter_upwards [isOpen_offAxes.mem_nhds hx] with v hv
      rw [height_sq hv]
      simp only [Pi.mul_apply, share, div_mul_eq_mul_div, prod_erase_mul _ _ (mem_univ k)])
  have h4 := DFunLike.congr_fun (h2.unique h3) w
  have hk2 : squares x k ≠ 0 := pow_ne_zero 2 hk
  have h5 : fderiv ℝ (fun v => level (squares v) k) x = fderiv ℝ (fun v => squares v k) x -
      fderiv ℝ (fun v => share (squares v) (univ.erase k)) x :=
    fderiv_fun_sub (hasFDerivAt_squares x k).differentiableAt h1.differentiableAt
  rw [h5, sub_apply, fderiv_squares]
  simp [hh] at h4
  field_simp
  linarith

/-- **Height and levels are coordinates.**  A vector that is tangent to the stratum of a point off
the axes is zero if it keeps the height and all differences of levels. -/
theorem eq_zero_of_fderiv (hx : x ∈ offAxes) (hz : ∀ k, x k = 0 → w k = 0)
    (hh : fderiv ℝ height x w = 0) {c : ℝ}
    (hc : ∀ k, fderiv ℝ (fun v => coef (squares v) k) x w = c) : w = 0 := by
  have hs : ∀ k, 0 ≤ share (squares x) (univ.erase k) / squares x k := fun k =>
    div_nonneg (share_nonneg (squares_nonneg x) _) (squares_nonneg x k)
  have hlevel : ∀ k, near (squares x) k = 0 →
      fderiv ℝ (fun v => level (squares v) k) x w = c := fun k hk => by
    rw [← fderiv_coef_eq hx hk, hc]
  have hw : ∀ k, near (squares x) k = 0 → x k ≠ 0 →
      2 * x k * w k * (1 + share (squares x) (univ.erase k) / squares x k) = c :=
    fun k hk hk0 => (fderiv_level hx hk0 hh).symm.trans (hlevel k hk)
  have hsum : w = ∑ l, EuclideanSpace.single l (w l) := by
    ext k
    simp [Finset.sum_apply]
  have hsumx : x = ∑ l, EuclideanSpace.single l (x l) := by
    ext k
    simp [Finset.sum_apply]
  -- the shares move at a speed which is a positive multiple of the common speed of the levels
  have key : ∀ S : Finset (Fin 4), (∀ l ∉ S, x l = 0) → ∃ θ, 0 ≤ θ ∧
      fderiv ℝ (fun v => share (squares v) S) x w = c * θ ∧
      (θ = 0 → fderiv ℝ (fun v => share (squares v) S) x x = 0) := by
    intro S hS
    set D := fderiv ℝ (fun v => share (squares v) S) x
    have h1 : ∀ l, ∃ θ, 0 ≤ θ ∧ D (EuclideanSpace.single l (w l)) = c * θ ∧
        (θ = 0 → D (EuclideanSpace.single l (x l)) = 0) := by
      intro l
      rcases eq_or_ne (x l) 0 with h0 | h0
      · have e0 : (EuclideanSpace.single l 0 : Coord 4) = 0 := coord_ext fun k => by simp
        exact ⟨0, le_rfl, by rw [hz l h0, e0, map_zero, mul_zero], fun _ => by
          rw [h0, e0, map_zero]⟩
      have e := single_eq_smul h0 (w l)
      by_cases hl : near (squares x) l = 0
      · have hp := fderiv_share_nonneg hx hS l
        have h2 : 0 < 2 * squares x l * (1 + share (squares x) (univ.erase l) / squares x l) :=
          mul_pos (mul_pos two_pos (sq_pos_of_ne_zero h0)) (by linarith [hs l])
        refine ⟨D (EuclideanSpace.single l (x l)) /
          (2 * squares x l * (1 + share (squares x) (univ.erase l) / squares x l)),
          div_nonneg hp h2.le, ?_, fun h => (div_eq_zero_iff.1 h).resolve_right h2.ne'⟩
        rw [e, map_smul, smul_eq_mul, ← hw l hl h0, mul_div_assoc', eq_div_iff h2.ne', squares]
        field_simp
      · have h2 := fderiv_share_eq_zero hx hl (S := S) (by_contra fun h => h0 (hS l h))
        exact ⟨0, le_rfl, by rw [e, map_smul, h2, smul_zero, mul_zero], fun _ => h2⟩
    choose θ h0 h1 h2 using h1
    refine ⟨∑ l, θ l, sum_nonneg fun l _ => h0 l, ?_, fun h => ?_⟩
    · conv_lhs => rw [hsum, map_sum]
      rw [mul_sum]
      exact sum_congr rfl fun l _ => h1 l
    · rw [sum_eq_zero_iff_of_nonneg fun l _ => h0 l] at h
      conv_lhs => rw [hsumx, map_sum]
      exact sum_eq_zero fun l _ => h2 l (h l (mem_univ l))
  -- so the levels do not move
  have hc0 : c = 0 := by
    by_cases hx0 : ∃ m, x m = 0
    · obtain ⟨m, hm⟩ := hx0
      obtain ⟨θ, h0, h1, -⟩ := key (univ.erase m) fun l hl => by
        rw [mem_erase, not_and_or, not_not] at hl
        exact (hl.resolve_right (by simp)) ▸ hm
      have hn : near (squares x) m = 0 := by
        by_contra h
        obtain ⟨h0, h1⟩ := rest_lt_of_near (squares_nonneg x) h
        rw [sum_eq_rest_add _ m, squares, hm] at h1
        linarith
      have h2 := hlevel m hn
      have h3 : fderiv ℝ (fun v => level (squares v) m) x =
          fderiv ℝ (fun v => squares v m) x -
            fderiv ℝ (fun v => share (squares v) (univ.erase m)) x :=
        fderiv_fun_sub (hasFDerivAt_squares x m).differentiableAt
          ((contDiffAt_share hx _).differentiableAt (by simp))
      rw [h3, sub_apply, fderiv_squares, hm, h1] at h2
      nlinarith
    · push Not at hx0
      obtain ⟨θ, h0, h1, h2⟩ := key univ fun l hl => absurd (mem_univ l) hl
      have hd := ((contDiffAt_height hx).differentiableAt (by simp))
      have h3 : fderiv ℝ (fun v => share (squares v) univ) x =
          (2 * height x) • fderiv ℝ height x := by
        refine HasFDerivAt.fderiv ((hd.hasFDerivAt.pow 2).congr_fderiv (by simp)
          |>.congr_of_eventuallyEq ?_)
        filter_upwards [isOpen_offAxes.mem_nhds hx] with v hv using (height_sq hv).symm
      have h4 : height x ≠ 0 := div_ne_zero (prod_ne_zero_iff.2 fun l _ => hx0 l)
        (Real.sqrt_pos.2 (pairSum_squares_pos hx)).ne'
      rw [h3] at h1 h2
      simp only [smul_apply, hh, smul_zero] at h1
      refine (mul_eq_zero.1 h1.symm).resolve_right fun h => ?_
      have h5 := h2 h
      rw [smul_apply, fderiv_self_eq hd fun r hr => height_smul hr x] at h5
      simp [h4] at h5
  subst hc0
  have hw0 : ∀ k, near (squares x) k = 0 → w k = 0 := fun k hk => by
    by_cases h0 : x k = 0
    · exact hz k h0
    · have := hs k
      have h1 := hw k hk h0
      simpa [h0, (by linarith : 1 + share (squares x) (univ.erase k) / squares x k ≠ 0)] using h1
  by_cases ho : ∃ o, near (squares x) o ≠ 0
  · obtain ⟨o, ho⟩ := ho
    have e : w = EuclideanSpace.single o (w o) := by
      ext k
      rcases eq_or_ne k o with rfl | hk
      · simp
      · simp [hk, hw0 k (near_eq_zero (squares_nonneg x) ho hk)]
    by_cases h0 : x o = 0
    · rw [e, hz o h0]
      simp
    have e1 := e.trans (single_eq_smul h0 (w o))
    have h1 := hc o
    rw [e1, map_smul, smul_eq_mul] at h1
    rw [e1, (mul_eq_zero.1 h1).resolve_right (fderiv_coef_pos hx ho).ne', zero_smul]
  · push Not at ho
    exact coord_ext fun k => hw0 k (ho k)

end GaugeAnalysis.TetrahedralCone
