/-
A small circle about a close neighbour commutes with its conjugates.
-/
import Canon.Lemmas.LinkHomotopy.Relation.Commute
import Mathlib.Analysis.Complex.Convex

/-!
# The meridian of a close neighbour

The class in which the second of two close points goes once round the first is the class in which
the first goes along a small lasso round the second.  Every loop of the second point is homotopic
to the horizontal part of a zigzag.  So the class of the circle commutes with all its conjugates.

## Main results

* `LinkHomotopy.Relation.commute_circle`: the relation for two close points.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres)

noncomputable section

namespace LinkHomotopy.Relation

variable {n : ℕ} {p : Fin n ↪ openDisc} {j k : Fin n}

/-- A number of turns matched to the timing of a lasso. -/
def lassoTurn : Path (0 : ℝ) 1 :=
  ((Path.refl (0 : ℝ)).trans
    ((Path.segment (0 : ℝ) (1 / 4)).trans
      ((Path.segment (1 / 4 : ℝ) (5 / 8)).trans (Path.segment (5 / 8 : ℝ) 1)))).trans
    (Path.refl (1 : ℝ))

/-- Half planes for the three arcs. -/
theorem cos_add_two_sin_pos {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 3 * Real.pi / 4) :
    0 < Real.cos φ + 2 * Real.sin φ := by
  have hπ := Real.pi_pos
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hc : -(Real.sqrt 2 / 2) ≤ Real.cos φ := by
    have h2 := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith : 3 * Real.pi / 4 ≤ Real.pi) h1
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four] at h2
    exact h2
  obtain ⟨s1, s2, s3⟩ := sqrt_two_bounds
  nlinarith [Real.sin_sq_add_cos_sq φ]

/-- The small lasso around `0` is homotopic to one full turn. -/
theorem lassoA_homotopicIn_circle {C : Path (-1 : ℂ) (-1)}
    (hC : ∀ t : I, C t = -(Circle.exp (2 * Real.pi * clamp (3 * (t : ℝ) - 1)) : ℂ)) :
    (lassoA (1 / 10)).HomotopicIn (Metric.ball 0 4 \ {0}) C := by
  obtain ⟨s1, s2, s3⟩ := sqrt_two_bounds
  have hnz : ∀ x : ℝ, -(Circle.exp x : ℂ) ∈ Metric.ball (0 : ℂ) 4 \ {0} := fun x =>
    ⟨by simp, by simp⟩
  let M : Path (-1 : ℂ) (-1) :=
    { toFun := fun t => -(Circle.exp (2 * Real.pi * lassoTurn t) : ℂ)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hMC : M.HomotopicIn (Metric.ball 0 4 \ {0}) C := by
    refine Path.HomotopicIn.of_homotopy
      { toFun := fun z => -(Circle.exp (2 * Real.pi *
          ((1 - (z.1 : ℝ)) * lassoTurn z.2 + z.1 * clamp (3 * (z.2 : ℝ) - 1))) : ℂ)
        continuous_toFun := by fun_prop
        map_zero_left := fun t => by simp [M]
        map_one_left := fun t => by simp [hC]
        prop' := fun u t ht => by
          rcases ht with rfl | rfl
          · simp [clamp_of_le_zero (show (-1 : ℝ) ≤ 0 by norm_num)]
          · simp [clamp_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num)] } fun z => hnz _
  refine Path.HomotopicIn.trans (Path.HomotopicIn.of_segment fun t w hw => ?_) hMC
  have hA := lassoA_mem (show (0 : ℝ) < 1 / 10 by norm_num) (by norm_num) t
  refine ⟨(convex_ball (0 : ℂ) 4).segment_subset
    (mem_ball_zero_iff.2 (by linarith [(near_of_mem_closedBall hA.1).1])) (hnz _).1 hw, ?_⟩
  set f := lassoFactor (1 / 10) t with hf
  have hf0 : 0 < f := lt_of_lt_of_le (by norm_num)
    (lassoFactor_mem (show (1 / 10 : ℝ) ≤ 1 by norm_num) t).1
  -- a half plane that holds the lasso's direction and the turn
  obtain ⟨α, β, hT, hM⟩ : ∃ α β : ℝ,
      α * (triangleLoop lowPoint rightPoint t).re + β * (triangleLoop lowPoint rightPoint t).im
        < 0 ∧
      -(α * Real.cos (2 * Real.pi * lassoTurn t)) -
        β * Real.sin (2 * Real.pi * lassoTurn t) < 0 := by
    simp only [triangleLoop, poly, lassoTurn, Path.trans_apply]
    split_ifs with h1 h2 h3 h4
    · exact ⟨1, 0, by simp, by simp⟩
    all_goals
      simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Path.refl_apply, smul_eq_mul]
    · refine ⟨1, 2, ?_⟩
      generalize hx : 2 * (2 * (2 * (t : ℝ)) - 1) = x
      have x0 : 0 ≤ x := by linarith
      have x1 : x ≤ 1 := by linarith
      have h := cos_add_two_sin_pos (φ := 2 * Real.pi * ((1 - x) * 0 + x * (1 / 4)))
        (by positivity) (by nlinarith [Real.pi_pos])
      constructor
      · simp [lowPoint]; nlinarith
      · linarith
    · refine ⟨-2, 1, ?_⟩
      generalize hx : 2 * (2 * (2 * (2 * (t : ℝ)) - 1) - 1) = x
      have x0 : 0 ≤ x := by linarith
      have x1 : x ≤ 1 := by linarith
      have h := cos_add_two_sin_pos (φ := 2 * Real.pi * ((1 - x) * 0 + x * (3 / 8)))
        (by positivity) (by nlinarith [Real.pi_pos])
      constructor
      · simp [lowPoint, rightPoint]; nlinarith
      · rw [show 2 * Real.pi * ((1 - x) * (1 / 4) + x * (5 / 8)) =
          2 * Real.pi * ((1 - x) * 0 + x * (3 / 8)) + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        linarith
    · refine ⟨1, -2, ?_⟩
      generalize hx : 2 * (2 * (2 * (2 * (t : ℝ)) - 1) - 1) - 1 = x
      have x0 : 0 ≤ x := by linarith
      have x1 : x ≤ 1 := by linarith
      have h := cos_add_two_sin_pos (φ := 2 * Real.pi * ((1 - x) * (3 / 8)))
        (mul_nonneg (by positivity) (by nlinarith)) (by nlinarith [Real.pi_pos])
      constructor
      · simp [rightPoint]; nlinarith
      · rw [show 2 * Real.pi * ((1 - x) * (5 / 8) + x * 1) =
          2 * Real.pi - 2 * Real.pi * ((1 - x) * (3 / 8)) by ring,
          Real.cos_two_pi_sub, Real.sin_two_pi_sub]
        linarith
    · exact ⟨1, 0, by simp, by simp⟩
  rintro (rfl : w = 0)
  have hA' : lassoA (1 / 10) t = f • triangleLoop lowPoint rightPoint t := by
    simp [lassoA, lasso_apply, hf]
  rw [hA', show M t = -(Circle.exp (2 * Real.pi * lassoTurn t) : ℂ) from rfl] at hw
  obtain ⟨s, ⟨h0, h1⟩, hre, him⟩ := exists_of_mem_segment hw
  simp only [Complex.zero_re, Complex.zero_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.neg_re, Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at hre him
  have key : (1 - s) * (f * (α * (triangleLoop lowPoint rightPoint t).re +
      β * (triangleLoop lowPoint rightPoint t).im)) +
      s * (-(α * Real.cos (2 * Real.pi * lassoTurn t)) -
        β * Real.sin (2 * Real.pi * lassoTurn t)) = 0 := by
    linear_combination (-α) * hre + (-β) * him
  rcases eq_or_lt_of_le h0 with rfl | h0
  · linarith [mul_neg_of_pos_of_neg hf0 hT]
  · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) (mul_neg_of_pos_of_neg hf0 hT).le,
      mul_neg_of_pos_of_neg h0 hM]

/-- Interchanging the moving point: both points move round with the same difference. -/
theorem loopLeft_class_eq (hc : IsClosePair p j k) {l : Path (-1 : ℂ) (-1)}
    (hl : ∀ t, l t ∈ Metric.ball (0 : ℂ) 3 \ {0}) {m : Path (0 : ℂ) 0}
    (hlm : ∀ t, m t = -1 - l t) (h : ∀ t, loopLeft p j k l t ∈ otherFree p j)
    (h' : ∀ t, loopRight p j k m t ∈ otherFree p k) :
    loopConfigClass j (loopLeft p j k l) h = loopConfigClass k (loopRight p j k m) h' := by
  have hne := hc.ne
  -- the two moving points at the stage `u`
  let B : I → I → ℂ := fun u t => (u : ℝ) • (-1 - l t)
  let x : I → Fin n → C(I, ℂ) := fun u i =>
    if i = k then ⟨fun t => chart p j k (B u t), continuous_chart.comp (by fun_prop)⟩
    else if i = j then ⟨fun t => chart p j k (B u t + l t), continuous_chart.comp (by fun_prop)⟩
    else ContinuousMap.const I (centres p i)
  have xk : ∀ u t, x u k t = chart p j k (B u t) := fun u t => by simp [x]
  have xj : ∀ u t, x u j t = chart p j k (B u t + l t) := fun u t => by simp [x, hne]
  have xo : ∀ u i, i ≠ j → i ≠ k → ∀ t, x u i t = centres p i := fun u i hj hk t => by
    simp [x, hj, hk]
  have hB : ∀ u t, ‖B u t‖ < 4 ∧ ‖B u t + l t‖ < 4 := fun u t => by
    have hn : ‖l t‖ < 3 := mem_ball_zero_iff.1 (hl t).1
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have h1 : ‖(-1 : ℂ) - l t‖ < 4 := (norm_sub_le _ _).trans_lt (by simp; linarith)
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hu0]
      nlinarith [norm_nonneg ((-1 : ℂ) - l t)]
    · rw [show B u t + l t = (u : ℝ) • (-1 : ℂ) + (1 - (u : ℝ)) • l t by
        simp [B, smul_sub, sub_smul]; abel]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hu0, Real.norm_of_nonneg (sub_nonneg.2 hu1)]
      simp
      nlinarith [norm_nonneg (l t)]
  have hend : ∀ u i, (t : I) → t = 0 ∨ t = 1 → x u i t = centres p i := by
    intro u i t ht
    have hlt : l t = -1 := by rcases ht with rfl | rfl <;> simp
    rcases eq_or_ne i k with rfl | hk
    · rw [xk]; simp [B, hlt, chart_zero]
    rcases eq_or_ne i j with rfl | hj
    · rw [xj]; simp [B, hlt, chart_neg_one]
    · exact xo u i hj hk t
  let C : I → Config (centres p) := fun u => Config.ofPlanar (x u)
    (fun i => hend u i 0 (Or.inl rfl)) (fun i => hend u i 1 (Or.inr rfl))
    (fun i t => by
      rcases eq_or_ne i k with rfl | hk
      · rw [xk]; exact mem_closedBall_zero_iff.2 (hc.chart_mem _ (hB u t).1).le
      rcases eq_or_ne i j with rfl | hj
      · rw [xj]; exact mem_closedBall_zero_iff.2 (hc.chart_mem _ (hB u t).2).le
      · rw [xo u i hj hk]; exact Metric.ball_subset_closedBall (centres_mem_ball p i))
    (fun a b hab t => by
      have hjk : x u j t ≠ x u k t := by
        rw [xj, xk]
        exact fun e => (hl t).2 (by simpa using chart_injective hne e)
      have hko : ∀ i, i ≠ j → i ≠ k → x u i t ≠ x u k t ∧ x u i t ≠ x u j t := fun i hj hk => by
        rw [xo u i hj hk, xk, xj]
        exact ⟨(hc.chart_ne _ (hB u t).1 i hj hk).symm, (hc.chart_ne _ (hB u t).2 i hj hk).symm⟩
      rcases eq_or_ne a k with rfl | hak
      · rcases eq_or_ne b j with rfl | hbj
        · exact hjk.symm
        · exact (hko b hbj hab.symm).1.symm
      rcases eq_or_ne a j with rfl | haj
      · rcases eq_or_ne b k with rfl | hbk
        · exact hjk
        · exact (hko b hab.symm hbk).2.symm
      rcases eq_or_ne b k with rfl | hbk
      · exact (hko a haj hak).1
      rcases eq_or_ne b j with rfl | hbj
      · exact (hko a haj hak).2
      · rw [xo u a haj hak, xo u b hbj hbk]
        exact (centres_injective p).ne hab)
  have e0 : loopConfig j (loopLeft p j k l) h = C 0 := Config.ext fun i t => by
    refine Eq.trans ?_ (show ((x 0 i t, (t : ℝ)) : ℂ × ℝ) = (C 0).path i t from rfl)
    rcases eq_or_ne i j with rfl | hj
    · rw [loopConfig_path_self, xj]
      simp [loopLeft, B]
    rw [loopConfig_path_of_ne _ _ hj]
    rcases eq_or_ne i k with rfl | hk
    · rw [xk]; simp [B, chart_zero]
    · rw [xo 0 i hj hk]
  have e1 : loopConfig k (loopRight p j k m) h' = C 1 := Config.ext fun i t => by
    refine Eq.trans ?_ (show ((x 1 i t, (t : ℝ)) : ℂ × ℝ) = (C 1).path i t from rfl)
    rcases eq_or_ne i k with rfl | hk
    · rw [loopConfig_path_self, xk]
      simp [loopRight, B, hlm]
    rw [loopConfig_path_of_ne _ _ hk]
    rcases eq_or_ne i j with rfl | hj
    · rw [xj]; simp [B, chart_neg_one]
    · rw [xo 1 i hj hk]
  rw [loopConfigClass, loopConfigClass, e0, e1, ConfigClass.mk_eq_mk_iff]
  refine Config.homotopic_of_family C fun i => ?_
  show Continuous fun z : I × I => (x z.1 i z.2, (z.2 : ℝ))
  refine Continuous.prodMk ?_ (by fun_prop)
  have hBc : Continuous fun z : I × I => B z.1 z.2 := by fun_prop
  rcases eq_or_ne i k with rfl | hk
  · simp only [xk]; exact continuous_chart.comp hBc
  rcases eq_or_ne i j with rfl | hj
  · simp only [xj]; exact continuous_chart.comp (by fun_prop)
  · simp only [xo _ i hj hk]; exact continuous_const

/-- The push from `-1` out to the circle through `i`. -/
def pushOut (z : ℂ) : ℂ :=
  -1 + max 1 (Real.sqrt 2 / ‖z + 1‖) • (z + 1)

/-- The push moves a point along its ray, out of the disc about `-1`. -/
theorem pushOut_spec {z : ℂ} (hz : z ≠ -1) :
    13 / 10 ≤ ‖pushOut z + 1‖ ∧
      (Real.sqrt 2 ≤ ‖z + 1‖ → pushOut z = z) ∧
      (‖z + 1‖ < Real.sqrt 2 → ∀ w ∈ segment ℝ z (pushOut z), ‖w‖ < 3 ∧ w ≠ -1) := by
  obtain ⟨s1, s2, -⟩ := sqrt_two_bounds
  have hr : 0 < ‖z + 1‖ := norm_pos_iff.2 fun e => hz (eq_neg_of_add_eq_zero_left e)
  have hp : pushOut z + 1 = max 1 (Real.sqrt 2 / ‖z + 1‖) • (z + 1) := by simp [pushOut]
  refine ⟨?_, fun h => ?_, fun h w hw => ?_⟩
  · rw [hp, norm_smul, Real.norm_of_nonneg (le_max_of_le_left zero_le_one)]
    have := mul_le_mul_of_nonneg_right (le_max_right 1 (Real.sqrt 2 / ‖z + 1‖)) hr.le
    rw [div_mul_cancel₀ _ hr.ne'] at this
    linarith
  · simp [pushOut, max_eq_left ((div_le_one hr).2 h)]
  · have hmax : max 1 (Real.sqrt 2 / ‖z + 1‖) = Real.sqrt 2 / ‖z + 1‖ :=
      max_eq_right ((one_le_div hr).2 h.le)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
    have e : a • z + b • pushOut z + 1 = (a + b * (Real.sqrt 2 / ‖z + 1‖)) • (z + 1) := by
      rw [pushOut, hmax]
      simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
      have : ((a : ℂ) + (b : ℂ)) = 1 := by exact_mod_cast hab
      linear_combination (-1 : ℂ) * this
    have h1 : 1 ≤ Real.sqrt 2 / ‖z + 1‖ := (one_le_div hr).2 h.le
    have hc : 1 ≤ a + b * (Real.sqrt 2 / ‖z + 1‖) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hb]
    have hn : ‖a • z + b • pushOut z + 1‖ = (a + b * (Real.sqrt 2 / ‖z + 1‖)) * ‖z + 1‖ := by
      rw [e, norm_smul, Real.norm_of_nonneg (by linarith)]
    have h4 : (a + b * (Real.sqrt 2 / ‖z + 1‖)) * ‖z + 1‖ ≤ Real.sqrt 2 := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hr.ne']
      calc a * ‖z + 1‖ + b * Real.sqrt 2 ≤ a * Real.sqrt 2 + b * Real.sqrt 2 := by gcongr
        _ = Real.sqrt 2 := by rw [← add_mul, hab, one_mul]
    refine ⟨?_, fun he => ?_⟩
    · have h5 := norm_sub_le (a • z + b • pushOut z + 1) (1 : ℂ)
      rw [add_sub_cancel_right, norm_one, hn] at h5
      linarith
    · rw [he] at hn
      simp at hn
      rcases hn with hn | hn
      · linarith
      · exact hr.ne' (by simp [hn])

/-- Every loop of the `k`-th point is homotopic to the horizontal part of a zigzag. -/
theorem exists_modelLoop (hc : IsClosePair p j k) {π : Path (centres p k) (centres p k)}
    (hπ : ∀ t, π t ∈ otherFree p k) :
    ∃ γ, IsModelLoop p j k γ ∧ (loopRight p j k (foldLoop γ)).HomotopicIn (otherFree p k) π := by
  have hne := hc.ne
  obtain ⟨g, -, -, hg, π', hπ', hhom⟩ := exists_smooth_loop
    ((Set.toFinite ({k}ᶜ : Set (Fin n))).image (centres p))
    (mem_ball_zero_iff.1 (centres_mem_ball p k)) π hπ
  -- the loop in the chart
  let inv : ℂ → ℂ := fun z => (z - centres p k) / (centres p k - centres p j)
  have hinv : ∀ z, chart p j k (inv z) = z := fun z => by
    simp only [chart, inv]
    rw [div_mul_cancel₀ _ (sub_ne_zero_of_ne hne)]
    ring
  have hinvc : Continuous inv := by fun_prop
  let w : Path (0 : ℂ) 0 :=
    (π'.map hinvc).cast (by simp [inv]) (by simp [inv])
  let K : Set ℂ := Metric.ball 0 3 ∩ {z | 0 ≤ z.re}
  let D : Set ℂ := {z | ‖chart p j k z‖ < 1 ∧ (∀ i, i ≠ j → i ≠ k → chart p j k z ≠ centres p i) ∧
    z ≠ -1}
  have hKD : K ⊆ D := fun z hz => by
    have h4 : ‖z‖ < 4 := by linarith [mem_ball_zero_iff.1 hz.1]
    refine ⟨hc.chart_mem z h4, hc.chart_ne z h4, ?_⟩
    rintro rfl
    have := hz.2
    norm_num at this
  have hw : ∀ t, w t ∈ D := fun t => by
    have hwt : chart p j k (w t) = π' t := hinv _
    refine ⟨?_, fun i hij hik e => ?_, fun e => ?_⟩
    · rw [hwt, hπ']
      exact mem_ball_zero_iff.1 (hg _).1
    · rw [hwt, hπ'] at e
      exact (hg t).2 ⟨i, hik, e.symm⟩
    · rw [e, chart_neg_one, hπ'] at hwt
      exact (hg t).2 ⟨j, hne, hwt⟩
  have hK : Convex ℝ K := (convex_ball 0 3).inter (convex_halfSpace_re_ge 0)
  have hI : Complex.I ∈ K := ⟨by simp, by simp⟩
  have h0 : (0 : ℂ) ∈ K := ⟨by simp, by simp⟩
  have hT : turnPoint ∈ K := ⟨by
    rw [mem_ball_zero_iff, Complex.norm_def, Real.sqrt_lt' (by norm_num)]
    norm_num [Complex.normSq_apply, turnPoint], by simp [turnPoint]⟩
  have hseg : ∀ {a b : ℂ}, a ∈ K → b ∈ K → ∀ t, Path.segment a b t ∈ D := fun ha hb t =>
    hKD (Path.segment_mem_of_convex hK ha hb t)
  let u := ((Path.segment Complex.I 0).trans w).trans (Path.segment 0 Complex.I)
  have hu : ∀ t, u t ∈ D := Path.trans_mem (Path.trans_mem (hseg hI h0) hw) (hseg h0 hI)
  have hpI : pushOut Complex.I = Complex.I := by
    refine (pushOut_spec (by simp [Complex.ext_iff])).2.1 (le_of_eq ?_)
    rw [Complex.norm_def]
    norm_num [Complex.normSq_apply]
  let γ : Path Complex.I Complex.I :=
    { toFun := fun t => pushOut (u t)
      continuous_toFun := by
        have hne0 : ∀ t, ‖u t + 1‖ ≠ 0 := fun t =>
          norm_ne_zero_iff.2 fun e => (hu t).2.2 (eq_neg_of_add_eq_zero_left e)
        unfold pushOut
        exact continuous_const.add ((continuous_const.max
          (continuous_const.div (by fun_prop) hne0)).smul (by fun_prop))
      source' := by rw [Path.source, hpI]
      target' := by rw [Path.target, hpI] }
  have hγu : ∀ t, ∀ z ∈ segment ℝ (u t) (γ t), z ∈ D := fun t z hz => by
    rcases lt_or_ge ‖u t + 1‖ (Real.sqrt 2) with h | h
    · obtain ⟨h1, h2⟩ := (pushOut_spec (hu t).2.2).2.2 h z hz
      exact ⟨hc.chart_mem z (by linarith), hc.chart_ne z (by linarith), h2⟩
    · rw [show γ t = u t from (pushOut_spec (hu t).2.2).2.1 h, segment_same,
        mem_singleton_iff] at hz
      exact hz ▸ hu t
  refine ⟨γ, ⟨hc, fun t => (pushOut_spec (hu t).2.2).1,
    fun t => (hγu t _ (right_mem_segment ℝ _ _)).1,
    fun t => (hγu t _ (right_mem_segment ℝ _ _)).2.1⟩, ?_⟩
  -- in the chart the horizontal part is the loop
  have hγ : γ.HomotopicIn D u :=
    Path.HomotopicIn.of_segment fun t z hz => hγu t z (segment_symm ℝ (γ t) (u t) ▸ hz)
  have s0 := hseg h0 hI
  have s1 := hseg hI h0
  have hfold : (foldLoop γ).HomotopicIn D w := by
    have hr : ret.HomotopicIn D (Path.segment Complex.I 0) := by
      refine Path.HomotopicIn.of_convex hK hKD (fun t => ?_) (Path.segment_mem_of_convex hK hI h0)
      rw [ret_apply]
      refine hK.segment_subset hI h0 ⟨1 - (clamp (19 / 4 * (t : ℝ) - 3) : ℝ),
        clamp (19 / 4 * (t : ℝ) - 3), by linarith [(clamp (19 / 4 * (t : ℝ) - 3)).2.2],
        (clamp _).2.1, by ring, by simp⟩
    have hpre : ((((Path.refl (0 : ℂ)).trans (Path.segment 0 turnPoint)).trans
        (Path.refl turnPoint)).trans (Path.segment turnPoint Complex.I)).HomotopicIn D
          (Path.segment 0 Complex.I) :=
      Path.HomotopicIn.of_convex hK hKD (Path.trans_mem (Path.trans_mem (Path.trans_mem
        (fun _ => h0) (Path.segment_mem_of_convex hK h0 hT)) (fun _ => hT))
        (Path.segment_mem_of_convex hK hT hI)) (Path.segment_mem_of_convex hK h0 hI)
    have hinv0 : ((Path.segment (0 : ℂ) Complex.I).trans
        (Path.segment Complex.I 0)).HomotopicIn D (Path.refl 0) :=
      Path.HomotopicIn.of_convex hK hKD (Path.trans_mem (Path.segment_mem_of_convex hK h0 hI)
        (Path.segment_mem_of_convex hK hI h0)) fun _ => h0
    refine ((((Path.HomotopicIn.assoc (Path.trans_mem (Path.trans_mem (fun _ => hKD h0)
      (hseg h0 hT)) fun _ => hKD hT) (hseg hT hI) hγ.mem_left).symm.trans
        (hpre.hcomp hγ))).hcomp hr).trans ?_
    refine (Path.HomotopicIn.assoc s0 hu s1).trans ?_
    refine ((Path.HomotopicIn.refl s0).hcomp ((Path.HomotopicIn.assoc (Path.trans_mem s1 hw) s0
      s1).trans (((Path.HomotopicIn.refl (Path.trans_mem s1 hw)).hcomp hinv0).trans
        (Path.HomotopicIn.trans_refl (Path.trans_mem s1 hw))))).trans ?_
    exact (Path.HomotopicIn.assoc s0 s1 hw).symm.trans
      ((hinv0.hcomp (Path.HomotopicIn.refl hw)).trans (Path.HomotopicIn.refl_trans hw))
  have hmaps : MapsTo (chart p j k) D (otherFree p k) := fun z hz => by
    refine ⟨mem_closedBall_zero_iff.2 hz.1.le, ?_⟩
    rintro ⟨i, hi, e⟩
    rcases eq_or_ne i j with rfl | hij
    · exact hz.2.2 (chart_injective hne (chart_neg_one.trans e)).symm
    · exact hz.2.1 i hij hi e.symm
  refine ((hfold.map continuous_chart hmaps).cast chart_zero.symm chart_zero.symm).trans ?_
  have : (w.map continuous_chart).cast (chart_zero (p := p) (j := j) (k := k)).symm
      chart_zero.symm = π' := Path.ext (funext fun t => hinv _)
  rw [this]
  exact hhom

/-- **The circle about a close neighbour commutes with its conjugates.** -/
theorem commute_circle (hc : IsClosePair p j k) {μ : Path (centres p k) (centres p k)}
    (hμ : ∀ t : I, μ t = centres p j +
      (centres p k - centres p j) * Circle.exp (2 * Real.pi * clamp (3 * (t : ℝ) - 1)))
    (hμm : ∀ t, μ t ∈ otherFree p k) {π : Path (centres p k) (centres p k)}
    (hπ : ∀ t, π t ∈ otherFree p k) :
    Commute (loopConfigClass k μ hμm)
      (loopConfigClass k π hπ * loopConfigClass k μ hμm * (loopConfigClass k π hπ)⁻¹) := by
  have hne := hc.ne
  obtain ⟨γ, hm, hγπ⟩ := exists_modelLoop hc hπ
  let C : Path (-1 : ℂ) (-1) :=
    { toFun := fun t => -(Circle.exp (2 * Real.pi * clamp (3 * (t : ℝ) - 1)) : ℂ)
      continuous_toFun := by fun_prop
      source' := by simp [clamp_of_le_zero]
      target' := by simp [clamp_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num)] }
  have hA := lassoA_homotopicIn_circle (C := C) fun t => rfl
  have hleft : MapsTo (chart p j k) (Metric.ball 0 4 \ {0}) (otherFree p j) := fun z hz => by
    refine ⟨(hc.ball_subset hz.1).1, ?_⟩
    rintro ⟨i, hi, e⟩
    rcases eq_or_ne i k with rfl | hik
    · exact hz.2 (chart_injective hne (chart_zero.trans e)).symm
    · exact (hc.ball_subset hz.1).2 i hi hik e.symm
  have hl := (hA.map continuous_chart hleft).cast (chart_neg_one (p := p) (j := j) (k := k)).symm
    chart_neg_one.symm
  have h3 : ∀ t, C t ∈ Metric.ball (0 : ℂ) 3 \ {0} := fun t =>
    ⟨mem_ball_zero_iff.2 (by simp [C, Circle.norm_coe, -Circle.coe_exp]), by simp [C]⟩
  let m : Path (0 : ℂ) 0 :=
    { toFun := fun t => -1 - C t
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hmμ : loopRight p j k m = μ := Path.ext (funext fun t => by
    show chart p j k (-1 - C t) = _
    rw [hμ, chart]
    simp only [C, Path.coe_mk_mk]
    ring)
  have hX : loopConfigClass j (loopLeft p j k (lassoA (1 / 10))) hl.mem_left =
      loopConfigClass k μ hμm := by
    rw [loopConfigClass_congr (l := loopLeft p j k (lassoA (1 / 10))) (l' := loopLeft p j k C) hl]
    rw [loopLeft_class_eq hc h3 (m := m) (fun t => rfl) hl.mem_right (hmμ ▸ hμm)]
    simp only [hmμ]
  have := hm.commute_lasso hl.mem_left hγπ.mem_left
  rwa [hX, loopConfigClass_congr hγπ] at this

end LinkHomotopy.Relation

end
