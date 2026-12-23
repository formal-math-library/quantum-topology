/-
A strand with a fold and a full twist of one branch about another.
-/
import Canon.Lemmas.LinkHomotopy.Relation.Pair
import Canon.Lemmas.LinkHomotopy.Relation.Planar

/-!
# The zigzag strand

Over a plane with the two marked points `0` and `-1` the zigzag strand rises over `0`, folds into
three columns over `0`, `turnPoint` and `i`, carries a given loop at `i` low on the last column and
returns to `0`.  A parameter turns the first column about the last one; turning it is a
self-crossing change of the strand.  The loops at `-1` slide along the strand as follows.

## Main definitions and results

* `LinkHomotopy.Relation.zigzag`, `LinkHomotopy.Relation.straightened`: the strand and the path
  with the same horizontal part and rising height.
* `LinkHomotopy.Relation.twisted_slide`, `LinkHomotopy.Relation.zigzag_slide`: the slides.
-/

open Set
open scoped unitInterval

noncomputable section

namespace LinkHomotopy.Relation

/-- The middle column of the zigzag. -/
def turnPoint : ℂ := 2 + 2 * Complex.I

/-- A real number, clamped to the unit interval. -/
def clamp (x : ℝ) : I := projIcc 0 1 zero_le_one x

/-- Clamping is continuous. -/
@[fun_prop]
theorem continuous_clamp : Continuous clamp := continuous_projIcc (h := zero_le_one)

/-- Clamping below `0`. -/
theorem clamp_of_le_zero {x : ℝ} (h : x ≤ 0) : clamp x = 0 := projIcc_of_le_left _ h

/-- Clamping above `1`. -/
theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := projIcc_of_right_le _ h

/-- Clamping inside the interval. -/
theorem clamp_coe (t : I) : clamp t = t := projIcc_val _ t

/-- The full twist keeps the origin. -/
theorem twist_one_origin : twist 1 0 = 0 := twist_one_of_le (by norm_num)

/-- The horizontal part of the first column: at parameter `u = 1` a full turn about `i`. -/
def band (u : ℝ) : Path (0 : ℂ) 0 where
  toFun t := u • twist (clamp (17 / 2 * t - 5)) 0
  continuous_toFun :=
    (continuous_twist.comp ((show Continuous fun t : I =>
      ((clamp (17 / 2 * (t : ℝ) - 5) : I) : ℝ) by fun_prop).prodMk continuous_const)).const_smul u
  source' := by simp [clamp_of_le_zero, twist_zero]
  target' := by
    rw [clamp_of_one_le (by norm_num)]
    simp [twist_one_origin]

/-- The value of the first column. -/
theorem band_apply (u : ℝ) (t : I) : band u t = u • twist (clamp (17 / 2 * t - 5)) 0 :=
  rfl

/-- The horizontal part of the return. -/
def ret : Path Complex.I (0 : ℂ) where
  toFun t := (1 - (clamp (19 / 4 * t - 3) : ℝ)) • Complex.I
  continuous_toFun := by fun_prop
  source' := by simp [clamp_of_le_zero]
  target' := by rw [clamp_of_one_le (by norm_num)]; simp

/-- The value of the return. -/
theorem ret_apply (t : I) : ret t = (1 - (clamp (19 / 4 * t - 3) : ℝ)) • Complex.I :=
  rfl

variable {D : Set ℂ} {γ : Path Complex.I Complex.I}

/-- The horizontal part of the zigzag. -/
def foldLoop (γ : Path Complex.I Complex.I) : Path (0 : ℂ) 0 :=
  ((((Path.refl (0 : ℂ)).trans (Path.segment 0 turnPoint)).trans (Path.refl turnPoint)).trans
    ((Path.segment turnPoint Complex.I).trans γ)).trans ret

/-- The zigzag between the heights `1/4` and `1/2`. -/
def fold (u : ℝ) (γ : Path Complex.I Complex.I) :
    Path (((0 : ℂ), (1 / 4 : ℝ))) ((0 : ℂ), (1 / 2 : ℝ)) :=
  ((((up (band u) (1 / 4) (21 / 50)).trans
    (up (Path.segment 0 turnPoint) (21 / 50) (21 / 50))).trans
      (up (Path.refl turnPoint) (21 / 50) (27 / 100))).trans
        ((up (Path.segment turnPoint Complex.I) (27 / 100) (27 / 100)).trans
          (up γ (27 / 100) (31 / 100)))).trans (up ret (31 / 100) (1 / 2))

/-- The zigzag strand. -/
def zigzag (u : ℝ) (γ : Path Complex.I Complex.I) : Path (((0 : ℂ), (0 : ℝ))) ((0 : ℂ), (1 : ℝ)) :=
  ((up (Path.refl 0) 0 (1 / 4)).trans (fold u γ)).trans (up (Path.refl 0) (1 / 2) 1)

/-- The strand with the horizontal part of the untwisted zigzag and rising height. -/
def straightened (γ : Path Complex.I Complex.I) : Path (((0 : ℂ), (0 : ℝ))) ((0 : ℂ), (1 : ℝ)) :=
  up (((Path.refl 0).trans (foldLoop γ)).trans (Path.refl 0)) 0 1

/-- The value of the straightened strand. -/
theorem straightened_apply (γ : Path Complex.I Complex.I) (t : I) :
    straightened γ t = (foldLoop γ (clamp (4 * t - 1)), (t : ℝ)) := by
  refine Prod.ext ?_ (by simp [straightened, up_apply])
  show ((Path.refl 0).trans (foldLoop γ)).trans (Path.refl 0) t = _
  simp only [Path.trans_apply]
  split_ifs with h h'
  · rw [clamp_of_le_zero (by linarith)]
    simp
  · refine congrArg (foldLoop γ) (Subtype.ext ?_)
    rw [clamp, projIcc_of_mem _ ⟨by linarith, by linarith⟩]
    show 2 * (2 * (t : ℝ)) - 1 = _
    ring
  · rw [clamp_of_one_le (by linarith)]
    simp

/-- A set holds the zigzag when it holds its pieces. -/
theorem zigzag_mem {u : ℝ} {S : Set (ℂ × ℝ)}
    (hlow : ∀ y : ℝ, y ≤ 1 / 4 → 0 ≤ y → ((0 : ℂ), y) ∈ S)
    (hband : ∀ t : I, (band u t, 1 / 4 + 17 / 100 * (t : ℝ)) ∈ S)
    (hover : ∀ w ∈ segment ℝ 0 turnPoint, (w, (21 / 50 : ℝ)) ∈ S)
    (hdown : ∀ y ∈ Icc (27 / 100 : ℝ) (21 / 50), (turnPoint, y) ∈ S)
    (hback : ∀ w ∈ segment ℝ turnPoint Complex.I, (w, (27 / 100 : ℝ)) ∈ S)
    (hloop : ∀ t, ∀ y ∈ Icc (27 / 100 : ℝ) (31 / 100), (γ t, y) ∈ S)
    (hret : ∀ t : I, (ret t, 31 / 100 + 19 / 100 * (t : ℝ)) ∈ S)
    (hhigh : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ 1 → ((0 : ℂ), y) ∈ S) (t : I) : zigzag u γ t ∈ S := by
  refine Path.trans_mem (Path.trans_mem ?_ (Path.trans_mem (Path.trans_mem (Path.trans_mem
    (Path.trans_mem ?_ ?_) ?_) (Path.trans_mem ?_ ?_)) ?_)) ?_ t
  · exact up_mem (convex_Icc 0 (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      fun _ y hy => hlow y hy.2 hy.1
  · intro s
    rw [up_apply]
    convert hband s using 2
    ring
  · intro s
    rw [up_apply]
    convert hover _ ((Path.range_segment (0 : ℂ) turnPoint).subset (mem_range_self s)) using 2
    ring
  · exact up_mem (convex_Icc _ _) (by norm_num) (by norm_num) fun _ y hy => hdown y hy
  · intro s
    rw [up_apply]
    convert hback _ ((Path.range_segment turnPoint Complex.I).subset (mem_range_self s)) using 2
    ring
  · exact up_mem (convex_Icc _ _) (by norm_num) (by norm_num) fun s y hy => hloop s y hy
  · intro s
    rw [up_apply]
    convert hret s using 2
    ring
  · exact up_mem (convex_Icc (1 / 2 : ℝ) 1) (by norm_num) (by norm_num)
      fun _ y hy => hhigh y hy.1 hy.2

/-! ### Points of the plane -/

/-- A point of the disc about `i` is near `0` and off the middle column. -/
theorem near_of_mem_closedBall {w : ℂ} (h : w ∈ Metric.closedBall Complex.I (Real.sqrt 2)) :
    ‖w‖ < 3 ∧ w ≠ turnPoint := by
  rw [mem_closedBall_iff_norm] at h
  obtain ⟨-, h2, h3⟩ := sqrt_two_bounds
  refine ⟨by linarith [norm_le_norm_add_norm_sub' w Complex.I, Complex.norm_I], ?_⟩
  rintro rfl
  have : ‖turnPoint - Complex.I‖ ^ 2 = 5 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [turnPoint]
  nlinarith [norm_nonneg (turnPoint - Complex.I)]

/-- A point of a segment. -/
theorem exists_of_mem_segment {x y w : ℂ} (h : w ∈ segment ℝ x y) :
    ∃ s ∈ Icc (0 : ℝ) 1, w.re = (1 - s) * x.re + s * y.re ∧ w.im = (1 - s) * x.im + s * y.im := by
  rw [segment_eq_image] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, hs, by simp, by simp⟩

/-- The fold from the middle column to the last stays away from `-1`. -/
theorem back_far {w : ℂ} (h : w ∈ segment ℝ turnPoint Complex.I) : 13 / 10 ≤ ‖w + 1‖ := by
  obtain ⟨s, ⟨hs0, hs1⟩, hre, him⟩ := exists_of_mem_segment h
  simp [turnPoint] at hre him
  rw [Complex.norm_def]
  refine Real.le_sqrt_of_sq_le ?_
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    hre, him]
  nlinarith

/-- A point is off `-1` when it is away from it. -/
theorem ne_neg_one_of_far {w : ℂ} (h : 13 / 10 ≤ ‖w + 1‖) : w ≠ -1 := by
  rintro rfl
  norm_num at h

/-- The first column stays in the disc about `u i` of radius `u`. -/
theorem band_spec {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (t : I) :
    band u t ≠ -1 ∧ ‖band u t‖ < 3 := by
  have hn : ‖twist (clamp (17 / 2 * (t : ℝ) - 5)) 0 - Complex.I‖ = 1 := by
    rw [norm_twist_sub]; simp
  generalize hz : twist (clamp (17 / 2 * (t : ℝ) - 5)) 0 = z at hn
  rw [band_apply, hz]
  refine ⟨fun e => ?_, ?_⟩
  · have hre := congrArg Complex.re e
    have him := congrArg Complex.im e
    simp at hre him
    have h1 : (z - Complex.I).re * (z - Complex.I).re + (z - Complex.I).im * (z - Complex.I).im
        = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
    simp at h1
    rcases him with rfl | him
    · simp at hre
    · rw [him] at h1
      rw [mul_self_eq_zero.1 (show z.re * z.re = 0 by linarith), mul_zero] at hre
      norm_num at hre
  · rw [norm_smul, Real.norm_of_nonneg hu0]
    nlinarith [norm_le_norm_add_norm_sub' z Complex.I, Complex.norm_I, norm_nonneg z]

/-- The return stays on the segment from `i` to `0`. -/
theorem ret_spec (t : I) : ret t ≠ -1 ∧ ‖ret t‖ < 3 := by
  rw [ret_apply]
  refine ⟨fun e => ?_, ?_⟩
  · simpa using congrArg Complex.re e
  · have := (clamp (19 / 4 * (t : ℝ) - 3)).2
    rw [norm_smul, Complex.norm_I, Real.norm_of_nonneg (by linarith [this.2]), mul_one]
    linarith [this.1]

/-- The zigzag keeps off `-1` and stays in the allowed set. -/
theorem zigzag_spec (hD : Metric.ball (0 : ℂ) 4 ⊆ D) (hγD : ∀ t, γ t ∈ D)
    (hγ : ∀ t, 13 / 10 ≤ ‖γ t + 1‖) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (t : I) :
    zigzag u γ t ∈ (D \ {-1}) ×ˢ Icc (0 : ℝ) 1 := by
  have hin : ∀ {w : ℂ}, ‖w‖ < 3 → w ≠ -1 → w ∈ D \ {-1} := fun h h' =>
    ⟨hD (mem_ball_zero_iff.2 (by linarith)), h'⟩
  have htp : ‖turnPoint‖ < 3 := by
    rw [Complex.norm_def, Real.sqrt_lt' (by norm_num)]
    norm_num [Complex.normSq_apply, turnPoint]
  have hseg : ∀ {x y w : ℂ}, ‖x‖ < 3 → ‖y‖ < 3 → w ∈ segment ℝ x y → ‖w‖ < 3 :=
    fun hx hy hw => mem_ball_zero_iff.1 ((convex_ball 0 3).segment_subset
      (mem_ball_zero_iff.2 hx) (mem_ball_zero_iff.2 hy) hw)
  have hI : ‖Complex.I‖ < 3 := by simp
  refine zigzag_mem (S := (D \ {-1}) ×ˢ Icc (0 : ℝ) 1) (fun y h1 h0 => ⟨hin (by simp) (by simp), h0, by linarith⟩)
    (fun s => ⟨hin (band_spec hu0 hu1 s).2 (band_spec hu0 hu1 s).1, ?_, ?_⟩)
    (fun w hw => ⟨hin (hseg (by simp) htp hw) ?_, by norm_num⟩)
    (fun y hy => ⟨hin htp (by simp [Complex.ext_iff, turnPoint]), ?_, ?_⟩)
    (fun w hw => ⟨hin (hseg htp hI hw) (ne_neg_one_of_far (back_far hw)), by norm_num⟩)
    (fun s y hy => ⟨⟨hγD s, ne_neg_one_of_far (hγ s)⟩, ?_, ?_⟩)
    (fun s => ⟨hin (ret_spec s).2 (ret_spec s).1, ?_, ?_⟩)
    (fun y h0 h1 => ⟨hin (by simp) (by simp), by linarith, h1⟩) t
  any_goals
    first
    | linarith [hy.1, hy.2]
    | (dsimp only; linarith [s.2.1, s.2.2])
  rintro rfl
  obtain ⟨s, ⟨hs0, -⟩, hre, -⟩ := exists_of_mem_segment hw
  simp [turnPoint] at hre
  linarith

/-- The heights inside the zigzag. -/
theorem fold_height (u : ℝ) (γ : Path Complex.I Complex.I) (t : I) :
    (fold u γ t).2 ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
  have key : ∀ {a b : ℂ} (f : Path a b) {h h' : ℝ}, h ∈ Icc (1 / 4 : ℝ) (1 / 2) →
      h' ∈ Icc (1 / 4 : ℝ) (1 / 2) → ∀ s, up f h h' s ∈ univ ×ˢ Icc (1 / 4 : ℝ) (1 / 2) :=
    fun f _ _ h h' => up_mem (convex_Icc _ _) h h' fun _ _ hy => ⟨mem_univ _, hy⟩
  exact (Path.trans_mem (Path.trans_mem (Path.trans_mem (Path.trans_mem
    (key _ (by norm_num) (by norm_num)) (key _ (by norm_num) (by norm_num)))
    (key _ (by norm_num) (by norm_num))) (Path.trans_mem (key _ (by norm_num) (by norm_num))
    (key _ (by norm_num) (by norm_num)))) (key _ (by norm_num) (by norm_num)) t).2

/-- The untwisted zigzag lies over its horizontal part. -/
theorem fold_fst (γ : Path Complex.I Complex.I) (t : I) : (fold 0 γ t).1 = foldLoop γ t := by
  simp only [fold, foldLoop, Path.trans_apply]
  split_ifs <;> simp [up_apply, band_apply]

/-! ### Loops over `-1` and their slides -/

/-- The points of the allowed set and of height in the unit interval off a path. -/
def offSpace (D : Set ℂ) {a b : ℂ × ℝ} (N : Path a b) : Set (ℂ × ℝ) :=
  (D ×ˢ Icc (0 : ℝ) 1) \ range N

/-- The affine map that fixes `-1` and carries `i` to `(1 - s) i`. -/
def slant (s : ℝ) (z : ℂ) : ℂ :=
  -1 + (z + 1) * ((1 + (1 - s) • Complex.I) / (1 + Complex.I))

/-- The slant is jointly continuous. -/
theorem continuous_slant : Continuous fun w : ℝ × ℂ => slant w.1 w.2 := by
  unfold slant
  fun_prop

/-- The slant fixes `-1`. -/
theorem slant_neg_one (s : ℝ) : slant s (-1) = -1 := by simp [slant]

/-- The slant with no parameter is the identity. -/
theorem slant_zero (z : ℂ) : slant 0 z = z := by
  have h : (1 + Complex.I : ℂ) ≠ 0 := fun e => by simpa using congrArg Complex.re e
  simp [slant, h]

/-- The image of `i` under the slant. -/
theorem slant_I (s : ℝ) : slant s Complex.I = (1 - s) • Complex.I := by
  have h : (1 + Complex.I : ℂ) ≠ 0 := fun e => by simpa using congrArg Complex.re e
  rw [slant, add_comm Complex.I 1, mul_div_cancel₀ _ h]
  simp

/-- A slant is injective. -/
theorem slant_injective (s : ℝ) : Function.Injective (slant s) := by
  intro x y h
  simp only [slant, add_right_inj, mul_eq_mul_right_iff, div_eq_zero_iff] at h
  rcases h with h | h | h
  · simpa using h
  all_goals simpa using congrArg Complex.re h

/-- A slant of a point of the disc about `i` is near `0`. -/
theorem norm_slant_lt {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall Complex.I (Real.sqrt 2)) : ‖slant s z‖ < 4 := by
  rw [mem_closedBall_iff_norm] at hz
  obtain ⟨-, h2, -⟩ := sqrt_two_bounds
  have hq : ‖(1 + (1 - s) • Complex.I) / (1 + Complex.I)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.2 fun e => by simpa using congrArg Complex.re e),
      Complex.norm_def, Complex.norm_def]
    exact Real.sqrt_le_sqrt (by simp [Complex.normSq_apply]; nlinarith [hs.1, hs.2])
  have hI1 : ‖Complex.I + 1‖ < 3 / 2 := by
    rw [Complex.norm_def, Real.sqrt_lt' (by norm_num)]
    norm_num [Complex.normSq_apply]
  have h1 : ‖z + 1‖ < 3 := by
    rw [show z + 1 = (z - Complex.I) + (Complex.I + 1) by ring]
    linarith [norm_add_le (z - Complex.I) (Complex.I + 1)]
  rw [slant]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_neg, norm_one, norm_mul]
  nlinarith [norm_nonneg (z + 1), norm_nonneg ((1 + (1 - s) • Complex.I) / (1 + Complex.I))]

/-- A lasso either sits over the base point or is at its small scale. -/
theorem lasso_cases (u v : ℂ) (s : ℝ) (t : I) :
    triangleLoop u v t = -1 ∨ lassoFactor s t = s := by
  simp only [triangleLoop, lassoFactor, Path.trans_apply]
  split_ifs <;> simp

/-- The triangles lie in the disc about `i`. -/
theorem triangles_mem (t : I) :
    triangleLoop lowPoint rightPoint t ∈ Metric.closedBall Complex.I (Real.sqrt 2) ∧
      triangleLoop rightPoint highPoint t ∈ Metric.closedBall Complex.I (Real.sqrt 2) :=
  ⟨triangleLoop_mem_convex (convex_closedBall _ _) (vertices_mem _ (by simp))
      (vertices_mem _ (by simp)) (vertices_mem _ (by simp)) t,
    triangleLoop_mem_convex (convex_closedBall _ _) (vertices_mem _ (by simp))
      (vertices_mem _ (by simp)) (vertices_mem _ (by simp)) t⟩

/-- The small lasso around `0` is close to `-1`. -/
theorem lassoA_near (t : I) : ‖lassoA (1 / 10) t + 1‖ < 13 / 10 := by
  obtain ⟨-, h2, -⟩ := sqrt_two_bounds
  obtain ⟨hf0, hf1⟩ := lassoFactor_mem (show (1 / 10 : ℝ) ≤ 1 by norm_num) t
  rw [lassoA, lasso_apply, sub_zero, zero_add]
  rcases lasso_cases lowPoint rightPoint (1 / 10) t with h | h
  · rw [h, show lassoFactor (1 / 10) t • (-1 : ℂ) + 1 = ((1 - lassoFactor (1 / 10) t : ℝ) : ℂ) by
      simp; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [h]
    have := mem_closedBall_iff_norm.1 (triangles_mem t).1
    have hn := norm_le_norm_add_norm_sub' (triangleLoop lowPoint rightPoint t) Complex.I
    rw [Complex.norm_I] at hn
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10), norm_one]
    linarith

/-- The small lasso around `i` is on the upper side of the diagonal. -/
theorem lassoC_above (t : I) : (lassoC (1 / 10) t).re < (lassoC (1 / 10) t).im := by
  obtain ⟨-, h2, -⟩ := sqrt_two_bounds
  rw [lassoC, lasso_apply]
  rcases lasso_cases rightPoint highPoint (1 / 10) t with h | h
  · rw [h]
    simp
  · rw [h]
    have hn := mem_closedBall_iff_norm.1 (triangles_mem t).2
    generalize triangleLoop rightPoint highPoint t - Complex.I = z at hn
    simp
    linarith [(abs_le.1 (Complex.abs_re_le_norm z)).2, (abs_le.1 (Complex.abs_im_le_norm z)).1]

/-- The lasso around `i`, slanted onto `0`, is homotopic to the lasso around `0`. -/
theorem slant_lassoC_homotopicIn :
    (((lassoC (1 / 10)).map (continuous_slant.comp (Continuous.prodMk_right (1 : ℝ)))).cast
        (slant_neg_one 1).symm (slant_neg_one 1).symm).HomotopicIn (Metric.ball 0 4 \ {0})
      (lassoA (1 / 10)) := by
  obtain ⟨s1, s2, s3⟩ := sqrt_two_bounds
  refine Path.HomotopicIn.of_segment fun t w hw => ⟨?_, ?_⟩
  · refine (convex_ball (0 : ℂ) 4).segment_subset ?_ ?_ hw
    · exact mem_ball_zero_iff.2 (norm_slant_lt ⟨zero_le_one, le_rfl⟩
        (lassoC_mem (by norm_num) (by norm_num) t).1)
    · have := (near_of_mem_closedBall (lassoA_mem (s := 1 / 10) (by norm_num) (by norm_num) t).1).1
      exact mem_ball_zero_iff.2 (by linarith)
  set f := lassoFactor (1 / 10) t with hf
  have hf0 : 0 < f := lt_of_lt_of_le (by norm_num)
    (lassoFactor_mem (show (1 / 10 : ℝ) ≤ 1 by norm_num) t).1
  -- a half plane through neither loop and not through the origin
  obtain ⟨α, β, hC, hA⟩ : ∃ α β : ℝ,
      α * (slant 1 (triangleLoop rightPoint highPoint t)).re +
        β * (slant 1 (triangleLoop rightPoint highPoint t)).im < 0 ∧
      α * (triangleLoop lowPoint rightPoint t).re + β * (triangleLoop lowPoint rightPoint t).im
        < 0 := by
    have hv : ∀ z : ℂ, (slant 1 z).re = (z.re + z.im - 1) / 2 ∧
        (slant 1 z).im = (z.im - z.re - 1) / 2 := fun z => by
      refine ⟨?_, ?_⟩
      · simp [slant, Complex.normSq_apply]; ring
      · simp [slant, Complex.normSq_apply]; ring
    simp only [hv, triangleLoop, poly, Path.trans_apply]
    split_ifs with h1 h2 h3 h4
    · exact ⟨1, 0, by norm_num, by norm_num⟩
    all_goals
      simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Path.refl_apply]
    · refine ⟨1 / 5, 1, ?_⟩
      generalize hx : 2 * (2 * (2 * (t : ℝ)) - 1) = x
      constructor <;> simp [lowPoint, rightPoint] <;> nlinarith
    · refine ⟨-1, 1 / 5, ?_⟩
      generalize hx : 2 * (2 * (2 * (2 * (t : ℝ)) - 1) - 1) = x
      constructor <;> simp [lowPoint, rightPoint, highPoint] <;> nlinarith
    · refine ⟨1, -2, ?_⟩
      generalize hx : 2 * (2 * (2 * (2 * (t : ℝ)) - 1) - 1) - 1 = x
      constructor <;> simp [rightPoint, highPoint] <;> nlinarith
    · exact ⟨1, 0, by norm_num, by norm_num⟩
  rintro (rfl : w = 0)
  have he : (((lassoC (1 / 10)).map (continuous_slant.comp (Continuous.prodMk_right (1 : ℝ)))).cast
      (slant_neg_one 1).symm (slant_neg_one 1).symm) t =
      f • slant 1 (triangleLoop rightPoint highPoint t) := by
    show slant 1 (lassoC (1 / 10) t) = _
    have hI : (1 + Complex.I : ℂ) ≠ 0 := fun e => by simpa using congrArg Complex.re e
    simp only [lassoC, lasso_apply, slant, ← hf, Complex.real_smul]
    field_simp
    simp
    ring
  have hA' : lassoA (1 / 10) t = f • triangleLoop lowPoint rightPoint t := by
    simp [lassoA, lasso_apply, hf]
  rw [he, hA'] at hw
  obtain ⟨s, ⟨h0, h1⟩, hre, him⟩ := exists_of_mem_segment hw
  simp only [Complex.zero_re, Complex.zero_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    at hre him
  rcases eq_or_lt_of_le h1 with rfl | h1
  · simp only [sub_self, zero_mul, zero_add, one_mul, zero_eq_mul, hf0.ne', false_or] at hre him
    rw [hre, him] at hA
    simp at hA
  · have key : (1 - s) * (f * (α * (slant 1 (triangleLoop rightPoint highPoint t)).re +
        β * (slant 1 (triangleLoop rightPoint highPoint t)).im)) +
        s * (f * (α * (triangleLoop lowPoint rightPoint t).re +
          β * (triangleLoop lowPoint rightPoint t).im)) = 0 := by
      linear_combination (-α) * hre + (-β) * him
    linarith [mul_neg_of_pos_of_neg (sub_pos.2 h1) (mul_neg_of_pos_of_neg hf0 hC),
      mul_nonpos_of_nonneg_of_nonpos h0 (mul_neg_of_pos_of_neg hf0 hA).le]

/-- A point off the strand at a low height. -/
theorem avoid_low (hγ : ∀ t, 13 / 10 ≤ ‖γ t + 1‖) {w : ℂ} {h : ℝ} (hw : w ≠ 0)
    (hn : ‖w + 1‖ < 13 / 10) (hh : h ≤ 2 / 5) (t : I) : zigzag 0 γ t ≠ (w, h) := by
  refine zigzag_mem (S := {(w, h)}ᶜ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t <;> intros <;>
    simp only [mem_compl_iff, mem_singleton_iff, Prod.mk.injEq, not_and]
  · exact fun e => absurd e.symm hw
  · exact fun e => absurd (by simpa [band_apply] using e.symm) hw
  · intro _ e
    linarith
  · exact fun e => absurd (e ▸ back_far (left_mem_segment ℝ _ _)) hn.not_ge
  · next z hz => exact fun e => absurd (e ▸ back_far hz) hn.not_ge
  · next s y hy => exact fun e => absurd (e ▸ hγ s) hn.not_ge
  · next s =>
    intro e e'
    rw [ret_apply, clamp_of_le_zero (by linarith), Icc.coe_zero, sub_zero, one_smul] at e
    exact absurd (e ▸ back_far (right_mem_segment ℝ _ _)) hn.not_ge
  · exact fun e => absurd e.symm hw

/-- A point off the strand at a level between the twist band and the return. -/
theorem avoid_high {u : ℝ} {w : ℂ} {h : ℝ} (hh : 33 / 100 ≤ h)
    (hband : ∀ t : I, 1 / 4 + 17 / 100 * (t : ℝ) = h → band u t ≠ w)
    (hover : h = 21 / 50 → w.re < w.im)
    (hdown : h ≤ 21 / 50 → w ≠ turnPoint)
    (hret : ∀ t : I, 31 / 100 + 19 / 100 * (t : ℝ) = h → ret t ≠ w)
    (hhigh : 1 / 2 ≤ h → w ≠ 0) (t : I) : zigzag u γ t ≠ (w, h) := by
  refine zigzag_mem (S := {(w, h)}ᶜ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t <;> intros <;>
    simp only [mem_compl_iff, mem_singleton_iff, Prod.mk.injEq, not_and]
  · intro _ e
    linarith
  · next s => exact fun e e' => hband s e' e
  · next z hz =>
    intro e e'
    obtain ⟨s, -, hre, him⟩ := exists_of_mem_segment (e ▸ hz)
    simp [turnPoint] at hre him
    linarith [hover e'.symm]
  · next y hy => exact fun e e' => hdown (e' ▸ hy.2) e.symm
  · intro _ e
    linarith
  · next s y hy =>
    intro _ e
    linarith [hy.2]
  · next s => exact fun e e' => hret s e' e
  · next y hy hy' => exact fun e e' => hhigh (e' ▸ hy) e.symm

/-- A point of the twice punctured disc at the level of the second slide. -/
theorem avoid_level {u : ℝ} {w : ℂ} (hw : w ∈ twoPunctured) (t : I) :
    zigzag u γ t ≠ (w, 2 / 5) := by
  obtain ⟨hwK, hw'⟩ := hw
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hw'
  refine avoid_high (by norm_num) (fun s hs => ?_) (fun e => absurd e (by norm_num))
    (fun _ => (near_of_mem_closedBall hwK).2) (fun s hs => ?_) (fun e => absurd e (by norm_num)) t
  · rw [band_apply, clamp_of_one_le (by linarith), Icc.coe_one, twist_one_origin, smul_zero]
    exact fun e => hw'.1 e.symm
  · rw [ret_apply, clamp_of_le_zero (by linarith), Icc.coe_zero, sub_zero, one_smul]
    exact fun e => hw'.2 e.symm

/-- The column over `-1` misses the zigzag. -/
theorem column_mem (hD : Metric.ball (0 : ℂ) 4 ⊆ D) (hγD : ∀ t, γ t ∈ D)
    (hγ : ∀ t, 13 / 10 ≤ ‖γ t + 1‖) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : ((-1 : ℂ), y) ∈ offSpace D (zigzag u γ) := by
  refine ⟨⟨hD (by simp), hy⟩, ?_⟩
  rintro ⟨t, e⟩
  have := (zigzag_spec hD hγD hγ hu0 hu1 t).1.2
  rw [e] at this
  exact this rfl

/-- Points of a column between two levels. -/
theorem segment_mem_Icc {a b c d : ℝ} (ha : a ∈ Icc c d) (hb : b ∈ Icc c d) {y : ℝ}
    (hy : y ∈ segment ℝ a b) : y ∈ Icc c d :=
  (convex_Icc c d).segment_subset ha hb hy

/-- Membership in the space off the strand from the avoidance. -/
theorem offSpace_mem (hD : Metric.ball (0 : ℂ) 4 ⊆ D) {a b : ℂ × ℝ} {N : Path a b} {w : ℂ} {h : ℝ}
    (hw : ‖w‖ < 4) (hh : h ∈ Icc (0 : ℝ) 1) (hN : ∀ t, N t ≠ (w, h)) : (w, h) ∈ offSpace D N :=
  ⟨⟨hD (mem_ball_zero_iff.2 hw), hh⟩, fun ⟨t, e⟩ => hN t e⟩

/-- A product of `(a c) c (a c)⁻¹` shape is `a c a⁻¹`. -/
theorem conj_cancel {X : Type*} [TopologicalSpace X] {S : Set X} {x : X} {a c : Path x x}
    (ha : ∀ t, a t ∈ S) (hc : ∀ t, c t ∈ S) :
    (((a.trans c).trans c).trans (a.trans c).symm).HomotopicIn S ((a.trans c).trans a.symm) := by
  have hca := Path.symm_mem hc
  have haa := Path.symm_mem ha
  have hac := Path.trans_mem ha hc
  rw [Path.trans_symm]
  refine (Path.HomotopicIn.assoc hac hc (Path.trans_mem hca haa)).trans ?_
  refine (Path.HomotopicIn.refl hac).hcomp ?_
  refine (Path.HomotopicIn.assoc hc hca haa).symm.trans ?_
  exact ((Path.HomotopicIn.trans_symm hc).hcomp (Path.HomotopicIn.refl haa)).trans
    (Path.HomotopicIn.refl_trans haa)

/-- **The slide through the twist.** -/
theorem twisted_slide (hD : Metric.ball (0 : ℂ) 4 ⊆ D) (hγD : ∀ t, γ t ∈ D)
    (hγ : ∀ t, 13 / 10 ≤ ‖γ t + 1‖) :
    ((levelLoop (1 / 20) (33 / 100) (lassoC (1 / 10))).trans
        (levelLoop (1 / 20) (2 / 5) (lassoA (1 / 10)))).HomotopicIn (offSpace D (zigzag 1 γ))
      (levelLoop (1 / 20) (2 / 5) ((lassoA (1 / 10)).trans (lassoC (1 / 10)))) := by
  have hcol : ∀ h ∈ Icc (0 : ℝ) 1, ∀ y ∈ segment ℝ (1 / 20 : ℝ) h,
      ((-1 : ℂ), y) ∈ offSpace D (zigzag 1 γ) := fun h hh y hy =>
    column_mem hD hγD hγ zero_le_one le_rfl (segment_mem_Icc (by norm_num) hh hy)
  have hc2 := hcol (2 / 5) (by norm_num)
  have hlev : ∀ w ∈ twoPunctured, (w, (2 / 5 : ℝ)) ∈ offSpace D (zigzag 1 γ) := fun w hw =>
    offSpace_mem hD (by linarith [(near_of_mem_closedBall hw.1).1]) (by norm_num)
      (avoid_level hw)
  let L : I → Path (-1 : ℂ) (-1) := fun v => ((lassoC (1 / 10)).map (continuous_twist_right
    (clamp (7 / 2 * (v : ℝ) - 1)))).cast (twist_neg_one _).symm (twist_neg_one _).symm
  let H : I → ℝ := fun v => 33 / 100 + 7 / 100 * (v : ℝ)
  have hLc : Continuous fun z : I × I => L z.1 z.2 := by
    show Continuous fun z : I × I =>
      twist (clamp (7 / 2 * (z.1 : ℝ) - 1) : I) (lassoC (1 / 10) z.2)
    exact continuous_twist.comp ((show Continuous fun z : I × I =>
      ((clamp (7 / 2 * (z.1 : ℝ) - 1) : I) : ℝ) by fun_prop).prodMk (by fun_prop))
  have hH : ∀ v, H v ∈ Icc (33 / 100 : ℝ) (2 / 5) := fun v =>
    ⟨by simp only [H]; linarith [v.2.1], by simp only [H]; linarith [v.2.2]⟩
  have hslide : (levelLoop (1 / 20) (H 0) (L 0)).HomotopicIn (offSpace D (zigzag 1 γ))
      (levelLoop (1 / 20) (H 1) (L 1)) := by
    refine levelLoop_slide hLc (by fun_prop)
      (fun v => hcol _ ⟨by linarith [(hH v).1], by linarith [(hH v).2]⟩) fun v s => ?_
    obtain ⟨hCK, hC'⟩ := lassoC_mem (show (0 : ℝ) < 1 / 10 by norm_num) (by norm_num) s
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hC'
    have hK : L v s ∈ Metric.closedBall Complex.I (Real.sqrt 2) := by
      rw [mem_closedBall_iff_norm] at hCK ⊢
      exact (norm_twist_sub _ _).trans_le hCK
    refine offSpace_mem hD (by linarith [(near_of_mem_closedBall hK).1])
      ⟨by linarith [(hH v).1], by linarith [(hH v).2]⟩
      (avoid_high (hH v).1 (fun r hr e => ?_)
      (fun e => absurd e (by linarith [(hH v).2] : H v < 21 / 50).ne)
      (fun _ => (near_of_mem_closedBall hK).2) (fun r hr e => ?_)
      (fun e => absurd e (by linarith [(hH v).2] : H v < 1 / 2).not_ge))
    · rw [band_apply, one_smul, show (17 / 2 * (r : ℝ) - 5) = 7 / 2 * (v : ℝ) - 1 by
        simp only [H] at hr; linarith] at e
      exact hC'.1 (twist_injective _ e).symm
    · rw [ret_apply, clamp_of_le_zero (by simp only [H] at hr; linarith [v.2.2]), Icc.coe_zero,
        sub_zero, one_smul] at e
      refine hC'.2 (twist_injective (clamp (7 / 2 * (v : ℝ) - 1)) ?_)
      rw [show twist (clamp (7 / 2 * (v : ℝ) - 1) : I) Complex.I = Complex.I by simp [twist]]
      exact e.symm
  have eL0 : L 0 = lassoC (1 / 10) := Path.ext (funext fun s => by
    show twist _ _ = _
    rw [clamp_of_le_zero (by norm_num)]
    exact twist_zero _)
  have eL1 : L 1 = ((lassoC (1 / 10)).map (continuous_twist_right 1)).cast
      (twist_neg_one 1).symm (twist_neg_one 1).symm := Path.ext (funext fun s => by
    show twist _ _ = twist 1 _
    rw [clamp_of_one_le (by norm_num)]
    rfl)
  rw [eL0, eL1, show H 0 = 33 / 100 by simp [H], show H 1 = 2 / 5 by norm_num [H]] at hslide
  have hA := lassoA_mem (show (0 : ℝ) < 1 / 10 by norm_num) (by norm_num)
  have hC := lassoC_mem (show (0 : ℝ) < 1 / 10 by norm_num) (by norm_num)
  have hac := Path.trans_mem hA hC
  refine ((hslide.trans (levelLoop_congr hc2 hlev (twist_lassoC.trans (conj_cancel hA hC)))).hcomp
    (Path.HomotopicIn.refl (levelLoop_mem hc2 fun s => hlev _ (hA s)))).trans ?_
  refine (levelLoop_trans hc2 (fun s => hlev _ (Path.trans_mem hac (Path.symm_mem hA) s))
    fun s => hlev _ (hA s)).trans (levelLoop_congr hc2 hlev ?_)
  exact (Path.HomotopicIn.assoc hac (Path.symm_mem hA) hA).trans
    (((Path.HomotopicIn.refl hac).hcomp (Path.HomotopicIn.symm_trans hA)).trans
      (Path.HomotopicIn.trans_refl hac))

/-- **The slides along the untwisted zigzag.** -/
theorem zigzag_slide (hD : Metric.ball (0 : ℂ) 4 ⊆ D) (hγD : ∀ t, γ t ∈ D)
    (hγ : ∀ t, 13 / 10 ≤ ‖γ t + 1‖) :
    ((levelLoop (1 / 20) (33 / 100) (lassoC (1 / 10))).trans
        (levelLoop (1 / 20) (2 / 5) (lassoA (1 / 10)))).HomotopicIn (offSpace D (zigzag 0 γ))
      ((levelLoop (1 / 20) (3 / 4) (lassoA (1 / 10))).trans
        (levelLoop (1 / 20) (1 / 8) (lassoA (1 / 10)))) ∧
    (levelLoop (1 / 20) (2 / 5) ((lassoA (1 / 10)).trans (lassoC (1 / 10)))).HomotopicIn
      (offSpace D (zigzag 0 γ))
      ((levelLoop (1 / 20) (1 / 8) (lassoA (1 / 10))).trans
        (levelLoop (1 / 20) (3 / 4) (lassoA (1 / 10)))) := by
  have hcol : ∀ h ∈ Icc (0 : ℝ) 1, ∀ y ∈ segment ℝ (1 / 20 : ℝ) h,
      ((-1 : ℂ), y) ∈ offSpace D (zigzag 0 γ) := fun h hh y hy =>
    column_mem hD hγD hγ le_rfl zero_le_one (segment_mem_Icc (by norm_num) hh hy)
  have hA := lassoA_mem (show (0 : ℝ) < 1 / 10 by norm_num) (by norm_num)
  have hC := lassoC_mem (show (0 : ℝ) < 1 / 10 by norm_num) (by norm_num)
  have hlev : ∀ w ∈ twoPunctured, (w, (2 / 5 : ℝ)) ∈ offSpace D (zigzag 0 γ) := fun w hw =>
    offSpace_mem hD (by linarith [(near_of_mem_closedBall hw.1).1]) (by norm_num)
      (avoid_level hw)
  have hdown : (levelLoop (1 / 20) (2 / 5) (lassoA (1 / 10))).HomotopicIn
      (offSpace D (zigzag 0 γ)) (levelLoop (1 / 20) (1 / 8) (lassoA (1 / 10))) := by
    have h := levelLoop_slide (c := (-1 : ℂ)) (h₀ := 1 / 20) (X := offSpace D (zigzag 0 γ))
      (L := fun _ => lassoA (1 / 10)) (H := fun v : I => 2 / 5 - 11 / 40 * (v : ℝ))
      (by fun_prop) (by fun_prop)
      (fun v => hcol _ ⟨by linarith [v.2.2], by linarith [v.2.1]⟩) fun v s => by
        have h0 := (hA s).2
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at h0
        exact offSpace_mem hD (by linarith [(near_of_mem_closedBall (hA s).1).1])
          ⟨by linarith [v.2.2], by linarith [v.2.1]⟩
          (avoid_low hγ h0.1 (lassoA_near s) (by linarith [v.2.1]))
    norm_num at h ⊢
    exact h
  have hup : ∀ a : ℝ, 33 / 100 ≤ a → a ≤ 2 / 5 →
      (levelLoop (1 / 20) a (lassoC (1 / 10))).HomotopicIn (offSpace D (zigzag 0 γ))
        (levelLoop (1 / 20) (3 / 4) (lassoA (1 / 10))) := by
    intro a ha ha'
    let H : I → ℝ := fun v => (1 - (v : ℝ)) * a + v * (3 / 4)
    have hH : ∀ v, H v ∈ Icc a (3 / 4) := fun v =>
      ⟨by simp only [H]; nlinarith [v.2.1, v.2.2], by simp only [H]; nlinarith [v.2.1, v.2.2]⟩
    let L : I → Path (-1 : ℂ) (-1) := fun v => ((lassoC (1 / 10)).map (continuous_slant.comp
      (Continuous.prodMk_right ((clamp (25 * H v - 43 / 4) : I) : ℝ)))).cast
        (slant_neg_one _).symm (slant_neg_one _).symm
    have hLc : Continuous fun z : I × I => L z.1 z.2 := by
      show Continuous fun z : I × I =>
        slant (clamp (25 * H z.1 - 43 / 4) : I) (lassoC (1 / 10) z.2)
      exact continuous_slant.comp ((show Continuous fun z : I × I =>
        ((clamp (25 * H z.1 - 43 / 4) : I) : ℝ) by fun_prop).prodMk (by fun_prop))
    have hslide : (levelLoop (1 / 20) (H 0) (L 0)).HomotopicIn (offSpace D (zigzag 0 γ))
        (levelLoop (1 / 20) (H 1) (L 1)) := by
      refine levelLoop_slide hLc (by fun_prop)
        (fun v => hcol _ ⟨by linarith [(hH v).1], by linarith [(hH v).2]⟩) fun v s => ?_
      obtain ⟨hCK, hC'⟩ := hC s
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hC'
      have hid : H v ≤ 21 / 50 → L v s = lassoC (1 / 10) s := fun e => by
        show slant _ _ = _
        rw [clamp_of_le_zero (by linarith)]
        exact slant_zero _
      refine offSpace_mem hD (norm_slant_lt (clamp _).2 hCK)
        ⟨by linarith [(hH v).1], by linarith [(hH v).2]⟩
        (avoid_high (by linarith [(hH v).1]) (fun r hr e => ?_)
        (fun e => by rw [hid e.le]; exact lassoC_above s)
        (fun e => by rw [hid e]; exact (near_of_mem_closedBall hCK).2) (fun r hr e => ?_)
        (fun e he => ?_))
      · rw [hid (by linarith [r.2.2]), band_apply, zero_smul] at e
        exact hC'.1 e.symm
      · rw [ret_apply, show 19 / 4 * (r : ℝ) - 3 = 25 * H v - 43 / 4 by linarith, ← slant_I] at e
        exact hC'.2 (slant_injective _ e).symm
      · have e1 : slant 1 Complex.I = 0 := by simp [slant_I]
        rw [show L v s = slant 1 (lassoC (1 / 10) s) by
          show slant _ _ = _
          rw [clamp_of_one_le (by linarith)]
          rfl] at he
        exact hC'.2 (slant_injective _ (he.trans e1.symm))
    have eL0 : L 0 = lassoC (1 / 10) := Path.ext (funext fun s => by
      show slant _ _ = _
      rw [show H 0 = a by simp [H], clamp_of_le_zero (by linarith)]
      exact slant_zero _)
    have eL1 : L 1 = ((lassoC (1 / 10)).map (continuous_slant.comp
        (Continuous.prodMk_right (1 : ℝ)))).cast (slant_neg_one 1).symm (slant_neg_one 1).symm :=
      Path.ext (funext fun s => by
        show slant _ _ = slant 1 _
        rw [show H 1 = 3 / 4 by simp [H], clamp_of_one_le (by norm_num)]
        rfl)
    rw [eL0, eL1, show H 0 = a by simp [H], show H 1 = 3 / 4 by simp [H]] at hslide
    refine hslide.trans (levelLoop_congr (hcol _ (by norm_num)) (fun w hw => ?_)
      slant_lassoC_homotopicIn)
    exact offSpace_mem hD (mem_ball_zero_iff.1 hw.1) (by norm_num)
      (avoid_high (by norm_num) (fun r hr => absurd hr (by linarith [r.2.2] :
          1 / 4 + 17 / 100 * (r : ℝ) < 3 / 4).ne)
        (fun e => absurd e (by norm_num)) (fun e => absurd e (by norm_num))
        (fun r hr => absurd hr (by linarith [r.2.2] : 31 / 100 + 19 / 100 * (r : ℝ) < 3 / 4).ne)
        fun _ => hw.2)
  refine ⟨(hup _ le_rfl (by norm_num)).hcomp hdown, ?_⟩
  refine (levelLoop_trans (hcol _ (by norm_num)) (fun s => hlev _ (hA s))
    fun s => hlev _ (hC s)).symm.trans ?_
  exact hdown.hcomp (hup _ (by norm_num) le_rfl)

end LinkHomotopy.Relation

end
