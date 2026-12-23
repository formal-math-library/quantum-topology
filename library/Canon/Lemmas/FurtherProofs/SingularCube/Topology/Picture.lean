/-
The picture of a crossing in the unit ball, continued by rays, as a graph over two lines.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.InstantonFloer.CubeExample.Surface

/-!
# The picture of a crossing, continued by rays

The two arcs of the crossing in the unit ball of `InstantonFloer.CubeExample` leave the ball along
the rays through the vertices of the tetrahedron.  Seen along the first axis the arcs with these
rays are the two diagonals of the plane, and their first coordinates are `h u` and `-h u` for a
positive smooth function `h`.

## Main definitions and results

* `FurtherProofs.SingularCube.longArcs`: the two arcs with the rays.
* `FurtherProofs.SingularCube.pictureHeight`: the function `h`.
* `FurtherProofs.SingularCube.mem_longArcs_iff`: the arcs as a graph.
-/

open Set Filter Topology
open scoped ContDiff
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- The two arcs of the crossing in the unit ball, continued by rays. -/
def longArcs : Set (EuclideanSpace ℝ (Fin 3)) := {p | ballEquation (0, p) = 0}

/-- Twice the square of the coordinate along an arc, as a function of the square of the distance
from the second axis. -/
private def spread (s : ℝ) : ℝ := s - bend (2 - s)

private theorem hasDerivAt_spread (s : ℝ) : HasDerivAt spread (1 + deriv bend (2 - s)) s := by
  have h1 : HasDerivAt (fun s : ℝ => 2 - s) (-1) s := (hasDerivAt_id s).const_sub 2
  have h2 := (contDiff_bend.differentiable (by simp) (2 - s)).hasDerivAt.comp s h1
  exact ((hasDerivAt_id s).sub h2).congr_deriv (by ring)

private theorem monotone_bend : Monotone bend := by
  intro u u' h
  rcases le_or_gt u (1 / 4) with hu | hu
  · rw [bend_of_le hu]
    exact bend_nonneg u'
  · exact mul_le_mul h (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.nonneg _) (by linarith)

private theorem deriv_bend_nonneg (u : ℝ) : 0 ≤ deriv bend u := monotone_bend.deriv_nonneg

private theorem deriv_spread_pos (s : ℝ) : 0 < deriv spread s := by
  rw [(hasDerivAt_spread s).deriv]
  linarith [deriv_bend_nonneg (2 - s)]

private theorem contDiff_spread : ContDiff ℝ ∞ spread :=
  contDiff_id.sub (contDiff_bend.comp (contDiff_const.sub contDiff_id))

private theorem surjective_spread : Function.Surjective spread := by
  refine contDiff_spread.continuous.surjective ?_ ?_
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop (7 / 4 : ℝ)] with s hs
    rw [spread, bend_of_le (by linarith), sub_zero, id]
  · refine (tendsto_atBot_add_const_right _ (-2) (tendsto_id.const_mul_atBot two_pos)).congr' ?_
    filter_upwards [eventually_le_atBot (1 : ℝ)] with s hs
    rw [spread, bend_of_ge (by linarith), id]
    ring

/-- The square of the distance from the second axis, as a function of the square of the
coordinate along an arc. -/
private def gather (b : ℝ) : ℝ :=
  (MonotoneInterpolation.homeomorph spread deriv_spread_pos surjective_spread).symm (2 * b)

private theorem spread_gather (b : ℝ) : spread (gather b) = 2 * b :=
  (MonotoneInterpolation.homeomorph spread deriv_spread_pos surjective_spread).apply_symm_apply _

private theorem gather_eq_iff {b s : ℝ} : gather b = s ↔ 2 * b = spread s := by
  rw [gather, Homeomorph.symm_apply_eq]
  rfl

private theorem gather_sub (b : ℝ) : gather b - b = b + bend (2 - gather b) := by
  have := spread_gather b
  rw [spread] at this
  linarith

private theorem gather_sub_pos {b : ℝ} (hb : 0 ≤ b) : 0 < gather b - b := by
  have h := gather_sub b
  rcases hb.eq_or_lt with rfl | h0
  · refine lt_of_le_of_ne (by linarith [bend_nonneg (2 - gather 0)]) fun h1 => ?_
    have h2 : gather 0 = 0 := by linarith
    rw [h2, bend_of_ge (by norm_num)] at h
    norm_num at h
  · linarith [bend_nonneg (2 - gather b)]

/-- The first coordinate of the upper arc over the point `(u, u)`. -/
def pictureHeight (u : ℝ) : ℝ := (√3)⁻¹ * √(gather (3 * u ^ 2) - 3 * u ^ 2)

/-- The upper arc lies above. -/
theorem pictureHeight_pos (u : ℝ) : 0 < pictureHeight u :=
  mul_pos (by positivity) (Real.sqrt_pos.2 (gather_sub_pos (by positivity)))

private theorem contDiff_gather : ContDiff ℝ ∞ gather :=
  (MonotoneInterpolation.contDiff_homeomorph_symm contDiff_spread deriv_spread_pos
    surjective_spread).comp (contDiff_const.mul contDiff_id)

/-- The height of the upper arc is smooth. -/
theorem contDiff_pictureHeight : ContDiff ℝ ∞ pictureHeight := by
  refine contDiff_const.mul (contDiff_iff_contDiffAt.2 fun u => ?_)
  exact (((contDiff_gather.comp (contDiff_const.mul (contDiff_id.pow 2))).sub
    (contDiff_const.mul (contDiff_id.pow 2))).contDiffAt).sqrt (gather_sub_pos (by positivity)).ne'

/-- The square of the height of the upper arc. -/
private theorem sq_pictureHeight (u : ℝ) :
    3 * pictureHeight u ^ 2 = gather (3 * u ^ 2) - 3 * u ^ 2 := by
  rw [pictureHeight, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (gather_sub_pos (by positivity)).le]
  ring

/-- The square of the height and the bend. -/
private theorem three_mul_sq_pictureHeight (u : ℝ) :
    3 * pictureHeight u ^ 2 = 3 * u ^ 2 + bend (2 - gather (3 * u ^ 2)) := by
  rw [sq_pictureHeight, gather_sub]

/-- The height of the upper arc is an even function. -/
theorem pictureHeight_neg (u : ℝ) : pictureHeight (-u) = pictureHeight u := by
  rw [pictureHeight, neg_sq, pictureHeight]

/-- The upper arc lies above the two lines. -/
theorem abs_le_pictureHeight (u : ℝ) : |u| ≤ pictureHeight u := by
  have h1 := three_mul_sq_pictureHeight u
  have h2 := bend_nonneg (2 - gather (3 * u ^ 2))
  exact abs_le_of_sq_le_sq (by linarith) (pictureHeight_pos u).le

/-- Outside the inscribed square the upper arc runs along the two lines. -/
theorem pictureHeight_eq_abs {u : ℝ} (hu : (√3)⁻¹ ≤ |u|) : pictureHeight u = |u| := by
  have h1 : 1 ≤ 3 * u ^ 2 := by
    have h2 := pow_le_pow_left₀ (by positivity) hu 2
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs] at h2
    linarith
  have h2 : 2 ≤ gather (3 * u ^ 2) := by
    refine (strictMono_of_deriv_pos deriv_spread_pos).le_iff_le.1 ?_
    rw [spread_gather, spread, sub_self, bend_of_le (by norm_num)]
    linarith
  have h3 := three_mul_sq_pictureHeight u
  rw [bend_of_le (by linarith), add_zero, ← sq_abs u] at h3
  exact (sq_eq_sq₀ (pictureHeight_pos u).le (abs_nonneg u)).1 (by linarith)

/-- The upper arc has height at least one half. -/
theorem one_le_four_mul_sq_pictureHeight (u : ℝ) : 1 ≤ 4 * pictureHeight u ^ 2 := by
  have h1 := three_mul_sq_pictureHeight u
  have h2 := sq_pictureHeight u
  rcases le_or_gt (3 / 2) (gather (3 * u ^ 2)) with h | h
  · linarith [bend_nonneg (2 - gather (3 * u ^ 2))]
  · rw [bend_of_ge (by linarith)] at h1
    linarith

/-- The square of the height changes at most as much as the square of the coordinate. -/
theorem abs_sq_pictureHeight_sub_le (u v : ℝ) :
    |pictureHeight u ^ 2 - pictureHeight v ^ 2| ≤ |u ^ 2 - v ^ 2| := by
  wlog h : v ^ 2 ≤ u ^ 2 generalizing u v
  · rw [abs_sub_comm, abs_sub_comm (u ^ 2)]
    exact this v u (le_of_not_ge h)
  have hg : gather (3 * v ^ 2) ≤ gather (3 * u ^ 2) := by
    refine (strictMono_of_deriv_pos deriv_spread_pos).le_iff_le.1 ?_
    rw [spread_gather, spread_gather]
    linarith
  have hb := monotone_bend (sub_le_sub_left hg 2)
  rw [abs_of_nonneg (sub_nonneg.2 h), abs_le]
  constructor
  · linarith [sq_pictureHeight u, sq_pictureHeight v]
  · linarith [three_mul_sq_pictureHeight u, three_mul_sq_pictureHeight v]

/-- The height of the upper arc has slopes at most one. -/
theorem abs_deriv_pictureHeight_le (u : ℝ) : |deriv pictureHeight u| ≤ 1 := by
  have h1 : HasDerivAt (fun u : ℝ => 3 * u ^ 2) (6 * u) u :=
    ((hasDerivAt_pow 2 u).const_mul 3).congr_deriv (by simp; ring)
  have h2 := (contDiff_gather.differentiable (by simp) (3 * u ^ 2)).hasDerivAt.comp u h1
  have h3 := (contDiff_pictureHeight.differentiable (by simp) u).hasDerivAt
  -- the two relations between height, distance and coordinate, differentiated
  have h4 := (((hasDerivAt_spread _).comp u h2).congr_of_eventuallyEq
    (.of_forall fun v => (spread_gather (3 * v ^ 2)).symm)).unique (h1.const_mul 2)
  have h5 := (((h3.pow 2).const_mul 3).congr_of_eventuallyEq
    (.of_forall fun v => (sq_pictureHeight v).symm)).unique (h2.sub h1)
  have h6 := deriv_bend_nonneg (2 - gather (3 * u ^ 2))
  have h7 := pictureHeight_pos u
  have h8 := sq_le_sq' (neg_le_of_abs_le (abs_le_pictureHeight u))
    (le_of_abs_le (abs_le_pictureHeight u))
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h4 h5
  set b := deriv bend (2 - gather (3 * u ^ 2))
  set g := deriv gather (3 * u ^ 2) * (6 * u)
  set h := pictureHeight u
  set h' := deriv pictureHeight u
  have h9 : (1 + b) * (h * h') = u * (1 - b) := by linear_combination (1 + b) / 6 * h5 + h4 / 6
  have h10 : (h * (1 + b)) ^ 2 * h' ^ 2 ≤ (h * (1 + b)) ^ 2 * 1 := by
    have : (h * (1 + b)) ^ 2 * h' ^ 2 = u ^ 2 * (1 - b) ^ 2 := by
      linear_combination ((1 + b) * (h * h') + u * (1 - b)) * h9
    nlinarith [mul_nonneg h6 (sq_nonneg u), mul_nonneg (sq_nonneg (1 + b)) (sub_nonneg.2 h8)]
  exact (sq_le_one_iff_abs_le_one _).1 (le_of_mul_le_mul_left h10 (by positivity))

/-- **The arcs as a graph.**  The upper arc lies over the diagonal, the lower one over the other
diagonal. -/
theorem mem_longArcs_iff (p : EuclideanSpace ℝ (Fin 3)) : p ∈ longArcs ↔
    (p 1 = p 2 ∧ p 0 = pictureHeight (p 2)) ∨ (p 1 = -p 2 ∧ p 0 = -pictureHeight (p 2)) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos := pictureHeight_pos (p 2)
  have e : p ∈ longArcs ↔
      p 0 ^ 2 = pictureHeight (p 2) ^ 2 ∧ p 1 ^ 2 = p 2 ^ 2 ∧ 0 ≤ p 0 * p 1 * p 2 := by
    rw [longArcs, mem_ofPred_eq, ballEquation, saddleEquation_eq_zero_iff_first (by norm_num)]
    simp only [radSq, PiLp.smul_apply, smul_eq_mul, mul_pow, h3]
    refine and_congr ?_ (and_congr (by constructor <;> intro h <;> linarith) ?_)
    · have h1 : p 0 ^ 2 = pictureHeight (p 2) ^ 2 ↔
          gather (3 * p 2 ^ 2) = 3 * p 0 ^ 2 + 3 * p 2 ^ 2 := by
        have := sq_pictureHeight (p 2)
        constructor <;> intro h <;> linarith
      rw [h1, gather_eq_iff, spread]
      constructor <;> intro h <;> linarith
    · have h2 : √3 * p 0 * (√3 * p 1) * (√3 * p 2) = √3 * 3 * (p 0 * p 1 * p 2) := by
        linear_combination (√3 * p 0 * p 1 * p 2) * h3
      rw [h2]
      exact mul_nonneg_iff_of_pos_left (by positivity)
  rw [e]
  constructor
  · rintro ⟨h0, h1, h2⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h0 with h0 | h0 <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h1 | h1
    · exact Or.inl ⟨h1, h0⟩
    · refine Or.inl ⟨?_, h0⟩
      have : p 2 = 0 := by
        by_contra hne
        rw [h0, h1] at h2
        nlinarith [mul_pos hpos (sq_pos_of_ne_zero hne)]
      rw [h1, this, neg_zero]
    · refine Or.inr ⟨?_, h0⟩
      have : p 2 = 0 := by
        by_contra hne
        rw [h0, h1] at h2
        nlinarith [mul_pos hpos (sq_pos_of_ne_zero hne)]
      rw [h1, this, neg_zero]
    · exact Or.inr ⟨h1, h0⟩
  · rintro (⟨h1, h0⟩ | ⟨h1, h0⟩) <;> rw [h0, h1]
    · refine ⟨rfl, rfl, ?_⟩
      rw [mul_assoc]
      exact mul_nonneg hpos.le (mul_self_nonneg _)
    · refine ⟨neg_sq _, neg_sq _, ?_⟩
      rw [neg_mul_neg, mul_assoc]
      exact mul_nonneg hpos.le (mul_self_nonneg _)

/-- **The arcs in the ball.**  A point of the arcs lies in the closed unit ball exactly when it
lies over the inscribed square. -/
theorem norm_le_one_iff_of_mem_longArcs {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ longArcs) :
    ‖p‖ ≤ 1 ↔ |p 2| ≤ (√3)⁻¹ := by
  have h1 : p 0 ^ 2 = pictureHeight (p 2) ^ 2 ∧ p 1 ^ 2 = p 2 ^ 2 := by
    rcases (mem_longArcs_iff p).1 hp with ⟨h1, h0⟩ | ⟨h1, h0⟩ <;> rw [h0, h1] <;> simp
  have hn : 3 * ‖p‖ ^ 2 = gather (3 * p 2 ^ 2) + 3 * p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [sq_pictureHeight (p 2), h1.1, h1.2]
  have hs : |p 2| ≤ (√3)⁻¹ ↔ 3 * p 2 ^ 2 ≤ 1 := by
    rw [← abs_of_pos (by positivity : 0 < (√3)⁻¹), ← sq_le_sq, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    constructor <;> intro h <;> linarith
  have hm : StrictMono spread := strictMono_of_deriv_pos deriv_spread_pos
  have h2 : spread 2 = 2 := by rw [spread, sub_self, bend_of_le (by norm_num), sub_zero]
  have hg := spread_gather (3 * p 2 ^ 2)
  rw [hs, ← sq_le_one_iff₀ (norm_nonneg p)]
  constructor
  · intro h
    by_contra hlt
    have : 2 < gather (3 * p 2 ^ 2) := hm.lt_iff_lt.1 (by rw [hg, h2]; linarith)
    linarith
  · intro h
    have : gather (3 * p 2 ^ 2) ≤ 2 := hm.le_iff_le.1 (by rw [hg, h2]; linarith)
    linarith

end FurtherProofs.SingularCube
