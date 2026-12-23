/-
Coordinates of space in which the smoothings of a crossing end in two vertical lines.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingChart

/-!
# Coordinates round a crossing

The model of a crossing consists of two straight lines, one of them raised over the other, and its
smoothings of pairs of arcs.  The coordinates here carry one smoothing to two upright lines at
given places.  The strands of the crossing and the arcs of the other smoothing go to curves which
end in these lines.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.armWidth`: the distance of the arcs of a smoothing.
* `FurtherTheorems.GraphLikeBasis.armPlace`: the places between the two lines and beside them.
* `FurtherTheorems.GraphLikeBasis.crossMap`: the coordinates.
* `FurtherTheorems.GraphLikeBasis.turnbackLines`: the strands of a cable, two of which turn back.

## Main results

* `FurtherTheorems.GraphLikeBasis.preserves_crossMap`
-/

noncomputable section

open Function Set Real
open Canon.Skein (bend)
open Canon.Skein.LineKink (Space)
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.GraphLikeBasis

/-! ### The arcs of a smoothing -/

/-- The distance of the two arcs of a smoothing at the height `u` along them. -/
def armWidth (u : ℝ) : ℝ := √(u ^ 2 + 4 * bend (u ^ 2))

private theorem bend_facts (s : ℝ) :
    0 ≤ bend s ∧ bend s ≤ 1 / 16 ∧ (s < 1 / 4 → 0 < bend s) ∧ (1 / 4 ≤ s → bend s = 0) := by
  refine ⟨div_nonneg (smoothTransition.nonneg _) (by norm_num),
    div_le_div_of_nonneg_right (smoothTransition.le_one _) (by norm_num),
    fun h => div_pos (smoothTransition.pos_of_pos (by linarith)) (by norm_num), fun h => ?_⟩
  simp [bend, smoothTransition.zero_of_nonpos (show 1 - 4 * s ≤ 0 by linarith)]

theorem bend_pos_of_abs_lt {u : ℝ} (hu : |u| < 1 / 2) : 0 < bend (u ^ 2) :=
  (bend_facts _).2.2.1 (by rw [← sq_abs]; nlinarith [abs_nonneg u])

theorem bend_of_le_abs {u : ℝ} (hu : 1 / 2 ≤ |u|) : bend (u ^ 2) = 0 :=
  (bend_facts _).2.2.2 (by rw [← sq_abs]; nlinarith)

theorem abs_bend_lt_one (s : ℝ) : |bend s| < 1 := by
  obtain ⟨h1, h2, -⟩ := bend_facts s
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem contDiff_bend_sq : ContDiff ℝ ∞ fun u : ℝ => bend (u ^ 2) := by
  unfold bend
  exact (smoothTransition.contDiff.comp (by fun_prop)).div_const _

theorem armWidth_sq (u : ℝ) : armWidth u ^ 2 = u ^ 2 + 4 * bend (u ^ 2) :=
  sq_sqrt (by have := (bend_facts (u ^ 2)).1; positivity)

theorem armWidth_pos (u : ℝ) : 0 < armWidth u := by
  refine sqrt_pos.2 ?_
  rcases lt_or_ge |u| (1 / 2) with h | h
  · have := bend_pos_of_abs_lt h
    positivity
  · rw [bend_of_le_abs h, ← sq_abs]
    nlinarith

theorem abs_le_armWidth (u : ℝ) : |u| ≤ armWidth u := by
  refine abs_le_of_sq_le_sq ?_ (armWidth_pos u).le
  rw [armWidth_sq]
  linarith [(bend_facts (u ^ 2)).1]

theorem armWidth_of_le_abs {u : ℝ} (hu : 1 / 2 ≤ |u|) : armWidth u = |u| := by
  rw [armWidth, bend_of_le_abs hu, mul_zero, add_zero, sqrt_sq_eq_abs]

theorem armWidth_le (u : ℝ) : armWidth u ≤ |u| + 1 / 2 := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [armWidth_sq, add_sq, sq_abs]
  nlinarith [(bend_facts (u ^ 2)).2.1, abs_nonneg u]

theorem armWidth_neg (u : ℝ) : armWidth (-u) = armWidth u := by simp [armWidth]

theorem armWidth_abs (u : ℝ) : armWidth |u| = armWidth u := by simp [armWidth]

theorem contDiff_armWidth : ContDiff ℝ ∞ armWidth :=
  ((contDiff_id.pow 2).add (contDiff_const.mul contDiff_bend_sq)).sqrt fun u => by
    have := pow_pos (armWidth_pos u) 2
    rw [armWidth_sq] at this
    exact this.ne'

/-! ### The places -/

/-- The places on an axis, with `-1` at `x` and `1` at `y`, all less than `y - x` from the middle
of `x` and `y`. -/
def armPlace (x y a : ℝ) : ℝ := (x + y) / 2 + (y - x) / 2 * (4 / π * arctan a)

variable {x y : ℝ}

theorem armPlace_one : armPlace x y 1 = y := by
  rw [armPlace, arctan_one]
  field_simp
  ring

theorem armPlace_neg_one : armPlace x y (-1) = x := by
  rw [armPlace, arctan_neg, arctan_one]
  field_simp
  ring

theorem strictMono_armPlace (h : x < y) : StrictMono (armPlace x y) := fun a b hab => by
  have h1 : 0 < (y - x) / 2 := by linarith
  have h2 : 0 < 4 / π := by positivity
  unfold armPlace
  gcongr

theorem abs_armPlace_sub_lt (h : x < y) (a : ℝ) : |armPlace x y a - (x + y) / 2| < y - x := by
  have h1 : 0 < (y - x) / 2 := by linarith
  have h2 : |4 / π * arctan a| < 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / π)]
    calc 4 / π * |arctan a| < 4 / π * (π / 2) := by
          gcongr
          exact abs_lt.2 ⟨neg_pi_div_two_lt_arctan a, arctan_lt_pi_div_two a⟩
      _ = 2 := by field_simp; norm_num
  rw [armPlace, add_sub_cancel_left, abs_mul, abs_of_pos h1]
  calc (y - x) / 2 * |4 / π * arctan a| < (y - x) / 2 * 2 := by gcongr
    _ = y - x := by ring

theorem contDiff_armPlace : ContDiff ℝ ∞ (armPlace x y) :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.mul contDiff_arctan))

theorem hasDerivAt_armPlace (h : x < y) (a : ℝ) : ∃ D, 0 < D ∧ HasDerivAt (armPlace x y) D a := by
  refine ⟨(y - x) / 2 * (4 / π * (1 / (1 + a ^ 2))), ?_,
    (((hasDerivAt_arctan a).const_mul _).const_mul _).const_add _⟩
  have : 0 < y - x := by linarith
  positivity

/-! ### The coordinates -/

/-- Coordinates of space with the crossing of two strands at the level `7 / 2`: the first two axes
cross diagonally, and the vertical direction stays so. -/
def crossMap (x y : ℝ) (p : Space) : Space :=
  !₂[armPlace x y ((p 0 - p 1) / armWidth (p 0 + p 1)), 7 / 2 + (p 0 + p 1), p 2]

theorem contDiff_crossMap : ContDiff ℝ ∞ (crossMap x y) := by
  have h : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : Space => p k := fun k =>
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_armPlace.comp (((h 0).sub (h 1)).div (contDiff_armWidth.comp ((h 0).add (h 1)))
      fun p => (armWidth_pos _).ne')
  · exact contDiff_const.add ((h 0).add (h 1))
  · exact h 2

theorem injective_crossMap (h : x < y) : Injective (crossMap x y) := fun p q e => by
  have e0 := congrArg (fun v : Space => v 0) e
  have e1 : 7 / 2 + (p 0 + p 1) = 7 / 2 + (q 0 + q 1) := congrArg (fun v : Space => v 1) e
  have e2 : crossMap x y p 2 = crossMap x y q 2 := congrArg (fun v : Space => v 2) e
  have hs := add_left_cancel e1
  have e3 := (strictMono_armPlace h).injective e0
  rw [hs, div_left_inj' (armWidth_pos _).ne'] at e3
  ext k
  fin_cases k
  exacts [show p 0 = q 0 by linarith, show p 1 = q 1 by linarith, e2]

/-- The vertical direction stays so. -/
theorem fderiv_crossMap_vertical (p : Space) :
    fderiv ℝ (crossMap x y) p Canon.Skein.vertical = Canon.Skein.vertical := by
  have hl : ∀ q : Space, HasDerivAt (fun t : ℝ => q + t • Canon.Skein.vertical)
      Canon.Skein.vertical 0 := fun q => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Canon.Skein.vertical).const_add q
  have h := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    ((contDiff_crossMap (x := x) (y := y)).differentiable (by simp) p).hasFDerivAt (hl p) (by simp)
  refine h.unique ((hl (crossMap x y p)).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun t => ?_))
  ext k
  fin_cases k <;> simp [crossMap, Canon.Skein.vertical]

/-- The coordinates preserve the orientation. -/
theorem preserves_crossMap (h : x < y) : (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.Orientation.euclidean 3) (crossMap x y) := by
  intro p
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hd := (contDiff_crossMap (x := x) (y := y)).differentiable (by simp) p
  have hi : ∀ (k : Fin 3) (D : Space →L[ℝ] ℝ) (v : Space),
      HasFDerivAt (fun z => crossMap x y z k) D p → fderiv ℝ (crossMap x y) p v k = D v :=
    fun k D v hD => congrArg (fun T : Space →L[ℝ] ℝ => T v)
      (((EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasFDerivAt.comp p hd.hasFDerivAt).unique hD)
  have hp : ∀ k : Fin 3, HasFDerivAt (fun p : Space => p k)
      (EuclideanSpace.proj k : Space →L[ℝ] ℝ) p := fun k =>
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasFDerivAt
  have h1 : ∀ v : Space, fderiv ℝ (crossMap x y) p v 1 = v 0 + v 1 := fun v =>
    hi 1 _ v (((hp 0).add (hp 1)).const_add _)
  have h2 : ∀ v : Space, fderiv ℝ (crossMap x y) p v 2 = v 2 := fun v =>
    hi 2 _ v (hp 2)
  -- the first coordinate grows with the difference of the first two ones
  set u : Space := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 with hu
  have h0 : 0 < fderiv ℝ (crossMap x y) p u 0 := by
    obtain ⟨D, hD, hD'⟩ := hasDerivAt_armPlace h ((p 0 - p 1) / armWidth (p 0 + p 1))
    have hl : HasDerivAt (fun t : ℝ => (p 0 - p 1 + 2 * t) / armWidth (p 0 + p 1))
        (2 / armWidth (p 0 + p 1)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (p 0 - p 1)).div_const
        (armWidth (p 0 + p 1))
    have hc := HasDerivAt.comp_of_eq (0 : ℝ) hD' hl (by simp)
    have hline : HasDerivAt (fun t : ℝ => p + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
    have hc' := ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd.hasFDerivAt hline (by simp)))
    have e : (fun t : ℝ => crossMap x y (p + t • u) 0) =
        fun t => armPlace x y ((p 0 - p 1 + 2 * t) / armWidth (p 0 + p 1)) := by
      funext t
      simp only [crossMap, hu]
      simp
      ring_nf
    have := hc'.unique (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun e)))
    rw [show fderiv ℝ (crossMap x y) p u 0 = _ from this]
    have := armWidth_pos (p 0 + p 1)
    positivity
  rw [hu, map_sub] at h0
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, h1, h2]
  simpa using h0

/-! ### The other smoothing -/

/-- The middle lines of the strands of a cable of `n`, of which `k` and `k'` turn back: below and
above the level `7 / 2` an arc joins their lines. -/
def turnbackLines (n : ℕ) (k k' : Fin n) : Set (ℝ × ℝ) :=
  {z | z.2 ∈ Icc (-24 : ℝ) 24 ∧ ((∃ r, r ≠ k ∧ r ≠ k' ∧ z.1 = GilmerMasbaum.strandPlace n r 0) ∨
    ∃ τ, |z.2 - 7 / 2| = armWidth τ ∧ z.1 = armPlace (GilmerMasbaum.strandPlace n k 0)
      (GilmerMasbaum.strandPlace n k' 0) (τ / armWidth (armWidth τ)))}

end FurtherTheorems.GraphLikeBasis
