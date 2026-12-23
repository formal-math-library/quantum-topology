/-
A map of four-space that folds a half-plane.
-/
import Canon.Lemmas.Links3.FourManifold.RadialTurn
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# A folded half-plane

In four-space with the coordinates `((t, u, v), r)` the part above `r = -1 / 2` of a spherical
shell about each point `((t, 0, 0), -1 / 2)` is turned in the direction of `u`, so far that a point
of the half-plane `u = v = 0`, `r ≤ 0` comes to lie on another one.  The map is a local
diffeomorphism along the half-plane.

## Main definitions and results

* `Published3.FourManifold.foldedDisc`: the map.
* `Published3.FourManifold.isLocalDiffeomorphAt_foldedDisc`
-/

open Real
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published3.FourManifold

/-- The angle of the turn at the position `t` and the square `s` of the radius. -/
def foldAngle (t s : ℝ) : ℝ :=
  π * (smoothTransition (1 + t) * smoothTransition (1 - t) *
    (smoothTransition (32 * s - 1) * smoothTransition (2 - 16 * s)))

theorem foldAngle_of_abs {t : ℝ} (ht : 1 ≤ |t|) (s : ℝ) : foldAngle t s = 0 := by
  rcases le_abs'.1 ht with h | h
  · simp [foldAngle, smoothTransition.zero_of_nonpos (show 1 + t ≤ 0 by linarith)]
  · simp [foldAngle, smoothTransition.zero_of_nonpos (show 1 - t ≤ 0 by linarith)]

theorem foldAngle_of_le {s : ℝ} (hs : s ≤ 1 / 32) (t : ℝ) : foldAngle t s = 0 := by
  simp [foldAngle, smoothTransition.zero_of_nonpos (show 32 * s - 1 ≤ 0 by linarith)]

theorem foldAngle_of_ge {s : ℝ} (hs : 1 / 8 ≤ s) (t : ℝ) : foldAngle t s = 0 := by
  simp [foldAngle, smoothTransition.zero_of_nonpos (show 2 - 16 * s ≤ 0 by linarith)]

theorem foldAngle_zero : foldAngle 0 (1 / 16) = π := by
  rw [foldAngle, smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 1 + 0),
    smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 1 - 0),
    smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 32 * (1 / 16) - 1),
    smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 - 16 * (1 / 16))]
  ring

/-- The square of the distance from the centre. -/
def foldRadius (z : (ℝ × ℝ × ℝ) × ℝ) : ℝ := z.1.2.1 ^ 2 + (z.2 + 1 / 2) ^ 2 + z.1.2.2 ^ 2

/-- The turn of the spherical shells, `σ` times. -/
def foldTurn (σ : ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  let y := planeTurn (σ * foldAngle z.1.1 (foldRadius z)) (z.1.2.1, z.2 + 1 / 2)
  ((z.1.1, y.1, z.1.2.2), y.2 - 1 / 2)

/-- The turn keeps the radius. -/
theorem foldRadius_foldTurn (σ : ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) :
    foldRadius (foldTurn σ z) = foldRadius z := by
  have h := sq_planeTurn (σ * foldAngle z.1.1 (foldRadius z)) (z.1.2.1, z.2 + 1 / 2)
  simp only [foldRadius, foldTurn, sub_add_cancel] at h ⊢
  linarith

/-- The opposite turn is the inverse. -/
theorem foldTurn_neg_foldTurn (σ : ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) : foldTurn (-σ) (foldTurn σ z) = z := by
  have h : planeTurn (-σ * foldAngle z.1.1 (foldRadius z))
      (planeTurn (σ * foldAngle z.1.1 (foldRadius z)) (z.1.2.1, z.2 + 1 / 2)) =
        (z.1.2.1, z.2 + 1 / 2) := by
    rw [planeTurn_planeTurn, neg_mul, neg_add_cancel, planeTurn_zero]
  rw [foldTurn, foldRadius_foldTurn]
  simp only [foldTurn, sub_add_cancel, Prod.mk.eta, h]
  simp

/-- The turn is smooth. -/
theorem contDiff_foldTurn (σ : ℝ) : ContDiff ℝ ∞ (foldTurn σ) := by
  have h := smoothTransition.contDiff (n := ⊤)
  have hα : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ => foldAngle z.1.1 (foldRadius z) := by
    unfold foldAngle foldRadius
    exact contDiff_const.mul (((h.comp (by fun_prop)).mul (h.comp (by fun_prop))).mul
      ((h.comp (by fun_prop)).mul (h.comp (by fun_prop))))
  unfold foldTurn planeTurn
  fun_prop

/-- The turn as a diffeomorphism. -/
def foldTurnDiffeomorph : ((ℝ × ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ × ℝ) × ℝ) where
  toFun := foldTurn 1
  invFun := foldTurn (-1)
  left_inv := foldTurn_neg_foldTurn 1
  right_inv z := by simpa using foldTurn_neg_foldTurn (-1) z
  contMDiff_toFun := (contDiff_foldTurn 1).contMDiff
  contMDiff_invFun := (contDiff_foldTurn (-1)).contMDiff

/-- Where the angle vanishes, nothing happens. -/
theorem foldTurn_of_eq_zero {z : (ℝ × ℝ × ℝ) × ℝ} (h : foldAngle z.1.1 (foldRadius z) = 0) :
    foldTurn 1 z = z := by
  simp [foldTurn, h, planeTurn_zero]

/-- The turn is made only above `r = -1 / 2`. The map is an example of one that is a local
diffeomorphism along the half-plane `u = v = 0`, `r ≤ 0`, but not injective on it; away from the
half-plane it jumps at `r = -1 / 2`. -/
def foldedDisc (z : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  if z.2 ≤ -1 / 2 then z else foldTurn 1 z

/-- Where the angle vanishes, nothing happens. -/
theorem foldedDisc_of_eq_zero {z : (ℝ × ℝ × ℝ) × ℝ} (h : foldAngle z.1.1 (foldRadius z) = 0) :
    foldedDisc z = z := by
  rw [foldedDisc, foldTurn_of_eq_zero h, ite_self]

/-- Near the edge nothing happens. -/
theorem eventually_foldedDisc_eq (t : ℝ) :
    ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 ((t, 0, 0), 0), foldedDisc z = z := by
  have h : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 ((t, 0, 0), 0), 1 / 8 < foldRadius z :=
    (isOpen_lt continuous_const (by unfold foldRadius; fun_prop)).mem_nhds
      (by norm_num [foldRadius])
  filter_upwards [h] with z hz using foldedDisc_of_eq_zero (foldAngle_of_ge hz.le _)

/-- Two points of the half-plane go to one. -/
theorem foldedDisc_eq : foldedDisc ((0, 0, 0), -1 / 4) = foldedDisc ((0, 0, 0), -3 / 4) := by
  have h : foldRadius ((0, 0, 0), -1 / 4) = 1 / 16 := by norm_num [foldRadius]
  rw [foldedDisc, foldedDisc, if_neg (by norm_num), if_pos (by norm_num), foldTurn, h,
    foldAngle_zero]
  simp only [planeTurn, one_mul, cos_pi, sin_pi]
  norm_num

/-- A map that agrees near a point with a diffeomorphism is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : E ≃ₘ[ℝ] E) {f : E → E} {x : E} (h : f =ᶠ[𝓝 x] D) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [h.eventuallyEq_nhds] with y hy using
      D.contMDiff.contMDiffAt.congr_of_eventuallyEq hy
  · rw [h.mfderiv_eq]
    exact (D.mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- The map is a local diffeomorphism along the half-plane. -/
theorem isLocalDiffeomorphAt_foldedDisc (t r : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) ∞ foldedDisc
      ((t, 0, 0), r) := by
  rcases lt_trichotomy r (-1 / 2) with hr | rfl | hr
  · refine isLocalDiffeomorphAt_of_eventuallyEq (Diffeomorph.refl _ _ _) ?_
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hr] with z hz
      using if_pos (le_of_lt hz)
  · refine isLocalDiffeomorphAt_of_eventuallyEq (Diffeomorph.refl _ _ _) ?_
    have h : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 ((t, 0, 0), -1 / 2), foldRadius z < 1 / 32 :=
      (isOpen_lt (by unfold foldRadius; fun_prop) continuous_const).mem_nhds
        (by norm_num [foldRadius])
    filter_upwards [h] with z hz using foldedDisc_of_eq_zero (foldAngle_of_le hz.le _)
  · refine isLocalDiffeomorphAt_of_eventuallyEq foldTurnDiffeomorph ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hr] with z hz
      using if_neg (not_le.2 hz)

end Published3.FourManifold
