import Canon.Lemmas.Hyperbolic.ConvexRegionVolume
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.Reflection.TileLocallyFinite
import Canon.Lemmas.Links3.Proofs.Hyperbolic.OrientedPlane

/-!
# Locally finite families of planes

A right-angled family of planes is called locally finite in the proofs if at every point only
finitely many of the functions of the planes are bounded by a given number.  This says that the
planes form a locally finite family of sets, in the sense of Mathlib's `LocallyFinite`.

## Main results

* `isLocallyFinite_iff`: the two notions agree.
-/

open Set Metric Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.Geodesic

namespace Published3.Links.LocallyFinitePlanes

/-- A plane has a point whose distance to a given point `c` is at most the absolute value of the
function of the plane at `c`. -/
theorem exists_value_eq_zero (u : Wall) (c : UpperHalfSpace) :
    ∃ x, u.value x = 0 ∧ dist x c ≤ |u.value c| := by
  obtain ⟨g, ⟨p, hp, hc⟩, ⟨q, hq, hr⟩⟩ := exists_image_axis_mem_mem c (u.refl c)
  obtain ⟨a, rfl⟩ : p ∈ range axisPoint := by rw [range_axisPoint]; exact hp
  obtain ⟨b, rfl⟩ : q ∈ range axisPoint := by rw [range_axisPoint]; exact hq
  have hγ : Isometry fun s => g • axisPoint s :=
    Isometry.of_dist_eq fun s s' => by rw [dist_smul, dist_axisPoint, Real.dist_eq]
  have h0 : (0 : ℝ) ∈ uIcc (u.value (g • axisPoint a)) (u.value (g • axisPoint b)) := by
    rw [show g • axisPoint b = u.refl c from hr, show g • axisPoint a = c from hc,
      u.value_refl_self, mem_uIcc]
    rcases le_total 0 (u.value c) with h | h
    · exact Or.inr ⟨by linarith, h⟩
    · exact Or.inl ⟨h, by linarith⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc
    (u.continuous_value.comp hγ.continuous).continuousOn h0
  have h1 : dist (u.refl c) c = |b - a| := by
    rw [← hr, ← hc]
    exact (hγ.dist_eq b a).trans (Real.dist_eq b a)
  have h2 := one_add_sq_div_two_le_cosh (dist_nonneg (x := u.refl c) (y := c))
  rw [Wall.cosh_dist_refl, dist_self, Real.cosh_zero] at h2
  refine ⟨g • axisPoint s, hs0, ?_⟩
  calc dist (g • axisPoint s) c = |s - a| := by
        rw [← hc]
        exact (hγ.dist_eq s a).trans (Real.dist_eq s a)
    _ ≤ dist (u.refl c) c := (abs_sub_left_of_mem_uIcc hs).trans_eq h1.symm
    _ ≤ |u.value c| := (le_abs_self _).trans (sq_le_sq.1 (by nlinarith))

/-- **Local finiteness.**  A right-angled family of planes is locally finite if and only if its
planes are a locally finite family of sets. -/
theorem isLocallyFinite_iff {ι : Type*} (P : RightAngledWalls ι) :
    P.IsLocallyFinite ↔
      LocallyFinite fun i => {p | (OrientedPlane.planeEquiv (P.wall i)).side p = 0} := by
  have h : ∀ i p, (OrientedPlane.planeEquiv (P.wall i)).side p = 0 ↔ (P.wall i).value p = 0 :=
    fun i p => by rw [OrientedPlane.value_eq, mul_eq_zero_iff_left two_ne_zero]
  simp only [h]
  refine ⟨fun hP c => ⟨ball c 1, ball_mem_nhds c one_pos, (hP c (1 + 2 * Real.cosh 2)).subset ?_⟩,
    fun hP c R => (hP.finite_nonempty_inter_compact (isCompact_closedBall c R)).subset ?_⟩
  · rintro i ⟨p, hp, hpc⟩
    have hp0 : (P.wall i).value p * (P.wall i).value c ≤ 0 := (mul_eq_zero_of_left hp _).le
    refine ((P.wall i).abs_value_le hp0).trans ?_
    have h2 : Real.cosh (2 * dist p c) ≤ Real.cosh 2 := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_two]
      linarith [mem_ball.1 hpc]
    linarith
  · intro i hi
    obtain ⟨x, hx, hxc⟩ := exists_value_eq_zero (P.wall i) c
    exact ⟨x, hx, hxc.trans hi⟩

end Published3.Links.LocallyFinitePlanes
