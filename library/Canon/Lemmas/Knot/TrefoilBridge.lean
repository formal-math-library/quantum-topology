/-
The trefoil knots have bridge number at most two.
-/
import Canon.Knot.BridgeNumber
import Canon.Knot.Standard
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.TrefoilHeight

/-!
# The trefoil knots have bridge number at most two

A quarter turn about the first coordinate axis makes the second coordinate of a knot in `ℝ³` its
height.  For the trefoil curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` and for its
mirror image this height is `t ↦ (2 + cos 3t) sin 2t`, a function with only non-degenerate
critical points and exactly two local maxima in each period.  So the turned trefoil is a Morse
knot with exactly two maxima, and the bridge number of either trefoil is at most `2`.

## Main results

* `Knot.TrefoilHeight.encard_heightMaxima_mapEquiv_rotX`: the turned knot has exactly two maxima.
* `Knot.bridgeNumber_leftTrefoil_le`, `Knot.bridgeNumber_rightTrefoil_le`: the bridge number of
  the left and of the right trefoil is at most `2`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- After a quarter turn about the first coordinate axis, the height along a knot is its former
second coordinate. -/
theorem Link.height_mapEquiv_rotX_pi_div_two
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    (K.mapEquiv (rotX (Real.pi / 2))).height 0 t = K 0 t 1 := by
  simp [Link.height]

namespace TrefoilHeight

variable {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A knot whose second coordinate is `t ↦ (2 + cos 3t) sin 2t` becomes a Morse knot after a
quarter turn about the first coordinate axis. -/
theorem isMorse_mapEquiv_rotX (hK : ∀ t, K 0 t 1 = height t) :
    (K.mapEquiv (rotX (Real.pi / 2))).IsMorse := by
  have hheight : (K.mapEquiv (rotX (Real.pi / 2))).height 0 = height :=
    funext fun t => (K.height_mapEquiv_rotX_pi_div_two t).trans (hK t)
  intro i t h
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [hheight] at h ⊢
  exact deriv_deriv_height_ne_zero h

/-- A knot whose second coordinate is `t ↦ (2 + cos 3t) sin 2t` has exactly two maxima of the
height after a quarter turn about the first coordinate axis. -/
theorem encard_heightMaxima_mapEquiv_rotX (hK : ∀ t, K 0 t 1 = height t) :
    (heightMaxima (K.mapEquiv (rotX (Real.pi / 2)))).encard = 2 := by
  have hheight : (K.mapEquiv (rotX (Real.pi / 2))).height 0 = height :=
    funext fun t => (K.height_mapEquiv_rotX_pi_div_two t).trans (hK t)
  obtain ⟨t₁, t₂, hne, hiff⟩ := exists_isLocalMax_height_iff
  have hper : ∀ {s t : ℝ}, (∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      K.mapEquiv (rotX (Real.pi / 2)) 0 s = K.mapEquiv (rotX (Real.pi / 2)) 0 t := by
    rintro s t ⟨k, hk⟩
    have hs : s = t + k * (2 * Real.pi) := by linarith
    rw [hs]
    exact ((K.mapEquiv (rotX (Real.pi / 2))).periodic 0).int_mul k t
  have hset : heightMaxima (K.mapEquiv (rotX (Real.pi / 2))) =
      {K.mapEquiv (rotX (Real.pi / 2)) 0 t₁, K.mapEquiv (rotX (Real.pi / 2)) 0 t₂} := by
    ext p
    constructor
    · rintro ⟨t, rfl, ht⟩
      rw [hheight] at ht
      rcases (hiff t).1 ht with h | h
      · exact Or.inl (hper h)
      · exact Or.inr (hper h)
    · rintro (rfl | rfl)
      · refine ⟨t₁, rfl, ?_⟩
        rw [hheight]
        exact (hiff t₁).2 (Or.inl ⟨0, by simp⟩)
      · refine ⟨t₂, rfl, ?_⟩
        rw [hheight]
        exact (hiff t₂).2 (Or.inr ⟨0, by simp⟩)
  rw [hset, Set.encard_pair]
  intro h
  obtain ⟨-, k, hk⟩ := (K.mapEquiv (rotX (Real.pi / 2))).injective h
  have ht : t₁ = t₂ + k * (2 * Real.pi) := by linarith
  rw [ht, Real.cos_add_int_mul_two_pi] at hne
  exact hne rfl

/-- A knot whose second coordinate is `t ↦ (2 + cos 3t) sin 2t` has bridge number at most `2`. -/
theorem bridgeNumber_le_two (hK : ∀ t, K 0 t 1 = height t) : bridgeNumber K ≤ 2 :=
  Nat.sInf_le ⟨K.mapEquiv (rotX (Real.pi / 2)), K.isotopic_mapEquiv_rotX (Real.pi / 2),
    isMorse_mapEquiv_rotX hK, by rw [encard_heightMaxima_mapEquiv_rotX hK, Nat.cast_ofNat]⟩

end TrefoilHeight

/-- The second coordinate of the left trefoil is `t ↦ (2 + cos 3t) sin 2t`. -/
theorem leftTrefoil_apply_one (t : ℝ) : leftTrefoil 0 t 1 = TrefoilHeight.height t := by
  simp [leftTrefoil, trefoilCurve, TrefoilHeight.height]

/-- The second coordinate of the right trefoil is `t ↦ (2 + cos 3t) sin 2t`. -/
theorem rightTrefoil_apply_one (t : ℝ) : rightTrefoil 0 t 1 = TrefoilHeight.height t := by
  simp [rightTrefoil, Link.mirror, mirrorMap_apply, leftTrefoil, trefoilCurve,
    TrefoilHeight.height]

/-- The left trefoil has bridge number at most `2`: turned by a quarter turn about the first
coordinate axis it is a Morse knot with exactly two maxima. -/
theorem bridgeNumber_leftTrefoil_le : bridgeNumber leftTrefoil ≤ 2 :=
  TrefoilHeight.bridgeNumber_le_two leftTrefoil_apply_one

/-- The right trefoil has bridge number at most `2`. -/
theorem bridgeNumber_rightTrefoil_le : bridgeNumber rightTrefoil ≤ 2 :=
  TrefoilHeight.bridgeNumber_le_two rightTrefoil_apply_one

end Knot
