/-
The Möbius band of Euclidean space is a smooth surface whose boundary is its edge.
-/
import Canon.Lemmas.Knot.HalfTwistBand
import Canon.Lemmas.Knot.MobiusEdge
import Canon.Lemmas.Knot.SeifertInvariance

/-!
# The Möbius band as a smooth surface

The Möbius band `Knot.mobiusBand` is the band `Knot.halfTwistBand` enlarged by the factor two, and
its edge `Knot.mobiusEdge` is the curve `Knot.halfTwistKnot` enlarged by the same factor.  So the
band is a smooth surface in `ℝ³` whose boundary is its edge, and of the conditions on a Seifert
surface of the edge it lacks the orientation alone.

* `Knot.isSurfaceAt_mobiusBand`: off its edge the band is a smooth surface without boundary.
* `Knot.isSurfaceWithEdgeAt_mobiusBand`: along its edge the band is a smooth surface whose boundary
  curve is the edge.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- Enlargement of `ℝ³` by the factor two. -/
def doubling : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)).toDiffeomorph

/-- The enlarged curve `halfTwistCurve (s / 2) 0` runs in the Möbius band at the parameter `s`. -/
theorem doubling_halfTwistCurve (s t : ℝ) : doubling (halfTwistCurve (s / 2) 0 t) =
    !₂[(2 + s * Real.cos t) * Real.cos (2 * t), (2 + s * Real.cos t) * Real.sin (2 * t),
      s * Real.sin t] := by
  ext i
  fin_cases i
  · show 2 * ((1 + s / 2 * Real.cos (t + 0)) * Real.cos (2 * t)) =
      (2 + s * Real.cos t) * Real.cos (2 * t)
    rw [add_zero]
    ring
  · show 2 * ((1 + s / 2 * Real.cos (t + 0)) * Real.sin (2 * t)) =
      (2 + s * Real.cos t) * Real.sin (2 * t)
    rw [add_zero]
    ring
  · show 2 * (s / 2 * Real.sin (t + 0)) = s * Real.sin t
    rw [add_zero]
    ring

/-- The Möbius band is the enlarged band with half a twist. -/
theorem doubling_image_halfTwistBand : doubling '' halfTwistBand = mobiusBand := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, t, h0, h1, rfl, -⟩ := exists_eq_halfTwistCurve hy
    refine ⟨2 * t, 2 * s, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    have h := doubling_halfTwistCurve (2 * s) t
    rw [mul_div_cancel_left₀ s two_ne_zero] at h
    rw [h, mul_div_cancel_left₀ t two_ne_zero]
  · rintro ⟨θ, s, hs, rfl⟩
    have hs' := abs_le.1 hs
    have e : 2 * (θ / 2) = θ := by ring
    rcases le_total 0 s with h0 | h0
    · refine ⟨halfTwistCurve (s / 2) 0 (θ / 2),
        halfTwistCurve_mem (by linarith) (by linarith) _, ?_⟩
      rw [doubling_halfTwistCurve, e]
    · refine ⟨halfTwistCurve (-s / 2) 0 (θ / 2 + Real.pi),
        halfTwistCurve_mem (by linarith) (by linarith) _, ?_⟩
      have e' : 2 * (θ / 2 + Real.pi) = θ + 2 * Real.pi := by ring
      rw [doubling_halfTwistCurve, e', Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_two_pi,
        Real.sin_add_two_pi, neg_mul_neg, neg_mul_neg]

/-- The edge of the Möbius band is the enlarged boundary curve of the band with half a twist. -/
theorem doubling_image_carrier_halfTwistKnot :
    doubling '' halfTwistKnot.carrier = mobiusEdge.carrier := by
  have h : ∀ t, doubling (halfTwistKnot 0 t) = mobiusEdge 0 t := fun t => by
    rw [halfTwistKnot_apply, doubling_halfTwistCurve, mobiusEdge_apply, one_mul, one_mul]
  ext x
  simp only [Link.carrier, Set.mem_image, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨y, ⟨i, t, rfl⟩, rfl⟩
    rw [Subsingleton.elim i 0]
    exact ⟨0, t, (h t).symm⟩
  · rintro ⟨i, t, rfl⟩
    rw [Subsingleton.elim i 0]
    exact ⟨_, ⟨0, t, rfl⟩, h t⟩

/-- Off its edge the Möbius band is a smooth surface without boundary. -/
theorem isSurfaceAt_mobiusBand {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ mobiusBand \ mobiusEdge.carrier) : IsSurfaceAt mobiusBand p := by
  rw [← doubling_image_halfTwistBand, ← doubling_image_carrier_halfTwistKnot] at hp
  obtain ⟨⟨x, hx, rfl⟩, hx'⟩ := hp
  rw [← doubling_image_halfTwistBand]
  refine (isSurfaceAt_halfTwistBand hx fun h => hx' ⟨x, ?_, rfl⟩).image doubling le_rfl
  rw [carrier_halfTwistKnot]
  exact ⟨hx, h⟩

/-- Along its edge the Möbius band is a smooth surface whose boundary curve is the edge. -/
theorem isSurfaceWithEdgeAt_mobiusBand {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ mobiusEdge.carrier) : IsSurfaceWithEdgeAt mobiusBand mobiusEdge.carrier p := by
  rw [← doubling_image_carrier_halfTwistKnot] at hp ⊢
  obtain ⟨x, hx, rfl⟩ := hp
  rw [← doubling_image_halfTwistBand]
  rw [carrier_halfTwistKnot] at hx ⊢
  exact (isSurfaceWithEdgeAt_halfTwistBand hx.1 hx.2).image doubling le_rfl

end Knot
