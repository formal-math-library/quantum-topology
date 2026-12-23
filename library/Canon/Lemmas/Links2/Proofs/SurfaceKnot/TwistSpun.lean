/-
The twice twist-spun surface of a profile and the official twist spinning.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Spin
import Canon.Published2.Spinning.Basic

/-!
# Twist-spun surfaces

The proofs need Zeeman's twist spinning with two twists only.  Their spinning map is the official
`Published2.Spinning.twistSpun` with the number of twists `2`, for every map `γ` of the line into
space.  Their surface-knot of a profile is a `2`-twist spin of every arc that runs along the
profile, in the sense of `SurfaceKnot.IsTwistSpin`.

## Main results

* `Published2.Links.TwistSpun.spun_eq_twistSpun`: the spinning maps.
* `Published2.Links.TwistSpun.twistSpun_spherePoint`: their value in polar coordinates.
* `Published2.Links.TwistSpun.isTwistSpin_iff`: the surface-knots.
-/

open Real Set SurfaceKnot
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.TwistSpun

open SurfaceKnot.TwistSpun (spherePoint spunPoint IsSpinProfile)

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **The spinning maps agree.**  The map of the proofs is the official one with two twists, for
every `γ`. -/
theorem spun_eq_twistSpun (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    SurfaceKnot.TwistSpun.spun γ = Spinning.twistSpun 2 γ := by
  funext p
  simp [SurfaceKnot.TwistSpun.spun, spunPoint, Spinning.twistSpun]

/-- A point of the boundary plane is outside the ball and is not moved by any turn. -/
theorem spunPoint_of_height_eq_zero {v : ℝ} (h : γ v 2 = 0) (θ : ℝ) :
    spunPoint γ θ v = !₂[γ v 0, γ v 1, 0, 0] := by
  have hb : γ v ∉ Metric.ball twistCentre 1 := fun hb => by
    have h1 := (PiLp.norm_apply_le (γ v - twistCentre) 2).trans_lt (mem_ball_iff_norm.1 hb)
    simp [twistCentre, h] at h1
  simp [spunPoint, ballTurn, hb, spinPoint, h]

/-- **Polar coordinates.**  If the ends of `γ` are on the boundary plane, the official map takes the
point with the polar coordinates `θ` and `v` to the point that the proofs give for these
coordinates. -/
theorem twistSpun_spherePoint (h₀ : γ 0 2 = 0) (hπ : γ π 2 = 0) (θ : ℝ) {v : ℝ}
    (hv : v ∈ Icc 0 π) : Spinning.twistSpun 2 γ (spherePoint θ v) = spunPoint γ θ v := by
  have e : Spinning.twistSpun 2 γ (spherePoint θ v) =
      spunPoint γ (Complex.arg ⟨sin v * cos θ, sin v * sin θ⟩) v := by
    simp [← spun_eq_twistSpun, SurfaceKnot.TwistSpun.spun, spherePoint, arccos_cos hv.1 hv.2]
  rw [e]
  rcases hv.1.eq_or_lt with rfl | h0
  · simp only [spunPoint_of_height_eq_zero h₀]
  rcases hv.2.eq_or_lt with rfl | h1
  · simp only [spunPoint_of_height_eq_zero hπ]
  obtain ⟨hc, hs⟩ := SurfaceKnot.TwistSpun.cos_sin_arg (θ := θ) (sin_pos_of_pos_of_lt_pi h0 h1)
  exact SurfaceKnot.TwistSpun.spunPoint_congr γ hc hs v

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- **The surface-knots agree.**  Let the official arc `c` run along the profile `γ`.  The
`2`-twist spins of `c` are the surface-knots with the same image as the surface-knot of the proofs,
whose embedding is the official spinning map.  Here `o` is any orientation of the sphere. -/
theorem isTwistSpin_iff (h : IsSpinProfile γ)
    (o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (c : TwistSpinArc) (hc : EqOn (c.knot 0) γ (Icc 0 π)) (K : SurfaceKnot M) :
    IsTwistSpin 2 c K ↔ range K.toFun = range (h.spunKnot o).toFun := by
  have e : range (h.spunKnot o).toFun =
      (fun q : ℝ × ℝ => spinPoint q.1 (ballTurn (((2 : ℤ) : ℝ) * q.1) (c.knot 0 q.2))) ''
        (univ ×ˢ Icc 0 π) := by
    refine h.range_spun.trans (image_congr fun q hq => ?_)
    simp [spunPoint, hc hq.2]
  rw [IsTwistSpin, e]

/-- The surface-knot of the proofs is a `2`-twist spin of every official arc along its profile. -/
theorem isTwistSpin_spunKnot (h : IsSpinProfile γ)
    (o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (c : TwistSpinArc) (hc : EqOn (c.knot 0) γ (Icc 0 π)) : IsTwistSpin 2 c (h.spunKnot o) :=
  (isTwistSpin_iff h o c hc _).2 rfl

end Published2.Links.TwistSpun
