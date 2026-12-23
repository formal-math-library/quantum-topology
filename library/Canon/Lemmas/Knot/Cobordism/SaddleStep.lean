/-
The saddle as the elementary cobordism of a saddle step of a movie.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Knot.Cobordism.SaddleCobordism

/-!
# The saddle as a step of a movie

The saddle `Knot.saddleCobordism`, the surface `x₂ = 0`, `x₀² = γ x₁ t`, goes from the ellipse
`16 x₀² + x₁² = 4` to two ovals.  Outside the vertical cylinder over the square `[-1, 1]²` its
level is the ellipse at every time, and inside it the level is the curve `x₀² = γ x₁ t`, where
the profile `γ` is less than `1`, positive on `[-1, 1]` before the time `1 / 2`, and negative
exactly between two of its zeros after it.  So a cobordism with the points of the saddle, from a
frame whose link has the points of the ellipse, is the elementary cobordism of every saddle step
whose relations are those of the two frames: `Knot.isSaddleStep_of_carrier_eq_saddleCarrier`.
-/

open scoped Manifold ContDiff

namespace Knot

open Diagram

/-- The vertical cylinder over the square `[-1, 1]²` in coordinates. -/
theorem mem_vertCylinder_unitSquare_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ vertCylinder unitSquare ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  show (|(vertProj x) 0| ≤ 1 ∧ |(vertProj x) 1| ≤ 1) ↔ _
  simp [vertProj]

/-- Outside the vertical cylinder over the square `[-1, 1]²` the level of the saddle is the
ellipse at every time. -/
theorem mem_saddleCarrier_iff_of_notMem {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ vertCylinder unitSquare) (t : ℝ) :
    (x, t) ∈ saddleCarrier ↔ x ∈ saddleBottom.carrier := by
  rw [mem_carrier_saddleBottom_iff]
  rw [mem_vertCylinder_unitSquare_iff] at hx
  show (x 2 = 0 ∧ x 0 ^ 2 = saddleProfile (x 1) t) ↔ _
  have key : x 0 ^ 2 ≤ 1 / 4 → saddleProfile (x 1) t = (4 - x 1 ^ 2) / 16 := by
    intro h0
    have hx0 : |x 0| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hx1 : 1 < |x 1| := by
      by_contra hcon
      exact hx ⟨hx0, not_lt.1 hcon⟩
    have h1 : 1 < x 1 ^ 2 := by
      rw [← sq_abs]
      nlinarith
    exact saddleProfile_of_le_sq (by linarith) t
  constructor
  · rintro ⟨h2, h0⟩
    have h14 := (sq_le_of_mem_saddleCarrier (x := (x, t)) ⟨h2, h0⟩).2
    exact ⟨h2, by rw [h0, key h14]⟩
  · rintro ⟨h2, h0⟩
    have h14 : x 0 ^ 2 ≤ 1 / 4 := by
      rw [h0]
      nlinarith [sq_nonneg (x 1)]
    exact ⟨h2, by rw [h0, key h14]⟩

/-- In the coordinates of the plane the level of the saddle at the time `t` is the curve
`p² = γ q t`. -/
theorem mem_saddleCarrier_iff_exists (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x, t) ∈ saddleCarrier ↔ x 2 = 0 ∧ ∃ z : EuclideanSpace ℝ (Fin 2),
      AffineEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) z = vertProj x ∧
        z 0 ^ 2 = saddleProfile (z 1) t := by
  constructor
  · rintro ⟨h2, h0⟩
    exact ⟨h2, vertProj x, rfl, by simpa [vertProj] using h0⟩
  · rintro ⟨h2, z, hz, h0⟩
    have hz' : z = vertProj x := hz
    subst hz'
    exact ⟨h2, by simpa [vertProj] using h0⟩

/-- The ellipse lies in the plane `x₂ = 0`. -/
theorem saddleBottom_apply_two (i : Fin 1) (θ : ℝ) : saddleBottom i θ 2 = 0 := by
  simp [saddleBottom_apply, saddleBottomCurve, ovalCurve]

/-- The two ovals lie in the plane `x₂ = 0`. -/
theorem saddleTop_apply_two (i : Fin 2) (θ : ℝ) : saddleTop i θ 2 = 0 := by
  simp [saddleTop_apply, saddleTopCurve, ovalCurve]

/-- A cobordism with the points of the saddle, from a frame whose link has the points of the
ellipse `16 x₀² + x₁² = 4`, is the elementary cobordism of every saddle step whose relations are
those of the two frames: the region of the saddle is the square `[-1, 1]²`, its height is `0`,
its time is `1 / 2` and its profile is `Knot.saddleProfile`. -/
theorem isSaddleStep_of_carrier_eq_saddleCarrier {X Y : Σ P : PD, P.Orientation} {F : Frame X}
    {G : Frame Y} {E : LinkCobordism F.link G.link} {s : MovieStep X Y}
    (hE : E.carrier = saddleCarrier) (hF : F.link.carrier = saddleBottom.carrier)
    (hs : TracksStatic F G s) : IsSaddleStep F G E s := by
  refine ⟨AffineEquiv.refl ℝ _, 0, 1 / 2, saddleProfile, by norm_num, by norm_num, ?_, ?_, ?_,
    Or.inl fun t _ => ⟨fun ht q hq => ?_, fun ht => ?_⟩, hs⟩
  · intro t _ x hx
    have hx' : x ∉ vertCylinder unitSquare := by simpa using hx
    rw [hE, hF]
    exact mem_saddleCarrier_iff_of_notMem hx' t
  · intro t _ x _
    rw [hE]
    exact mem_saddleCarrier_iff_exists x t
  · intro t _ q hq
    exact saddleProfile_lt_one (by nlinarith [hq.1, hq.2]) t
  · exact saddleProfile_pos (by nlinarith [hq.1, hq.2]) ht
  · exact exists_saddleProfile_zeros ht

end Knot
