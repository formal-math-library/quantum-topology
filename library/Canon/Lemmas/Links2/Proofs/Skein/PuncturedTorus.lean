/-
The once-punctured torus of two circles and that of the unit square.
-/
import Canon.Other.Proofs.Skein.Torus.Curves
import Canon.Skein.Representation.SmallSurface
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The once-punctured torus

The once-punctured torus is the product of two circles without the point `(-1, -1)`, or the unit
square with opposite sides identified, without the image of the corners.  The angles of the two
circles, shifted by a half turn, identify the two spaces, and carry the three standard curves that
meet pairwise once to the three standard curves.

## Main results

* `Published2.Links.Skein.puncturedTorusHomeomorph`: the homeomorphism.
* `Published2.Links.Skein.image_x₁`, `Published2.Links.Skein.image_x₂`,
  `Published2.Links.Skein.image_x₃`, `Published2.Links.Skein.image_boundaryLoop`: the images of
  the standard curves.
-/

open Real Set Topology

noncomputable section

namespace Published2.Links.Skein

open _root_.Skein _root_.Skein.PuncturedSquareTorus

/-- The angle of a point of the circle in full turns, measured from `-1`. -/
def shiftedAngle : Circle ≃ₜ UnitAddCircle :=
  (AddCircle.homeomorphCircle one_ne_zero).symm.trans
    (Homeomorph.addRight ((1 / 2 : ℝ) : UnitAddCircle))

/-- The point after `t` turns from `1` has the angle `t + 1 / 2` from `-1`. -/
theorem shiftedAngle_exp (t : ℝ) :
    shiftedAngle (Circle.exp (2 * π * t)) = ((t + 1 / 2 : ℝ) : UnitAddCircle) := by
  have h : (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (2 * π * t)) =
      ((t : ℝ) : UnitAddCircle) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      div_one]
  rw [shiftedAngle, Homeomorph.trans_apply, h]
  rfl

/-- The missing point of the torus is the one whose two shifted angles vanish. -/
theorem mem_punctured_iff (z : Canon.Torus) :
    z ∈ Canon.Skein.Torus.punctured ↔
      (shiftedAngle.prodCongr shiftedAngle) z ≠ squareTorusMk 0 0 := by
  have h : (shiftedAngle.prodCongr shiftedAngle) Canon.Skein.Torus.puncture =
      squareTorusMk 0 0 := by
    have h1 : shiftedAngle (Circle.exp π) = ((0 : ℝ) : UnitAddCircle) := by
      rw [show π = 2 * π * (1 / 2) by ring, shiftedAngle_exp, add_halves, AddCircle.coe_period,
        AddCircle.coe_zero]
    exact Prod.ext h1 h1
  rw [← h, (shiftedAngle.prodCongr shiftedAngle).injective.ne_iff]
  rfl

/-- **The two once-punctured tori are homeomorphic**, by the angles of the two circles measured
from the missing point. -/
def puncturedTorusHomeomorph : Canon.Skein.Torus.punctured ≃ₜ PuncturedSquareTorus :=
  (shiftedAngle.prodCongr shiftedAngle).subtype mem_punctured_iff

/-- The image of a point given by its angles. -/
theorem puncturedTorusHomeomorph_apply (z : Canon.Skein.Torus.punctured) (a b : ℝ)
    (h : (z : Canon.Torus) = (Circle.exp (2 * π * a), Circle.exp (2 * π * b))) :
    (puncturedTorusHomeomorph z : UnitAddCircle × UnitAddCircle) =
      squareTorusMk (a + 1 / 2) (b + 1 / 2) := by
  show (shiftedAngle.prodCongr shiftedAngle) (z : Canon.Torus) = _
  rw [h]
  exact Prod.ext (shiftedAngle_exp a) (shiftedAngle_exp b)

/-- Points of the plane that differ by an integral vector are identified. -/
theorem squareTorusMk_sub_int (x y : ℝ) (m n : ℤ) :
    squareTorusMk (x - m) (y - n) = squareTorusMk x y :=
  Prod.ext ((QuotientAddGroup.eq_iff_sub_mem).2 ⟨-m, by simp⟩)
    ((QuotientAddGroup.eq_iff_sub_mem).2 ⟨-n, by simp⟩)

/-- The image of a closed curve given by the angles `a t` and `b t`. -/
theorem image_range_eq {γ : ℝ → Canon.Skein.Torus.punctured} {a b : ℝ → ℝ}
    (h : ∀ t, (γ t : Canon.Torus) = (Circle.exp (2 * π * a t), Circle.exp (2 * π * b t)))
    {S : Set (UnitAddCircle × UnitAddCircle)}
    (hS : S = range fun t => squareTorusMk (a t + 1 / 2) (b t + 1 / 2)) :
    puncturedTorusHomeomorph '' range γ = Subtype.val ⁻¹' S := by
  rw [hS, ← range_comp]
  ext w
  simp only [mem_range, Function.comp_apply, mem_preimage]
  exact exists_congr fun t => by rw [← puncturedTorusHomeomorph_apply _ _ _ (h t), Subtype.coe_inj]

/-- The longitude `x₁` goes to the horizontal curve `X₂` of the square. -/
theorem image_x₁ : puncturedTorusHomeomorph '' Canon.Skein.Torus.x₁.range = curveX2 := by
  refine image_range_eq (a := id) (b := fun _ => 0) (fun t => ?_) (ext fun w => ⟨?_, ?_⟩)
  · simp [Canon.Skein.Torus.x₁, Canon.Skein.Torus.restrictToPunctured, Canon.Skein.Torus.curve,
      Canon.Skein.Torus.line]
  · rintro ⟨x, -, rfl⟩
    exact ⟨x - 1 / 2, by simp⟩
  · rintro ⟨t, rfl⟩
    refine ⟨Int.fract (t + 1 / 2), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have := squareTorusMk_sub_int (t + 1 / 2) (1 / 2) ⌊t + 1 / 2⌋ 0
    simpa using this

/-- The meridian `x₂` goes to the vertical curve `X₁` of the square. -/
theorem image_x₂ : puncturedTorusHomeomorph '' Canon.Skein.Torus.x₂.range = curveX1 := by
  refine image_range_eq (a := fun _ => 0) (b := id) (fun t => ?_) (ext fun w => ⟨?_, ?_⟩)
  · simp [Canon.Skein.Torus.x₂, Canon.Skein.Torus.restrictToPunctured, Canon.Skein.Torus.curve,
      Canon.Skein.Torus.line]
  · rintro ⟨x, -, rfl⟩
    exact ⟨x - 1 / 2, by simp⟩
  · rintro ⟨t, rfl⟩
    refine ⟨Int.fract (t + 1 / 2), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have := squareTorusMk_sub_int (1 / 2) (t + 1 / 2) 0 ⌊t + 1 / 2⌋
    simpa using this

/-- The curve `x₃` of slope one goes to the diagonal curve `X₃` of the square. -/
theorem image_x₃ : puncturedTorusHomeomorph '' Canon.Skein.Torus.x₃.range = curveX3 := by
  refine image_range_eq (a := id) (b := fun t => t + 1 / 2) (fun t => ?_) (ext fun w => ⟨?_, ?_⟩)
  · have h : Circle.exp (2 * π * (t + 1 / 2)) = Circle.exp π * Circle.exp (2 * π * t) := by
      rw [← Circle.exp_add]
      congr 1
      ring
    simp only [id, h]
    simp [Canon.Skein.Torus.x₃, Canon.Skein.Torus.restrictToPunctured, Canon.Skein.Torus.curve,
      Canon.Skein.Torus.line]
  · rintro (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩)
    · have := squareTorusMk_sub_int (t + 1 / 2) (t + 1 / 2 + 1 / 2) 0 1
      exact ⟨t, this.symm.trans (congrArg₂ squareTorusMk (by simp) (by push_cast; ring))⟩
    · exact ⟨t - 1 / 2, by simp⟩
  · rintro ⟨t, rfl⟩
    have h0 := Int.fract_nonneg t
    have h1 := Int.fract_lt_one t
    rcases le_total (Int.fract t) (1 / 2) with h | h
    · refine Or.inl ⟨Int.fract t, ⟨h0, h⟩, ?_⟩
      have := squareTorusMk_sub_int (t + 1 / 2) (t + 1 / 2 + 1 / 2) ⌊t⌋ (⌊t⌋ + 1)
      exact (congrArg₂ squareTorusMk (by rw [Int.fract]; ring)
        (by rw [Int.fract]; push_cast; ring)).trans this
    · refine Or.inr ⟨Int.fract t - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have := squareTorusMk_sub_int (t + 1 / 2) (t + 1 / 2 + 1 / 2) (⌊t⌋ + 1) (⌊t⌋ + 1)
      exact (congrArg₂ squareTorusMk (by rw [Int.fract]; push_cast; ring)
        (by rw [Int.fract]; push_cast; ring)).trans this

/-- The loop around the puncture goes to a round circle about the missing corner of the square, of
radius `1 / (2π)`.  The loop `punctureLoop` of the square is the concentric circle of radius
`1 / 4`. -/
theorem image_boundaryLoop : puncturedTorusHomeomorph '' Canon.Skein.Torus.boundaryLoop.range =
    Subtype.val ⁻¹' range fun θ : ℝ => squareTorusMk (cos θ / (2 * π)) (sin θ / (2 * π)) := by
  have hπ : 2 * π ≠ 0 := by positivity
  refine image_range_eq (a := fun t => 1 / 2 + cos (2 * π * t) / (2 * π))
    (b := fun t => 1 / 2 + sin (2 * π * t) / (2 * π)) (fun t => ?_) (ext fun w => ⟨?_, ?_⟩)
  · have h (c : ℝ) : 2 * π * (1 / 2 + c / (2 * π)) = π + c := by field_simp
    rw [h, h]
    rfl
  · rintro ⟨θ, rfl⟩
    refine ⟨θ / (2 * π), ?_⟩
    have := squareTorusMk_sub_int (1 / 2 + cos θ / (2 * π) + 1 / 2)
      (1 / 2 + sin θ / (2 * π) + 1 / 2) 1 1
    simp only [mul_div_cancel₀ _ hπ]
    exact this.symm.trans (congrArg₂ squareTorusMk (by push_cast; ring) (by push_cast; ring))
  · rintro ⟨t, rfl⟩
    refine ⟨2 * π * t, ?_⟩
    have := squareTorusMk_sub_int (1 / 2 + cos (2 * π * t) / (2 * π) + 1 / 2)
      (1 / 2 + sin (2 * π * t) / (2 * π) + 1 / 2) 1 1
    exact (congrArg₂ squareTorusMk (by push_cast; ring) (by push_cast; ring)).trans this

end Published2.Links.Skein
