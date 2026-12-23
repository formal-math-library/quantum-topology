/-
A handleslide and the winding numbers of maps to the circle along the circles.
-/
import Canon.Lemmas.Manifold3.PantsDegree

/-!
# Handleslides and winding numbers

Let a family of circles be obtained from another one by a handleslide in a surface without some
points, and let `φ` be a continuous map from the surface without these points to the circle.
The three boundary circles of the pair of pants of the handleslide are the circle over which
one slides, the old circle and the new circle, so the degrees of `φ` along these three circles
add up to zero for suitable signs: in the surface without the points the new circle is
homologous, up to orientations, to the sum or the difference of the other two.
-/

open Set Topology

namespace FurtherProofs.RationalSurgery.Manifold3

open _root_.Manifold3
open Circle

/-- The outer boundary circle of the disc with two holes is a simple closed curve. -/
theorem isEmbedding_pantsOuter : IsEmbedding pantsOuter :=
  (pantsOuter.continuous.isClosedEmbedding fun u v h => by
    have h1 : ((3 : ℝ) : ℂ) * (u : ℂ) = ((3 : ℝ) : ℂ) * (v : ℂ) := congrArg Subtype.val h
    exact Circle.ext (mul_left_cancel₀ (by norm_num) h1)).isEmbedding

/-- The boundary circle of the hole about `0` is a simple closed curve. -/
theorem isEmbedding_pantsInner₀ : IsEmbedding pantsInner₀ :=
  (pantsInner₀.continuous.isClosedEmbedding fun u v h => by
    have h1 : ((1 / 4 : ℝ) : ℂ) * (u : ℂ) = ((1 / 4 : ℝ) : ℂ) * (v : ℂ) :=
      congrArg Subtype.val h
    exact Circle.ext (mul_left_cancel₀ (by norm_num) h1)).isEmbedding

/-- The boundary circle of the hole about `1` is a simple closed curve. -/
theorem isEmbedding_pantsInner₁ : IsEmbedding pantsInner₁ :=
  (pantsInner₁.continuous.isClosedEmbedding fun u v h => by
    have h1 : 1 + ((1 / 4 : ℝ) : ℂ) * (u : ℂ) = 1 + ((1 / 4 : ℝ) : ℂ) * (v : ℂ) :=
      congrArg Subtype.val h
    exact Circle.ext (mul_left_cancel₀ (by norm_num) (add_left_cancel h1))).isEmbedding

/-- The points of the outer boundary circle are the points of norm `3`. -/
theorem range_pantsOuter : range pantsOuter = {z : discWithHoles 2 | ‖(z : ℂ)‖ = 3} := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    change ‖((3 : ℝ) : ℂ) * (u : ℂ)‖ = 3
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
    norm_num
  · intro hz
    have hz' : ‖(z : ℂ)‖ = 3 := hz
    have h0 : (z : ℂ) ≠ 0 := ne_zero_of_mem_discWithHoles_two z
    refine ⟨direction (z : ℂ) h0, Subtype.ext ?_⟩
    change ((3 : ℝ) : ℂ) * (direction (z : ℂ) h0 : ℂ) = z
    rw [coe_direction, hz']
    field_simp

/-- The points of the boundary circle of the hole about `0` are the points of norm `1 / 4`. -/
theorem range_pantsInner₀ :
    range pantsInner₀ = {z : discWithHoles 2 | ‖(z : ℂ)‖ = 1 / 4} := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    change ‖((1 / 4 : ℝ) : ℂ) * (u : ℂ)‖ = 1 / 4
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
    norm_num
  · intro hz
    have hz' : ‖(z : ℂ)‖ = 1 / 4 := hz
    have h0 : (z : ℂ) ≠ 0 := ne_zero_of_mem_discWithHoles_two z
    refine ⟨direction (z : ℂ) h0, Subtype.ext ?_⟩
    change ((1 / 4 : ℝ) : ℂ) * (direction (z : ℂ) h0 : ℂ) = z
    rw [coe_direction, hz']
    push_cast
    field_simp

/-- The points of the boundary circle of the hole about `1` are the points at distance `1 / 4`
from `1`. -/
theorem range_pantsInner₁ :
    range pantsInner₁ = {z : discWithHoles 2 | ‖(z : ℂ) - 1‖ = 1 / 4} := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    change ‖1 + ((1 / 4 : ℝ) : ℂ) * (u : ℂ) - 1‖ = 1 / 4
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
    norm_num
  · intro hz
    have hz' : ‖(z : ℂ) - 1‖ = 1 / 4 := hz
    have h0 : (z : ℂ) - 1 ≠ 0 := sub_one_ne_zero_of_mem_discWithHoles_two z
    refine ⟨direction ((z : ℂ) - 1) h0, Subtype.ext ?_⟩
    change 1 + ((1 / 4 : ℝ) : ℂ) * (direction ((z : ℂ) - 1) h0 : ℂ) = z
    rw [coe_direction, hz']
    push_cast
    field_simp
    ring

end FurtherProofs.RationalSurgery.Manifold3
