import Canon.Lemmas.Knot.SpunDisc
import Canon.Published3.Knot.Spinning

/-!
# The disc swept by a symmetric knot

The proof that the sum of a knot with its reversed mirror image is slice sweeps out a disc in a
half-space of `ℝ⁴` by turning one half of a symmetric knot about its plane of symmetry.  Up to the
order of the coordinates this disc is the part of the official spun surface of that half that is
swept out by half a turn.

## Main results

* `Published3.Links.SpunDisc.spunDisc_eq_image_spin`: the disc is a part of the spun surface.
-/

open Real Set

noncomputable section

namespace Published3.Links.SpunDisc

/-- One half of the symmetric knot `s ↦ (P₀(cos s) sin s, P₁(cos s), P₂(cos s))` as a curve in the
half-space `z ≥ 0`: the distance from the plane of symmetry becomes the last coordinate. -/
def halfKnot (P : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[P (cos s) 1, P (cos s) 2, P (cos s) 0 * sin s]

/-- The isometry `(x, y, z, w) ↦ (z, x, y, w)` of `ℝ⁴`. -/
def shiftCoordinates : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fin.cycleRange 2)

/-- The spun surface of the half of the knot, in the coordinates of the disc. -/
theorem shiftCoordinates_spin (P : ℝ → EuclideanSpace ℝ (Fin 3)) (φ s : ℝ) :
    shiftCoordinates (spin (halfKnot P) (φ, s)) =
      Knot.spunPoint P (cos s) (sin s * cos φ) (sin s * sin φ) := by
  ext i
  fin_cases i
  · show cos φ * (P (cos s) 0 * sin s) = P (cos s) 0 * (sin s * cos φ)
    ring
  · rfl
  · rfl
  · show sin φ * (P (cos s) 0 * sin s) = P (cos s) 0 * (sin s * sin φ)
    ring

/-- **The spun disc.**  The disc swept by the profile `P` is, up to the order of the coordinates,
the part of the official spun surface of one half of the symmetric knot that half a turn about the
plane of symmetry sweeps out. -/
theorem spunDisc_eq_image_spin (P : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Knot.spunDisc P = shiftCoordinates '' (spin (halfKnot P) '' Icc 0 π ×ˢ Icc 0 π) := by
  rw [image_image]
  ext p
  constructor
  · rintro ⟨a, b, d, h, hd, rfl⟩
    have ha := Knot.mem_Icc_of_sq_add_sq_add_sq h
    have hr : ‖(⟨b, d⟩ : ℂ)‖ = sin (arccos a) := by
      rw [sin_arccos, Complex.norm_eq_sqrt_sq_add_sq, ← h]
      congr 1
      ring
    refine ⟨(Complex.arg ⟨b, d⟩, arccos a), ⟨⟨Complex.arg_nonneg_iff.2 hd, Complex.arg_le_pi _⟩,
      arccos_nonneg a, arccos_le_pi a⟩, (shiftCoordinates_spin P _ _).trans ?_⟩
    rw [← hr, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, cos_arccos ha.1 ha.2]
  · rintro ⟨⟨φ, s⟩, ⟨hφ, hs⟩, rfl⟩
    refine ⟨_, _, _, ?_, mul_nonneg (sin_nonneg_of_mem_Icc hs) (sin_nonneg_of_mem_Icc hφ),
      shiftCoordinates_spin P φ s⟩
    linear_combination sin s ^ 2 * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq s

end Published3.Links.SpunDisc
