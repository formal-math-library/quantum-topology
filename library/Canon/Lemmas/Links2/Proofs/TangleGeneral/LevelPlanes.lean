import Canon.Lemmas.Links2.Proofs.TangleGeneral.LevelMap
import Canon.Lemmas.Links2.Proofs.TangleGeneral.LineLift

/-!
# Framings of tangles by planes that contain the fixed axes

Let the planes of the framing of a family of tangles contain all axes of space except the last one.
Such a plane is given by the line in it that is orthogonal to these axes. At the last time this is
the last axis of space, which is carried back along the framing to a vector on each of the lines,
continuously on the whole family.

## Main definitions

* `Published2.Links.LevelTangle.Points M`: the points of the members, with their parameters.
* `Published2.Links.LevelTangle.plane τ q t`: the projection onto the plane at a point and a time.
* `Published2.Links.LevelTangle.axisLift τ q t`: the last axis of space, carried back along the
  framing.
-/

open Set Function HigherBord HigherTangle TangleGeneral TangleGeneral.Values unitInterval
open scoped RealInnerProductSpace

noncomputable section

namespace Published2.Links.LevelTangle

variable {j n l : ℕ} {K : Fin (j + 1 + n) → ℕ}

/-- The points of the members of a family, with their parameters. -/
abbrev Points (M : Set (Total 0 (j + 1 + n) l)) : Type :=
  {q : Space j n × ExtSimplex l // q.1 ∈ fibre M q.2}

/-- The last axis of space. -/
def lastAxis (j n : ℕ) : Space j n :=
  planeVector (Pi.single (Fin.castAdd n (Fin.last j)) 1)

/-- It is orthogonal to the other axes of space. -/
theorem lastAxis_mem_orthogonal : lastAxis j n ∈ (fixedPlane j n)ᗮ :=
  mem_orthogonal_fixedPlane.2 fun a => by
    have h : fixedAxis a ≠ Fin.castAdd n (Fin.last j) := Fin.ne_of_val_ne (by simp; omega)
    simp [lastAxis, planeVector, h]

/-- It is a unit vector. -/
theorem norm_lastAxis : ‖lastAxis j n‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, lastAxis,
    inner_planeVector]
  simp [coords, planeVector, Pi.single_apply]

section Planes

variable (τ : TangSimplex 0 (j + 1) n K l)

/-- The projections onto the planes of the framing of a family of tangles. -/
def plane (q : Points τ.M) (t : I) : Space j n →L[ℝ] Space j n :=
  ((τ.framing q.1.2).toFun ⟨q.1.1, q.2⟩ t).1

/-- They are continuous. -/
theorem continuous_plane : Continuous ↿(plane τ) :=
  continuous_subtype_val.comp τ.continuous_framing

variable {τ} (q : Points τ.M)

/-- They are continuous in the time. -/
theorem continuous_plane_right : Continuous (plane τ q) :=
  (continuous_plane τ).comp (continuous_const.prodMk continuous_id)

/-- They are orthogonal projections. -/
theorem isStarProjection_plane (t : I) : IsStarProjection (plane τ q t) :=
  ((τ.framing q.1.2).toFun ⟨q.1.1, q.2⟩ t).2.1

/-- The planes have the dimension of space. -/
theorem finrank_plane (t : I) : Module.finrank ℝ (plane τ q t).range =
    Module.finrank ℝ (fixedPlane j n) + 1 := by
  rw [finrank_fixedPlane]
  exact ((τ.framing q.1.2).toFun ⟨q.1.1, q.2⟩ t).2.2.trans (zero_add _)

/-- At the last time the plane contains the last axis of space. -/
theorem plane_one_lastAxis : plane τ q 1 (lastAxis j n) = lastAxis j n := by
  obtain ⟨_, h1⟩ := isStarProjection_iff_eq_starProjection_range.1 (isStarProjection_plane q 1)
  rw [h1]
  refine Submodule.starProjection_eq_self_iff.2 ?_
  have h2 : (plane τ q 1).range = basePlane 0 (j + 1) n := (τ.framing q.1.2).map_one ⟨q.1.1, q.2⟩
  rw [h2, ← fixedPlane_sup_axis]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

end Planes

/-- The last axis of space, carried back along the planes of the framing. -/
def axisLift (τ : TangSimplex 0 (j + 1) n K l) (q : Points τ.M) (t : I) : Space j n :=
  lineLift (fixedPlane j n) (lastAxis j n) (plane τ q) t

/-- The carried axis, of length one. -/
def unitLift (τ : TangSimplex 0 (j + 1) n K l) (q : Points τ.M) (t : I) : Space j n :=
  ‖axisLift τ q t‖⁻¹ • axisLift τ q t

section Lift

variable {τ : TangSimplex 0 (j + 1) n K l} (hB : ∀ q t, fixedPlane j n ≤ (plane τ q t).range)
  (q : Points τ.M)
include hB

/-- The carried axis is continuous on the whole family. -/
theorem continuous_axisLift : Continuous fun p : Points τ.M × I => axisLift τ p.1 p.2 :=
  continuous_lineLift (continuous_plane τ) isStarProjection_plane hB _

/-- The carried axis is continuous in the time. -/
theorem continuous_axisLift_right : Continuous fun t => axisLift τ q t :=
  (continuous_axisLift hB).comp (f := fun t : I => (q, t)) (by fun_prop)

/-- The carried axis lies in the plane, orthogonally to the fixed axes. -/
theorem axisLift_mem (t : I) :
    axisLift τ q t ∈ (plane τ q t).range ∧ axisLift τ q t ∈ (fixedPlane j n)ᗮ :=
  lineLift_mem (isStarProjection_plane q) (hB q) (continuous_plane_right q) _ t

/-- At the last time it is the last axis of space. -/
theorem axisLift_one : axisLift τ q 1 = lastAxis j n :=
  lineLift_one (isStarProjection_plane q) (hB q) lastAxis_mem_orthogonal (plane_one_lastAxis q)

/-- The carried axis does not vanish. -/
theorem axisLift_ne_zero (t : I) : axisLift τ q t ≠ 0 :=
  lineLift_ne_zero (isStarProjection_plane q) (hB q) lastAxis_mem_orthogonal (plane_one_lastAxis q)
    (continuous_plane_right q) (norm_ne_zero_iff.1 (by rw [norm_lastAxis]; exact one_ne_zero)) t

/-- The planes of the framing are spanned by the fixed axes and the carried axis. -/
theorem range_plane (t : I) : (plane τ q t).range = fixedPlane j n ⊔ ℝ ∙ axisLift τ q t :=
  eq_sup_span (hB q t) (finrank_plane q t) (axisLift_mem hB q t).1 (axisLift_mem hB q t).2
    (axisLift_ne_zero hB q t)

/-- The carried axis of length one is continuous. -/
theorem continuous_unitLift : Continuous fun p : Points τ.M × I => unitLift τ p.1 p.2 :=
  ((continuous_axisLift hB).norm.inv₀ fun p =>
    norm_ne_zero_iff.2 (axisLift_ne_zero hB p.1 p.2)).smul (continuous_axisLift hB)

/-- It has length one. -/
theorem norm_unitLift (t : I) : ‖unitLift τ q t‖ = 1 := by
  rw [unitLift, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (axisLift_ne_zero hB q t))]

/-- At the last time it is the last axis of space. -/
theorem unitLift_one : unitLift τ q 1 = lastAxis j n := by
  rw [unitLift, axisLift_one hB, norm_lastAxis, inv_one, one_smul]

/-- The projection of the last axis of space to a plane. -/
theorem plane_lastAxis (t : I) :
    plane τ q t (lastAxis j n) = ⟪unitLift τ q t, lastAxis j n⟫ • unitLift τ q t := by
  obtain ⟨_, h1⟩ := isStarProjection_iff_eq_starProjection_range.1 (isStarProjection_plane q t)
  have h2 : plane τ q t = (fixedPlane j n ⊔ ℝ ∙ axisLift τ q t).starProjection :=
    h1.trans (by simp only [range_plane hB q t])
  rw [h2, starProjection_sup_span (axisLift_mem hB q t).2,
    (Submodule.starProjection_apply_eq_zero_iff _).2 lastAxis_mem_orthogonal, zero_add,
    unitLift, inner_smul_left, smul_smul]
  congr 1
  rw [conj_trivial]
  ring

end Lift

end Published2.Links.LevelTangle
