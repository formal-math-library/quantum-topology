/-
The rotation number of a closed curve that is cut into two arcs.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.PlaneCurves
import Canon.Lemmas.GoldmanTuraev.RotationNumber

/-!
# Cutting a closed curve into two arcs

Rotation numbers add up along a path.  So an immersed closed curve has rotation number `0` exactly
when the two arcs into which a point and the base point cut it turn by opposite amounts.  If one of
them is a positive monogon, whose velocity makes half a turn, the other one has rotation number
`-1/2`.

## Main results

* `GoldmanTuraev.rotationNumber_add`: rotation numbers add up.
* `GoldmanTuraev.hasRotationNumberZero_iff_eq_neg`: closed curves of rotation number `0`, by arcs.
-/

open scoped Manifold ContDiff
open Real Set

namespace GoldmanTuraev

/-- Rotation numbers of a continuous field without zeros add up. -/
theorem rotationNumber_add {v : ℝ → EuclideanSpace ℝ (Fin 2)} {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hv : ContinuousOn v (Icc a c)) (hne : ∀ t ∈ Icc a c, v t ≠ 0) :
    rotationNumber v a b + rotationNumber v b c = rotationNumber v a c := by
  obtain ⟨φ, hφ, hv⟩ := exists_isAngleOn (hab.trans hbc) hv hne
  have h₁ : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc
  have h₂ : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab
  rw [rotationNumber_eq hab (fun t ht => hne t (h₁ ht)) ⟨hφ.mono h₁, fun t ht => hv t (h₁ ht)⟩,
    rotationNumber_eq hbc (fun t ht => hne t (h₂ ht)) ⟨hφ.mono h₂, fun t ht => hv t (h₂ ht)⟩,
    rotationNumber_eq (hab.trans hbc) hne ⟨hφ, hv⟩, ← add_div, sub_add_sub_cancel']

/-- **Rotation number `0`, by arcs.**  An immersed closed curve has rotation number `0` exactly when
the arcs before and after some point turn by opposite amounts; so a closed curve made of an arc and
a positive monogon has it exactly when the arc has rotation number `-1/2`. -/
theorem hasRotationNumberZero_iff_eq_neg {n : ℕ} {P : PlanarSurface n}
    {α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯} (hα : ∀ z, Goldman.circleVelocity α z ≠ 0) {t : ℝ}
    (ht : t ∈ Icc 0 (2 * π)) : HasRotationNumberZero α ↔
      rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) 0 t =
        -rotationNumber (fun u => Goldman.circleVelocity α (Circle.exp u)) t (2 * π) := by
  have h : Continuous fun u => Goldman.circleVelocity α (Circle.exp u) := continuous_planeVel α
  rw [HasRotationNumberZero, and_iff_right hα, eq_neg_iff_add_eq_zero,
    rotationNumber_add ht.1 ht.2 h.continuousOn fun u _ => hα _]

end GoldmanTuraev
