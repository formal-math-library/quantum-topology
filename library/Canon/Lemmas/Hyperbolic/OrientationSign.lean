/-
The orientation character of the isometries of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.Reflection.Wall
import Mathlib.Algebra.Ring.Int.Units

/-!
# The orientation character

Every isometry of hyperbolic 3-space is a Möbius transformation or one followed by the reflection
in a vertical plane, so the orientation-preserving ones are the kernel of a character to `ℤˣ`.

## Main definitions and results

* `Hyperbolic.mul_mem_orientationPreserving_iff`: parities add.
* `Hyperbolic.orientationSign`: the character.
* `Hyperbolic.Wall.orientationSign_refl`: reflections in planes reverse the orientation.
-/

noncomputable section

namespace Hyperbolic

/-- An isometry is orientation-preserving or becomes so after a reflection. -/
theorem mul_reflection_mem_of_notMem {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∉ orientationPreserving) : g * reflection ∈ orientationPreserving := by
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · exact absurd ⟨A, rfl⟩ hg
  · exact ⟨A, by rw [mul_assoc, reflection_mul_reflection, mul_one]⟩

/-- The reflection normalises the orientation-preserving isometries. -/
theorem reflection_mul_mul_reflection_mem {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ orientationPreserving) : reflection * g * reflection ∈ orientationPreserving := by
  obtain ⟨A, rfl⟩ := hg
  exact ⟨_, (reflection_mul_moebius_mul_reflection A).symm⟩

/-- **Parities add.** A product preserves the orientation exactly when both factors do or neither
does. -/
theorem mul_mem_orientationPreserving_iff {g h : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    g * h ∈ orientationPreserving ↔ (g ∈ orientationPreserving ↔ h ∈ orientationPreserving) := by
  by_cases hg : g ∈ orientationPreserving
  · simp only [hg, true_iff, orientationPreserving.mul_mem_cancel_left hg]
  by_cases hh : h ∈ orientationPreserving
  · simp only [hg, hh, false_iff, not_true, orientationPreserving.mul_mem_cancel_right hh]
  simp only [hg, hh, iff_true]
  have h₁ := reflection_mul_mul_reflection_mem (mul_reflection_mem_of_notMem hh)
  rw [show reflection * (h * reflection) * reflection = reflection * h from by
    rw [mul_assoc, mul_assoc, reflection_mul_reflection, mul_one]] at h₁
  have := mul_mem (mul_reflection_mem_of_notMem hg) h₁
  rwa [mul_assoc, ← mul_assoc reflection, reflection_mul_reflection, one_mul] at this

open Classical in
/-- `1` on orientation-preserving isometries and `-1` on the others. -/
def orientationSign : (UpperHalfSpace ≃ᵢ UpperHalfSpace) →* ℤˣ where
  toFun g := if g ∈ orientationPreserving then 1 else -1
  map_one' := if_pos (one_mem _)
  map_mul' g h := by
    by_cases hg : g ∈ orientationPreserving <;> by_cases hh : h ∈ orientationPreserving <;>
      simp [mul_mem_orientationPreserving_iff, hg, hh]

/-- The kernel consists of the orientation-preserving isometries. -/
theorem orientationSign_eq_one_iff {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    orientationSign g = 1 ↔ g ∈ orientationPreserving := by
  by_cases hg : g ∈ orientationPreserving <;> simp [orientationSign, hg]

/-- A reflection in a plane reverses the orientation. -/
theorem Wall.orientationSign_refl (u : Wall) : orientationSign u.refl = -1 := by
  have h : u.refl ∉ orientationPreserving := fun h => reflection_notMem_orientationPreserving <|
    (orientationPreserving.mul_mem_cancel_left ⟨u.reflMatrix, rfl⟩).1 h
  simp [orientationSign, h]

end Hyperbolic
