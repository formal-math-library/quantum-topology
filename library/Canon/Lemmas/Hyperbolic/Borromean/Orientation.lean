/-
The group of the Borromean rings consists of Möbius transformations.
-/
import Canon.Lemmas.Hyperbolic.Borromean.Congruence

/-!
# The group of the Borromean rings preserves orientation

An isometry of the group `Hyperbolic.Borromean.group` is a product of reflections in the faces of
the chamber with an even number of factors of each colour, so with an even number of factors in
all. Each reflection is a Möbius transformation composed with the complex conjugation, hence such
a product is a Möbius transformation.

* `Hyperbolic.Borromean.group_le_orientationPreserving`: the group lies in the image of
  `SL(2, ℂ)`.
-/

open Matrix

namespace Hyperbolic

namespace Borromean

/-- The sign of a residue modulo `2` is `1` only for the class of the even numbers. -/
theorem eq_zero_of_signOf_eq_one {a : ZMod 2} (h : signOf a = 1) : a = 0 := by
  revert a
  decide

/-- **The group of the Borromean rings preserves orientation**: each of its isometries is the
Möbius transformation of a matrix of `SL(2, ℂ)`, indeed of the Picard group. -/
theorem group_le_orientationPreserving : group ≤ orientationPreserving := by
  intro g hg
  obtain ⟨M, k, -, h1, h2⟩ := exists_matrix_label_of_mem_labelled (x := (g, 1)) hg
  change g = _ at h1
  change (1 : Fin 3 → ℤˣ) = _ at h2
  have hchi : chi M = 0 := eq_zero_of_signOf_eq_one (congrFun h2 2).symm
  have hsum : chi M + psi M = 0 := eq_zero_of_signOf_eq_one (congrFun h2 0).symm
  have hpsi : psi M = 0 := by rwa [hchi, zero_add] at hsum
  have hk : (k : ZMod 2) = 0 := by
    have := eq_zero_of_signOf_eq_one (congrFun h2 1).symm
    rwa [hpsi, add_zero] at this
  obtain ⟨m, rfl⟩ := ZMod.natCast_eq_zero_iff_even.1 hk
  have hr : reflection ^ (m + m) = 1 := by
    rw [← two_mul, pow_mul, pow_two, reflection_mul_reflection, one_pow]
  rw [hr, mul_one] at h1
  exact ⟨Picard.toSL M, h1.symm⟩

end Borromean

end Hyperbolic
