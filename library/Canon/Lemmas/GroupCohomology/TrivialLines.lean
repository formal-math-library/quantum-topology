/-
The maps of four complex numbers that are linear in two of them and conjugate-linear in the
other two.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Isometries of trivial hermitian lines

For a complex number `s`, the map `(a, b, c, d) ↦ s * a * conj b * c * conj d` of four complex
numbers is linear in `a` and `c` and conjugate-linear in `b` and `d`.  When `s` has modulus one
it is an isometry from the tensor product of the trivial hermitian line `ℂ`, its inverse, the
line again and its inverse again to `ℂ`; these are the isometries of a 2-cocycle with values in
the trivial hermitian lines.

* `groupCohomology.quadForm s`: the map, bundled.
-/

open scoped ComplexConjugate

namespace groupCohomology

/-- The map `(a, b, c, d) ↦ s * a * conj b * c * conj d` of four complex numbers, linear in `a`
and `c` and conjugate-linear in `b` and `d`. -/
def quadForm (s : ℂ) : ℂ →ₗ[ℂ] ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun a b => LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
      (fun c d => s * a * conj b * c * conj d)
      (by intros; ring) (by intros; simp; ring) (by intros; simp; ring)
      (by intros; simp; ring))
    (by intros; ext; simp; ring) (by intros; ext; simp; ring) (by intros; ext; simp; ring)
    (by intros; ext; simp; ring)

@[simp] theorem quadForm_apply (s a b c d : ℂ) :
    quadForm s a b c d = s * a * conj b * c * conj d := rfl

theorem norm_quadForm (s a b c d : ℂ) :
    ‖quadForm s a b c d‖ = ‖s‖ * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  simp only [quadForm_apply, norm_mul, RCLike.norm_conj]

end groupCohomology
