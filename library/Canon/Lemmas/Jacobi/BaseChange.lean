import Canon.Jacobi.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Basic

/-!
# Extension of the coefficients of diagrams from the rational to the complex numbers

The extension of coefficients from `ℚ` to `ℂ` of the spaces of Jacobi diagrams is injective: a
rational linear form that does not vanish on a combination of graphs extends to a complex linear
form on the combinations with complex coefficients.
-/

noncomputable section

namespace Jacobi

namespace Space

variable {L : Type*} [DecidableEq L]

/-- The extension of the coefficients commutes with the projection onto the part with a given
number of trivalent vertices. -/
theorem baseChange_vertexProj {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ)
    (x : Space R Empty) :
    baseChange φ Empty (vertexProj R Empty d x) = vertexProj S Empty d (baseChange φ Empty x) := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, map_smulₛₗ, ha]
  | hof n D =>
    rw [baseChange_of, vertexProj_of, vertexProj_of, apply_ite (baseChange φ Empty), baseChange_of,
      map_zero]

/-- The complex linear form on complex combinations of graphs that extends a rational linear
form on rational combinations. -/
def extendDual (f : Space ℚ L →ₗ[ℚ] ℚ) : Space ℂ L →ₗ[ℂ] ℂ :=
  Space.lift (fun n D => ((f (Space.of ℚ n D) : ℚ) : ℂ))
    (fun n D e => by rw [Space.of_relabel])
    (fun n D v i j hij => by rw [Space.of_swap_slots _ D v hij, map_neg, Rat.cast_neg])
    (fun n D v w hvw h => by rw [Space.of_ihx _ D hvw h, map_add, Rat.cast_add])

/-- On a rational combination of graphs the extended form takes the value of the rational
form. -/
theorem extendDual_baseChange (f : Space ℚ L →ₗ[ℚ] ℚ) (x : Space ℚ L) :
    extendDual f (baseChange (algebraMap ℚ ℂ) L x) = ((f x : ℚ) : ℂ) := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D => rw [baseChange_of, extendDual, Space.lift_of]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, Rat.cast_add]
  | hsmul r x hx =>
    rw [LinearMap.map_smulₛₗ, map_smul, hx, map_smul, smul_eq_mul, smul_eq_mul, Rat.cast_mul]
    rfl

/-- The extension of the coefficients of the space of diagrams from the rational to the complex
numbers is injective. -/
theorem baseChange_rat_complex_injective :
    Function.Injective (baseChange (algebraMap ℚ ℂ) L) := by
  intro x y hxy
  rw [← sub_eq_zero]
  have h0 : baseChange (algebraMap ℚ ℂ) L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro f
  have h1 := extendDual_baseChange f (x - y)
  rw [h0, map_zero] at h1
  exact_mod_cast h1.symm

end Space

end Jacobi

end
