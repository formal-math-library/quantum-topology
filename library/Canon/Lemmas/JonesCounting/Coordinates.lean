import Canon.Complexity.Encoding
import Canon.LinkPoly.Jones
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The coordinates of a value of the Jones polynomial

The evaluation problem of `LinkPoly.jones_evaluation_sharpP_hard` writes the value of the Jones
polynomial at `e^{πi/r}` as an element of the field `ℚ(e^{πi/r})`, by its coordinates in the
basis of the powers of `e^{πi/r}`. Here that answer is read as a complex number.

* `JonesCounting.coe_eval₂_jones`: the value in the field `ℚ(e^{πi/r})` is, as a complex number,
  the value at the point `Circle.exp (π / r)` of the unit circle.
* `JonesCounting.coe_eq_sum_repr`: an element of `ℚ(e^{πi/r})` is the sum of its coordinates
  times the powers of `e^{πi/r}`.
* `JonesCounting.map_coordinateList`: the absolute values and the signs of the numbers of
  `Complexity.coordinateList`.
-/

namespace JonesCounting

open IntermediateField LaurentPolynomial

/-- A ring homomorphism carries the value of a Laurent polynomial at a unit to the value at the
image of the unit. -/
theorem map_eval₂ {R S S' : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring S']
    (f : R →+* S) (φ : S →+* S') (x : Sˣ) (p : R[T;T⁻¹]) :
    φ (eval₂ f x p) = eval₂ (φ.comp f) (Units.map (φ : S →* S') x) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, eval₂_C_mul_T, map_mul, ← map_zpow, Units.coe_map]
    rfl

variable {r : ℕ}

/-- **The value in the number field, as a complex number.** If the unit `s` of `ℚ(e^{πi/r})` is
`e^{πi/r}`, the value at `s` of the Jones polynomial of an oriented diagram is, as a complex
number, its value at the point `Circle.exp (π / r)`. -/
theorem coe_eval₂_jones {s : (ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯)ˣ}
    (hs : ((s : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) : ℂ) =
      Complex.exp (Real.pi * Complex.I / r))
    (D : Diagram.PD) (o : D.Orientation) :
    ((eval₂ (Int.castRingHom ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) s
        (LinkPoly.jones D o) : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) : ℂ) =
      eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
        (LinkPoly.jones D o) := by
  have h := map_eval₂ (Int.castRingHom ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯)
    (algebraMap ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯ ℂ) s (LinkPoly.jones D o)
  have e1 : (algebraMap ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯ ℂ).comp
      (Int.castRingHom ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  have e2 : Units.map ((algebraMap ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯ ℂ :
      ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯ →+* ℂ) :
        ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯ →* ℂ) s =
      Circle.toUnits (Circle.exp (Real.pi / r)) := by
    ext
    rw [Units.coe_map, Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp]
    refine hs.trans ?_
    congr 1
    push_cast
    ring
  rw [e1, e2] at h
  exact h

/-- **The complex number of a list of coordinates.** In the basis of the powers of the unit `s`,
which is `e^{πi/r}`, an element of `ℚ(e^{πi/r})` is, as a complex number, the sum of its
coordinates times the powers of `e^{πi/r}`. -/
theorem coe_eq_sum_repr {s : (ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯)ˣ}
    (hs : ((s : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) : ℂ) =
      Complex.exp (Real.pi * Complex.I / r))
    {n : ℕ} {b : Module.Basis (Fin n) ℚ ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯}
    (hb : ∀ i, b i = (s : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) ^ (i : ℕ))
    (v : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) :
    (v : ℂ) = ∑ i : Fin n, ((b.repr v i : ℚ) : ℂ) *
      Complex.exp (Real.pi * Complex.I / r) ^ (i : ℕ) := by
  conv_lhs => rw [← b.sum_repr v]
  rw [IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb, IntermediateField.coe_smul, IntermediateField.coe_pow, hs, Rat.smul_def]

/-- The absolute values and the signs of the numbers of `Complexity.coordinateList`: for each
coordinate in turn, the absolute value and the sign of its numerator, then its denominator. -/
theorem map_coordinateList {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis (Fin n) ℚ V) (v : V) :
    (Complexity.coordinateList b v).map (fun z : ℤ => (z.natAbs, decide (z < 0))) =
      (List.finRange n).flatMap fun i =>
        [((b.repr v i).num.natAbs, decide ((b.repr v i).num < 0)), ((b.repr v i).den, false)] := by
  unfold Complexity.coordinateList
  rw [List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  simp

end JonesCounting
