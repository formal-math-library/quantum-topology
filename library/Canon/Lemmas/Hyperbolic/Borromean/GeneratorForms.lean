/-
The six generators of the Borromean group as translations and parabolic matrices.
-/
import Canon.Lemmas.Hyperbolic.Borromean.Generators
import Canon.Lemmas.Hyperbolic.Rigidity.ParabolicMatrix

/-!
# The six generators of the Borromean group in explicit form

The six generators `Hyperbolic.Borromean.gen` of the Borromean group are the translations by `2`
and by `4 i` and the Möbius transformations of the parabolic matrices
`Hyperbolic.parabolicMatrix p c` with `(p, c) = (0, 2)`, `(i, 2)`, `(1, i)`, `(i, -i)`.
-/

open Matrix Complex

noncomputable section

namespace Hyperbolic

namespace Borromean

open UpperHalfSpace

/-- The entries of the complex matrix of a generator, from the real and imaginary parts of the
Gaussian integers. -/
theorem toSL_genMatrix_apply (k : Fin 6) (i j : Fin 2) :
    Picard.toSL (genMatrix k) i j =
      ((genMatrix k i j).re : ℂ) + ((genMatrix k i j).im : ℂ) * I := by
  rw [Picard.toSL_apply, GaussianInt.toComplex_def]

/-- The generator `X` is the translation by `2`. -/
theorem gen_zero : gen 0 = translation 2 := by
  rw [gen_eq_moebius, ← moebius_translationMatrix]
  congr 1
  refine Geodesic.ext_entries ?_ ?_ ?_ ?_ <;> rw [toSL_genMatrix_apply] <;>
    simp [genMatrix, translationMatrix]

/-- The generator `W` is the Möbius transformation `z ↦ z / (2 z + 1)`. -/
theorem gen_one : gen 1 = moebius (parabolicMatrix 0 2) := by
  rw [gen_eq_moebius]
  congr 1
  refine Geodesic.ext_entries ?_ ?_ ?_ ?_ <;> rw [toSL_genMatrix_apply] <;>
    simp [genMatrix, parabolicMatrix]

/-- The generator `T` is the translation by `4 i`. -/
theorem gen_two : gen 2 = translation (4 * I) := by
  rw [gen_eq_moebius, ← moebius_translationMatrix]
  congr 1
  refine Geodesic.ext_entries ?_ ?_ ?_ ?_ <;> rw [toSL_genMatrix_apply] <;>
    simp [genMatrix, translationMatrix]

/-- The generator `V` is the Möbius transformation of the parabolic matrix with fixed point `i`
and parameter `2`. -/
theorem gen_three : gen 3 = moebius (parabolicMatrix I 2) := by
  rw [gen_eq_moebius]
  congr 1
  refine Geodesic.ext_entries ?_ ?_ ?_ ?_ <;> rw [toSL_genMatrix_apply] <;>
    simp [genMatrix, parabolicMatrix]
  ring

/-- The generator `Y` is the Möbius transformation of the parabolic matrix with fixed point `1`
and parameter `i`. -/
theorem gen_four : gen 4 = moebius (parabolicMatrix 1 I) := by
  rw [gen_eq_moebius]
  congr 1
  refine Geodesic.ext_entries ?_ ?_ ?_ ?_ <;> rw [toSL_genMatrix_apply] <;>
    simp [genMatrix, parabolicMatrix]
  ring

/-- The generator `Z` is the Möbius transformation of the parabolic matrix with fixed point `i`
and parameter `-i`. -/
theorem gen_five : gen 5 = moebius (parabolicMatrix I (-I)) := by
  rw [gen_eq_moebius]
  congr 1
  refine Geodesic.ext_entries ?_ ?_ ?_ ?_ <;> rw [toSL_genMatrix_apply] <;>
    simp [genMatrix, parabolicMatrix]
  norm_num

end Borromean

end Hyperbolic
