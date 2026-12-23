/-
Examples of group actions on algebras.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Examples of group actions on algebras

A group acts on its functions by translations, and the group of the signs acts on the Gaussian
integers by the conjugation.  It also acts on the complex numbers by linear reflections that are no
homomorphisms of rings.
-/

namespace Published.TensorCategory.GaloisActions

universe u

/-- The action of a group on its functions by translations. -/
def translation (R G : Type u) [CommRing R] [Group G] : G →* Module.End R (G → R) where
  toFun g := LinearMap.funLeft R R (· * g)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_assoc]

/-- The conjugation of the Gaussian integers, as an action of a group of order `2`. -/
def conjugation : ℤˣ →* Module.End ℤ GaussianInt where
  toFun u :=
    { toFun := fun z => ⟨z.re, u * z.im⟩
      map_add' := fun z w => by ext <;> simp [mul_add]
      map_smul' := fun n z => by ext <;> simp [mul_left_comm] }
  map_one' := by ext <;> simp
  map_mul' u v := by ext <;> simp [mul_assoc]

/-- A linear reflection of the complex numbers that fixes `1` and changes the sign of `1 + i`. -/
noncomputable def reflection : ℤˣ →* Module.End ℝ ℂ where
  toFun u :=
    { toFun := fun z => (z.re - z.im : ℝ) + ((u : ℤ) : ℝ) * z.im * (1 + Complex.I)
      map_add' := fun z w => by apply Complex.ext <;> simp <;> ring
      map_smul' := fun r z => by apply Complex.ext <;> simp <;> ring }
  map_one' := LinearMap.ext fun z => by apply Complex.ext <;> simp
  map_mul' u v := LinearMap.ext fun z => by apply Complex.ext <;> simp [mul_assoc]

end Published.TensorCategory.GaloisActions
