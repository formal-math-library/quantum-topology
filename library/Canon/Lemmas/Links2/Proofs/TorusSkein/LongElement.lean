import Canon.Other.Proofs.Lemmas.Skein.Torus.ThreeGenerator.Spanning
import Canon.Published.Skein.CubicRelator

/-!
# The cubic relator of the skein algebra of the torus

The proofs form the cubic relation of the skein algebra of the torus,
`Canon.Skein.Torus.ThreeGenerator.longElement`, for a family of three elements of an algebra. It is
the official cubic relator `Published.Skein.cubicRelator` of this family.

## Main results

* `Published2.Links.TorusSkein.longElement_eq`: the two elements are equal.
-/

namespace Published2.Links.TorusSkein

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- The cubic relation that the proofs use for three elements of an algebra is the official cubic
relator of these elements. -/
theorem longElement_eq (A : Rˣ) (x : Fin 3 → B) :
    Canon.Skein.Torus.ThreeGenerator.longElement A x = Published.Skein.cubicRelator A x := by
  have h : ((A ^ (-2 : ℤ) : Rˣ) : R) = ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [zpow_neg, ← inv_zpow, zpow_ofNat, Units.val_pow_eq_pow_val]
  simp only [Canon.Skein.Torus.ThreeGenerator.longElement, Published.Skein.cubicRelator, h,
    Units.val_pow_eq_pow_val, Algebra.algebraMap_eq_smul_one, add_smul]
  abel

end Published2.Links.TorusSkein
