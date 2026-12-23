import Canon.Lemmas.TensorCat.VecG.SVecBridge
import Canon.Published.TensorCategory.ForgetGradingMonoidal

/-!
# The fibre functor of `ℤ/2`-graded vector spaces

The forgetful functor from the category `Vec_G^ω` of graded vector spaces to vector spaces is
monoidal when the 3-cocycle `ω` is trivial.  `Published.TensorCategory.forgetGradingMonoidal` is
this monoidal structure for every group and every commutative ring of coefficients, and
`TensorCat.VecG.toFGModuleCatMonoidal` is the case of complex vector spaces graded by `ℤ/2`.

## Main results

* `Published.Links.FibreFunctorParity.toFGModuleCat_eq`: the two forgetful functors agree.
* `Published.Links.FibreFunctorParity.toFGModuleCatMonoidal_eq`: their monoidal structures agree.
-/

open CategoryTheory TensorCat groupCohomology

namespace Published.Links.FibreFunctorParity

variable {ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ}

/-- A 3-cocycle is trivial if all its values are one. -/
theorem eq_one_iff : ω = 1 ↔ ∀ a b c, ω.1 a b c = 1 :=
  ⟨fun h _ _ _ => by rw [h]; rfl,
    fun h => Subtype.ext (funext fun a => funext fun b => funext fun c => h a b c)⟩

/-- On complex vector spaces graded by `ℤ/2`, `TensorCat.VecG.toFGModuleCat` is the forgetful
functor `Published.TensorCategory.forgetGrading`. -/
theorem toFGModuleCat_eq (ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) :
    VecG.toFGModuleCat ω = Published.TensorCategory.forgetGrading ℂ ω := rfl

/-- **The fibre functors agree.**  On complex vector spaces graded by `ℤ/2`, for the trivial
3-cocycle, the monoidal structure `TensorCat.VecG.toFGModuleCatMonoidal` on the forgetful functor is
`Published.TensorCategory.forgetGradingMonoidal`: the isomorphisms for the unit object and for the
tensor products are the same. -/
theorem toFGModuleCatMonoidal_eq (h : ω = 1) :
    VecG.toFGModuleCatMonoidal (eq_one_iff.1 h) =
      Published.TensorCategory.forgetGradingMonoidal h := rfl

end Published.Links.FibreFunctorParity
