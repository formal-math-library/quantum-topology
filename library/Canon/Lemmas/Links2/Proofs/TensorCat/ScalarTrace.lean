import Canon.Bridge.Proofs.StateSum.Category
import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Lemmas.Links2.Proofs.TensorCat.HopfLinkScalar
import Canon.Other.Proofs.Lemmas.Category.Modular.Transparency

/-!
# The trace of a spherical fusion category as a family of linear forms

The linear forms `Canon.scalarTrace` exist for the pivotal fusion categories, the linear forms
`StateSum.sphericalTrace` for the additive spherical categories.  A pivotal fusion category is an
additive spherical category exactly if it is spherical, and then the two families agree.

## Main results

* `Published2.Links.TensorCat.isAdditiveSpherical_iff_isSpherical`: the common domain.
* `Published2.Links.TensorCat.scalarTrace_eq_sphericalTrace`: the two linear forms agree there.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [Canon.IsFusionCategory k C]

variable (C) in
/-- A pivotal fusion category is an additive spherical category exactly if it is spherical. -/
theorem isAdditiveSpherical_iff_isSpherical [P : Canon.PivotalCategory C] :
    letI := pivotalEquiv C P
    IsAdditiveSpherical k C ↔ Canon.IsSpherical C := by
  let Q := pivotalEquiv C P
  have hF := IsFusion.of_otherFusionCategory k C
  refine ⟨fun h => ⟨fun f => (h.leftTrace_eq_rightTrace f).symm⟩, fun h => ?_⟩
  have hS : IsSpherical C := ⟨fun f => (h.trace_eq f).symm⟩
  exact IsAdditiveSpherical.of_isFusion k

/-- In a fusion category with a pivotal structure for which it is spherical, the two traces on the
endomorphisms of an object, with values in the ground field, are the same linear form. -/
theorem scalarTrace_eq_sphericalTrace [P : PivotalCategoryB C] [IsAdditiveSpherical k C] (X : C) :
    letI := (pivotalEquiv C).symm P
    Canon.scalarTrace k X = StateSum.sphericalTrace k X := by
  let Q := (pivotalEquiv C).symm P
  exact LinearMap.ext fun f => StateSum.endScalar_catTrace_eq_sphericalTrace (fun _ => rfl) f

end Published2.Links.TensorCat
