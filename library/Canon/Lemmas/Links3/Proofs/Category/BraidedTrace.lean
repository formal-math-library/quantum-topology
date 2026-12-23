import Canon.Lemmas.Pivotal.Ribbon
import Canon.Other.Proofs.Lemmas.Category.Braided.Trace

/-!
# The trace closed by a braiding

In a braided monoidal category with right duals an endomorphism `f : X ⟶ X` is closed up by a
coevaluation, the inverse braiding of `Xᘁ` with `X` and an evaluation.  The inverse braidings are
the reverse braiding of the category, and for it this closure is the official trace
`TensorCat.ribbonTrace` with the identity as twist.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.BraidedTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {X : C}

/-- The official trace with respect to `θ`, for the reverse braiding, is the trace of `f` followed
by `θ`, closed by the inverse braiding. -/
theorem ribbonTrace_reverseBraiding (θ : 𝟭 C ≅ 𝟭 C) (f : X ⟶ X) :
    @TensorCat.ribbonTrace C _ _ (reverseBraiding C) _ θ X f =
      Canon.braidedTrace (f ≫ θ.hom.app X) :=
  @TensorCat.ribbonTrace_eq_braiding_comp_evaluation C _ _ (reverseBraiding C) _ θ X f

/-- **The braided trace** is the official trace for the reverse braiding, with the identity as
twist. -/
theorem braidedTrace_eq_ribbonTrace (f : X ⟶ X) :
    Canon.braidedTrace f =
      @TensorCat.ribbonTrace C _ _ (reverseBraiding C) _ (Iso.refl (𝟭 C)) X f :=
  (congrArg Canon.braidedTrace (Category.comp_id f).symm).trans
    (ribbonTrace_reverseBraiding (Iso.refl (𝟭 C)) f).symm

/-- **The closure by the pairing with any dual** is the official trace for the reverse braiding,
with the identity as twist. -/
theorem braidedClosure_eq_ribbonTrace (X' : C) [ExactPairing X X'] (f : X ⟶ X) :
    Canon.braidedClosure X X' f =
      @TensorCat.ribbonTrace C _ _ (reverseBraiding C) _ (Iso.refl (𝟭 C)) X f :=
  (Canon.braidedTrace_eq_closure X' f).symm.trans (braidedTrace_eq_ribbonTrace f)

end Published3.Links.BraidedTrace
