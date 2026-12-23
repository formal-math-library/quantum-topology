import Canon.Lemmas.FurtherNotions.CentralEnd.Compatibilities

/-!
# The action of monoidal involutions by precomposition

The central functors `J` from `E` are the braided functors from `E` to the central endomorphisms. A
braided autoequivalence `α` of `E` sends `J` to the composite of `α` and `J`, and a monoidal
isomorphism `α ≅ β` gives an isomorphism between the two composites. For an automorphism of the
identity functor this is the involution `HigherFusion.CentralCat.twist`.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion FurtherProofs.MultifusionClassification

namespace FurtherNotions.CentralEnd

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- **The action of a monoidal involution `θ` of `E` is precomposition**: on a linear Gray category
`X` with the functor `J` from `E` to its central endomorphisms it is the identity of `X`, with the
isomorphism from `J` to `J` that is `J (θ e)` at `e`. -/
theorem twist_eq_isoWhiskerRight (θ : MonoidalInvolution E) (X : CentralCat.{w, u} k ι E) :
    ((CentralCat.twist θ).app X).functor = 𝟙 X.toGrayCat ∧
      compatIso ((CentralCat.twist θ).app X).compat =
        Functor.isoWhiskerRight θ.natIso X.central.lift :=
  ⟨rfl, Iso.ext (NatTrans.ext (funext fun e => CentralEnd.hom_ext fun i =>
    CentralCat.Hom.twist_app θ X i e))⟩

end FurtherNotions.CentralEnd
