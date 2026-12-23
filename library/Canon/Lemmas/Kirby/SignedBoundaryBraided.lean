/-
The braided structures of the functors to and from cobordisms with signatures.
-/
import Canon.Kirby.SignedCobordismCategory
import Canon.Lemmas.CategoryTheory.Monoidal.TensoratorExt

/-!
# The braided structures of the functors to and from cobordisms with signatures

The quotient functor from 2-handlebodies to cobordisms with signatures and the functor that
forgets signatures have one braided monoidal structure each whose comparison maps are identities.

## Main results

* `Kirby.eq_signedBoundaryFunctor_braided_iff`: the pair of structures is the only one with
  identity comparison maps.
* `Kirby.signedBoundaryFunctor_braided_comp_eq`: the composite of the two structures is that of
  the front boundary functor.
-/

open CategoryTheory MonoidalCategory

namespace Kirby

/-- The braided monoidal structures of the quotient functors `4HB ⥤ 3Cob^σ ⥤ 3Cob` are the only
ones whose comparison maps `F X ⊗ F Y ⟶ F (X ⊗ Y)` are identities. -/
theorem eq_signedBoundaryFunctor_braided_iff
    (m : signedBoundaryFunctor.Braided × forgetSignature.Braided) :
    m = signedBoundaryFunctor_braided ↔
      (∀ X Y : HandlebodyCat, m.1.toLaxMonoidal.μ X Y = 𝟙 _) ∧
        ∀ X Y : SignedCobordismCat, m.2.toLaxMonoidal.μ X Y = 𝟙 _ := by
  constructor
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext (Functor.Braided.ext_of_μ h₁) (Functor.Braided.ext_of_μ h₂)

/-- Composed, the braided structures of the two functors are the braided structure of the front
boundary functor `4HB ⥤ 3Cob`. -/
theorem signedBoundaryFunctor_braided_comp_eq :
    (inferInstance : (signedBoundaryFunctor ⋙ forgetSignature).Braided) =
      boundaryFunctor_braided := by
  refine Functor.Braided.ext_of_μ fun X Y => ?_
  exact (Category.id_comp _).trans (forgetSignature.map_id _)

end Kirby
