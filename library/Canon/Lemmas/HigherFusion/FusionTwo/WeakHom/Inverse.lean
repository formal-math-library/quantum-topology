import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Identity
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.InverseFactor

/-!
# Inverses of weak compatible monoidal equivalences

## Main results

* `HigherFusion.IdentifiedMultifusion.WeakHom.exists_comp_equiv_id`: right inverses.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory Limits

noncomputable section

namespace HigherFusion

open LinearGrayCat

variable {k : Type w} [Field k]

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]

namespace IdentifiedMultifusion

variable {X Y : IdentifiedMultifusion.{w, u} (k := k) π}

namespace WeakHom

/-- **Weak compatible monoidal equivalences have right inverses**, up to equivalence. -/
theorem exists_comp_equiv_id (H : WeakHom X Y) :
    ∃ K : WeakHom Y X, H.comp K ≈ WeakHom.id X := by
  have h (a b) := (X.identification.isMultifusion.isFiniteSemisimpleTwoCategory.isFiniteSemisimple
    a b).1
  have := fun a b => (h a b).toHasFiniteBiproducts
  obtain ⟨L, θ, hL, hθ⟩ := exists_monoidal_inverse
    (X.toCentralCat.toGrayCat.isLinear_monoidalBicategory 0)
    (Y.toCentralCat.toGrayCat.isLinear_monoidalBicategory 0)
    (fun a b => (h a b).toIsIdempotentComplete) H.isLinearBiequivalence
  obtain ⟨ψ, e, ht, hu, hψ⟩ := SymBicatGeneral.exists_rightInverse
    θ.toMonoidalTransformationData hθ
  let ψ' : MonoidalTransformation (FurtherNotions.compHomomorphism H.hom L) (WeakHom.id X).hom :=
    .ofData ψ (SymBicatGeneral.isMonoidalTransformation_of_comp _ hθ ψ
      θ.isMonoidalTransformation (e.isMonoidalTransformation ht hu
        (SymBicatGeneral.isMonoidalTransformation_idMTD _)))
  obtain ⟨K, -, hK⟩ := H.exists_comp_eq_of_hom ((WeakHom.id X).transport ψ' hψ) hL rfl
  exact ⟨K, hK ▸ ⟨(WeakHom.id X).transportEquivalence ψ' hψ⟩⟩

end WeakHom

end IdentifiedMultifusion

end HigherFusion
