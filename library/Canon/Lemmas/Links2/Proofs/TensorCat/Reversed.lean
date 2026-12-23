import Canon.CategoryTheory.Monoidal.MulOpposite
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.SeparableOpposite

/-!
# Finite tensor categories with the tensor product reversed

`Canon.FiniteTensorCat.reversed C` is a copy of the finite tensor category `C` with the factors of
every tensor product exchanged. Read on `C` itself, its monoidal structure is the official
multiplication opposite `CategoryTheory.MonoidalCategory.mulOpposite`, which is also the structure
of the opposite `PrTensor.TensCat.mulOpposite` of a tensor category in the presentable setting.

## Main results

* `Published2.Links.Reversed.monoidal`: the identity of `C` is monoidal for the two structures.
* `Published2.Links.Reversed.equivalence`: it is an equivalence of categories, linear by
  `Published2.Links.Reversed.linear`.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite Canon

universe w v u

noncomputable section

namespace Published2.Links.Reversed

variable {k : Type w} [Field k] (C : FiniteTensorCat.{w, v, u} k)

/-- The objects and morphisms of the reversed category, read in the category. -/
def equivalence : C.reversed.carrier ≌ C.carrier := unmopEquiv C.carrier

/-- The reading changes neither sums nor scalar multiples of morphisms. -/
theorem linear : ∃ _ : (equivalence C).functor.Additive, (equivalence C).functor.Linear k :=
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩

/-- **The reversed tensor product** is the official multiplication opposite: the reading is a
monoidal functor to `C` with this monoidal structure, and its constraints are identities. -/
def monoidal : @Functor.CoreMonoidal C.reversed.carrier _ _ C.carrier _ (mulOpposite C.carrier)
    (equivalence C).functor :=
  @Functor.CoreMonoidal.mk C.reversed.carrier _ _ C.carrier _ (mulOpposite C.carrier)
    (equivalence C).functor (Iso.refl _) (fun _ _ => Iso.refl _)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun X Y Z => show Z.unmop ◁ 𝟙 (Y.unmop ⊗ X.unmop) ≫ 𝟙 (Z.unmop ⊗ (Y.unmop ⊗ X.unmop)) ≫
        (α_ Z.unmop Y.unmop X.unmop).inv =
      (α_ Z.unmop Y.unmop X.unmop).inv ≫ 𝟙 (Z.unmop ⊗ Y.unmop) ▷ X.unmop ≫
        𝟙 ((Z.unmop ⊗ Y.unmop) ⊗ X.unmop) by simp)
    (fun X => show (ρ_ X.unmop).hom = X.unmop ◁ 𝟙 (𝟙_ C.carrier) ≫ 𝟙 (X.unmop ⊗ 𝟙_ C.carrier) ≫
      (ρ_ X.unmop).hom by simp)
    (fun X => show (λ_ X.unmop).hom = 𝟙 (𝟙_ C.carrier) ▷ X.unmop ≫ 𝟙 (𝟙_ C.carrier ⊗ X.unmop) ≫
      (λ_ X.unmop).hom by simp)

end Published2.Links.Reversed
