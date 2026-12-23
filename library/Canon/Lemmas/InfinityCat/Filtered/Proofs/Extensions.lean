import Canon.Lemmas.SharedLemmasB.Proofs.FilteredCones

/-!
# Filtered quasi-categories by extensions over the cone

A quasi-category is `κ`-filtered exactly when each of its diagrams on a `κ`-small simplicial set
`K` extends over the cone `K^▷ = K ⋆ Δ⁰`.

See more: Lurie, *Higher topos theory*, Definition 5.3.1.7.

## Main results

* `SSet.isCardinalFiltered_iff_exists_extension`
-/

universe w u

open CategoryTheory

namespace SSet

/-- **Filtered quasi-categories.**  A quasi-category `C` is `κ`-filtered exactly when every map
`p : K ⟶ C` from a simplicial set with fewer than `κ` nondegenerate simplices extends to a map
`K^▷ ⟶ C` from the cone `K^▷ = K ⋆ Δ⁰`. -/
theorem isCardinalFiltered_iff_exists_extension {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (C : SSet.{u}) [C.Quasicategory] :
    IsCardinalFiltered κ C ↔ ∀ (K : SSet.{u}) (p : K ⟶ C), HasCardinalLT K.N κ →
      ∃ q : InfinityCat.rightCone K ⟶ C, InfinityCat.rightCone.ι K ≫ q = p :=
  have : Fact κ.IsRegular := ⟨hκ⟩
  SharedLemmasB.isCardinalFiltered_iff κ C

end SSet
