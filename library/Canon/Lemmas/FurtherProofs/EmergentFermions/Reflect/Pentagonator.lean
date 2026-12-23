/-
Pentagonators passed back along a homomorphism.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.PentagonatorOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.Unit

/-!
# A pentagonator passes back

Let `P : A ⥤ᵖ D` be a homomorphism that is an equivalence on every category of 1-morphisms,
between bicategories with tensor products and associators that correspond along it.  Then every
pentagonator of `D` has one of `A` over it, and that satisfies the associahedron axiom if the
former does.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

open TensorComparison in
/-- **A pentagonator passes back**, with its law. -/
theorem exists_pentagonatorOver {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] {SA : TensorAssociator A} {SD : TensorAssociator D}
    (U : TensorUnit SD) (P : A ⥤ᵖ D) [∀ a b : A, (P.mapFunctor a b).IsEquivalence]
    (χ : Bicategory.Equivalence ((P.prod P).comp SD.tensor) (SA.tensor.comp P))
    (u : A) (ι : Bicategory.Equivalence U.unit (P.obj u))
    (ω : ∀ x y z, AssocCell χ.hom x y z) (hω : AssocCellNatural χ.hom ω)
    (π : Pentagonator SD) (hπ : π.Associahedron) :
    ∃ π' : Pentagonator SA, π'.Associahedron ∧ HTA1 χ.hom ω π' π := by
  obtain ⟨l, r, γ, δ, hγ, hδ⟩ := exists_unitOver U P χ u ι
  let H : MonoidalHomomorphismData (⟨u, l, r⟩ : TensorUnit SA) U :=
    { toPseudofunctor := P
      χ := χ
      ι := ι
      ω := ω
      ω_naturality := hω
      γ := γ
      γ_naturality := hγ
      δ := δ
      δ_naturality := hδ }
  exact ⟨pentagonatorOver H π, associahedron_pentagonatorOver π hπ, hta1_pentagonatorOver H π⟩

end FurtherProofs.EmergentFermions
