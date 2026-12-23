/-
Equivalences between monoidal homomorphisms that respect tensor products respect units.
-/
import Canon.Lemmas.Bicategory.LiftComparison
import Canon.Lemmas.Bicategory.OverUnits
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit.UnitFactor

/-!
# The unit cell of an equivalence

Let `θ` be an equivalence between the pseudofunctors below two monoidal homomorphisms `K` and `K'`,
with cells for the tensor products. Then the unit 1-morphism of `K` followed by `θ` is isomorphic to
the unit 1-morphism of `K'`: by the right unitors their tensor products with the component of `θ` at
the unit are isomorphic, and this component can be cancelled.

## Main results

* `FurtherProofs.EmergentFermions.exists_unitModCell`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory TensorComparison MonoidalHomomorphismData FurtherNotions.UnitUnique
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {SA : TensorAssociator A} {SD : TensorAssociator D} {UA : TensorUnit SA} {UD : TensorUnit SD}

/-- An equivalence between monoidal homomorphisms respects units if it respects tensor products. -/
theorem exists_unitModCell {K K' : MonoidalHomomorphismData UA UD}
    (θ : K.toPseudofunctor ⟶ K'.toPseudofunctor) (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a))
    (m : ∀ a b, TensorModCell K.χ.hom K'.χ.hom θ a b) :
    Nonempty (UnitModCell K.ι.hom K'.ι.hom θ) := by
  let I := UA.unit
  let i := K.ι.hom ≫ θ.app I
  let j : K.tensorEnd (𝟙 (K.obj I)) K.ι.hom ≫ θ.app (SA.tensorObj I I) ≅ K'.tensorEnd (θ.app I) i :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ (m I I).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorator SD.tensor _ _ _ _ ≪≫ SD.tensorHomIso (λ_ _) (Iso.refl i)) _
  let k : K'.tensorEnd (θ.app I) i ≫ K'.map (UA.rApp I) ≅
      K'.tensorEnd (θ.app I) K'.ι.hom ≫ K'.map (UA.rApp I) :=
    whiskerRightIso j.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (θ.naturality (UA.rApp I)).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (K.δEndSquare I).symm _ ≪≫ whiskerRightIso (ρ_ _) _ ≪≫
      K'.δEndSquareAt (θ.app I)
  obtain ⟨k⟩ := nonempty_iso_of_comp_right (SymBicatGeneral.isEquivalence_pseudofunctor_map
    K'.toPseudofunctor (isEquivalence_rApp UA I)) k
  obtain ⟨k⟩ := nonempty_iso_of_comp_right (isEquivalence_χApp (G := K') I I) k
  let t (x : UD.unit ⟶ K'.obj I) : SD.tensorHom (θ.app I) (𝟙 UD.unit) ≫
      SD.tensorHom (𝟙 (K'.obj I)) x ≅ SD.tensorHom (θ.app I) x :=
    tensorator SD.tensor _ _ _ _ ≪≫ SD.tensorHomIso (ρ_ _) (λ_ _)
  obtain ⟨k⟩ := nonempty_iso_of_comp (SymBicatGeneral.isEquivalence_tensorHom SD (hθ I) (.id _))
    (t i ≪≫ k ≪≫ (t K'.ι.hom).symm)
  have := UD.isEquivalence_tensorLeft ⟨K'.ι.inv, ⟨K'.ι.unit⟩, ⟨K'.ι.counit⟩⟩ UD.unit (K'.obj I)
  exact ⟨((((Bicategory.Prod.sectR (K'.obj I) D).toPseudofunctor.comp SD.tensor).mapFunctor _
    _).preimageIso k)⟩

end FurtherProofs.EmergentFermions
