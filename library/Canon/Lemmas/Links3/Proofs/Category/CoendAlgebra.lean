import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CoendDictionary

/-!
# The coend algebra of a braided category: two versions that agree

The coend algebras of a proof in the library (`Canon.CoendAlgebra`) are the official ones
(`CategoryTheory.BraidedCategory.CoendAlgebra`), with the same object, maps, product and unit.

## Main result

* `Published3.Links.CoendAlgebra.bijective_coendOfOther`
-/

universe v u

open CategoryTheory FactorizationHomology.Bridge

namespace Published3.Links.CoendAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **Coend algebras.**  Each coend algebra of the proof is an official one, by the same object,
maps, product and unit, and each official one arises once. -/
theorem bijective_coendOfOther : Function.Bijective
    (coendOfOther : Canon.CoendAlgebra C → BraidedCategory.CoendAlgebra C) :=
  Function.bijective_iff_has_inverse.2 ⟨fun F =>
    { pt := F.X
      ι := F.ι
      dinatural := fun f => (F.dinatural _ _ f).symm
      isUniversal := fun d => F.universal d.pt d.ι fun _ _ _ _ f => (d.dinatural f).symm
      tensor_hom_ext := fun _ _ h => F.tensor_ext fun V W _ _ => h V W
      monObj := ⟨F.one, F.mul, F.one_mul, F.mul_one, F.mul_assoc⟩
      mul_ι := F.mul_ι
      one_ι := F.one_eq }, fun _ => rfl, fun _ => rfl⟩

end Published3.Links.CoendAlgebra
