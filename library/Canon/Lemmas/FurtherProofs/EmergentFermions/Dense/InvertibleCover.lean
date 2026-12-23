import Canon.Lemmas.Bicategory.MapDualPair
import Canon.Lemmas.Bicategory.Monoidal.DualPairAdjoints
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Lemmas.HigherFusion.FusionTwo.DualCondensate
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.SimpleCover

/-!
# Fusion 2-categories covered by invertible objects

An object with an inverse for the tensor product has a right dual. So a finite semisimple linear
monoidal 2-category with simple unit is a fusion 2-category as soon as its simple objects are
invertible, or its objects are covered by the values of a monoidal homomorphism from a monoidal
bicategory with invertible objects.

## Main results

* `FurtherProofs.EmergentFermions.exists_dualPair_of_equivalence`: invertible objects have duals.
* `FurtherProofs.EmergentFermions.isFusionTwoCategory_of_invertible` and
  `FurtherProofs.EmergentFermions.isFusionTwoCategory_of_cover`: the fusion 2-categories.
-/

universe w w₁ w₂ v v₂ u u₂

open CategoryTheory Bicategory
open Checks.MonoidalBicategory (isEquivalence_app)
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {B : Type u} [Bicategory.{w₁, v} B] {MB : MonoidalBicategory B}

/-- An object with an inverse has a right dual. -/
theorem exists_dualPair_of_equivalence {x y : B}
    (e : Bicategory.Equivalence (MB.tensorObj x y) MB.tensorUnit.unit)
    (e' : Bicategory.Equivalence (MB.tensorObj y x) MB.tensorUnit.unit) :
    ∃ P : MB.DualPair, P.left = x := by
  have he : Bicategory.IsEquivalence e.hom := ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  have he' : Bicategory.IsEquivalence e'.inv := ⟨e'.hom, ⟨e'.counit.symm⟩, ⟨e'.unit.symm⟩⟩
  have ht {a b a' b' : B} {f : a ⟶ b} {g : a' ⟶ b'} (hf : Bicategory.IsEquivalence f)
      (hg : Bicategory.IsEquivalence g) : Bicategory.IsEquivalence (MB.tensorHom f g) :=
    SymBicatGeneral.isEquivalence_tensorHom MB.toTensorAssociator hf hg
  obtain ⟨P, h, -⟩ := MB.exists_dualPair_of_isEquivalence e.hom e'.inv
    ((isEquivalence_app MB.tensorUnit.rightUnitor.symm x).comp ((ht (.id x) he').comp
      ((isEquivalence_app MB.associator.symm ((x, y), x)).comp ((ht he (.id x)).comp
        (isEquivalence_app MB.tensorUnit.leftUnitor x)))))
    ((isEquivalence_app MB.tensorUnit.leftUnitor.symm y).comp ((ht he' (.id y)).comp
      ((isEquivalence_app MB.associator ((y, x), y)).comp ((ht (.id y) he).comp
        (isEquivalence_app MB.tensorUnit.rightUnitor y)))))
  exact ⟨P, h⟩

variable {N : Type u₂} [Bicategory.{w₂, v₂} N] {MN : MonoidalBicategory N} {k : Type w} [Field k]
  [IsAlgClosed k] [CharZero k] [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)]

/-- A finite semisimple monoidal 2-category that is covered by objects with right duals is a fusion
2-category. -/
theorem isFusionTwoCategory_of_dualPair (hN : MN.IsLinear k) [LocallyLinear k N]
    (hf : IsFiniteSemisimpleTwoCategory N k) (hu : Simple (𝟙 MN.tensorUnit.unit)) {ι : Type*}
    {R : ι → N} (hR : ∀ i, ∃ P : MN.DualPair, P.left = R i)
    (hc : ∀ X, ∃ c : ObjectCover R X, ∑ i, c.part i = 𝟙 (𝟙 X)) : IsFusionTwoCategory k MN := by
  have hr (X : N) : ∃ P : MN.DualPair, P.left = X := by
    obtain ⟨c, hc⟩ := hc X
    have key {Z : N} (hZ : ∃ P : MN.DualPair, P.left = Z) {b : X ⟶ Z} {p : Z ⟶ X}
        (s : 𝟙 X ⟶ b ≫ p) (r : b ≫ p ⟶ 𝟙 X) : ∃ (P : MN.DualPair) (ι : X ⟶ P.left)
          (π : P.left ⟶ X) (s' : 𝟙 X ⟶ ι ≫ π) (r' : ι ≫ π ⟶ 𝟙 X), s' ≫ r' = s ≫ r := by
      obtain ⟨P, rfl⟩ := hZ
      exact ⟨P, b, p, s, r, rfl⟩
    choose P ι π s r h using fun i => key (hR (c.obj i)) (c.sec i) (c.ret i)
    exact HigherFusion.exists_dualPair_of_cover hN hf P ι π s r
      ((Finset.sum_congr rfl fun i _ => h i).trans hc)
  exact
    { isLinear := hN
      isFiniteSemisimpleTwoCategory := hf
      exists_rightDual := hr
      exists_leftDual := fun X => by
        obtain ⟨P, rfl⟩ := hr X
        obtain ⟨Q, -, h⟩ := P.exists_reverse_of_hasAdjoints hf.hasAdjoints
        exact ⟨Q, h⟩
      simple_unit := hu }

/-- **A finite semisimple monoidal 2-category whose simple objects are invertible is a fusion
2-category.** -/
theorem isFusionTwoCategory_of_invertible (hN : MN.IsLinear k) [LocallyLinear k N]
    (hf : IsFiniteSemisimpleTwoCategory N k) (hu : Simple (𝟙 MN.tensorUnit.unit))
    (hinv : ∀ X : N, Simple (𝟙 X) → ∃ Y : N,
      Nonempty (Bicategory.Equivalence (MN.tensorObj X Y) MN.tensorUnit.unit) ∧
        Nonempty (Bicategory.Equivalence (MN.tensorObj Y X) MN.tensorUnit.unit)) :
    IsFusionTwoCategory k MN :=
  isFusionTwoCategory_of_dualPair hN hf hu (R := fun X : {X : N // Simple (𝟙 X)} => X.1)
    (fun X => by
      obtain ⟨Y, ⟨e⟩, ⟨e'⟩⟩ := hinv X.1 X.2
      exact exists_dualPair_of_equivalence e e')
    (exists_cover_of_simple hf fun X hX => ⟨⟨X, hX⟩, ⟨.id X⟩⟩)

/-- **A finite semisimple monoidal 2-category that is covered by invertible objects is a fusion
2-category.** -/
theorem isFusionTwoCategory_of_cover (hN : MN.IsLinear k) [LocallyLinear k N]
    (hf : IsFiniteSemisimpleTwoCategory N k) (hu : Simple (𝟙 MN.tensorUnit.unit))
    (H : MonoidalHomomorphism MB MN)
    (hH : ∀ X, ∃ c : ObjectCover H.obj X, ∑ i, c.part i = 𝟙 (𝟙 X))
    (hB : ∀ x : B, ∃ y : B,
      Nonempty (Bicategory.Equivalence (MB.tensorObj x y) MB.tensorUnit.unit) ∧
        Nonempty (Bicategory.Equivalence (MB.tensorObj y x) MB.tensorUnit.unit)) :
    IsFusionTwoCategory k MN :=
  isFusionTwoCategory_of_dualPair hN hf hu (fun x => by
    obtain ⟨y, ⟨e⟩, ⟨e'⟩⟩ := hB x
    obtain ⟨P, rfl⟩ := exists_dualPair_of_equivalence e e'
    exact ⟨H.mapDualPair P, rfl⟩) hH

end FurtherProofs.EmergentFermions
