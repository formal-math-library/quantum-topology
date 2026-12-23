/-
The balanced braided monoidal category of a balanced pseudomonoid of Cauchy complete linear
categories.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.EquivalenceLaws
import Canon.Lemmas.FurtherTheorems.CauchyTarget.OfBraided

/-!
# The category of a balanced pseudomonoid

The underlying category of a balanced pseudomonoid `P` of `2Vect_k` is a balanced braided monoidal
category, with `x ⊗ y = m (x ⊠ y)` and the components of the cells of `P` as structure isomorphisms,
and every balanced braided monoidal linear structure on a Cauchy complete category is of this kind.

* `exists_isBraidedEquivalenceOf_refl_iff`: cells make a braided monoidal category exactly when they
  satisfy the laws of a braided pseudomonoid.
* `exists_isTwist_isBraidedEquivalenceOf_refl`: the balanced category of a balanced pseudomonoid.
* `balancedPseudomonoid`, `exists_balancedPseudomonoid`: the balanced pseudomonoid of a balanced
  category.
-/

universe u v₁ u₁

open CategoryTheory Bicategory MonoidalCategory TensorCat HandleCalculus.CompletedTensor

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k] (V : CompletedSymMonBicat k)

section Cells

variable {A : TwoVect.{u, u, u + 1} k} {m : V.monoidal.tensorObj A A ⟶ A}
  {e : V.monoidal.tensorUnit.unit ⟶ A}
  {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
  {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}
  {c : m ≅ V.symmetric.braiding.bApp A A ≫ m}

/-- Cells which satisfy the pentagon, triangle and hexagon equations make a braided monoidal
category of the category `A`, for which the identity of `A` is a braided monoidal equivalence; the
components of a 2-cell that satisfies the balance equation satisfy that of a twist. -/
theorem exists_isBraidedEquivalenceOf_refl
    (hp : Pseudomonoid.PentagonLaw V.monoidal.pentagonator m α)
    (ht : Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l r)
    (hh : BalancedPseudomonoid.HexagonLaw V.symmetric.hexagonators m α c)
    (hh' : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators m α c) :
    ∃ (_ : MonoidalCategory (Ob A)) (_ : BraidedCategory (Ob A)),
      (∀ t : 𝟙 A ≅ 𝟙 A, BalancedPseudomonoid.BalanceLaw V.symmetric.syllepsis m c t →
        ∀ x y : Ob A, cellApp t.hom (x ⊗ y) =
          (β_ x y).hom ≫ (β_ y x).hom ≫ (cellApp t.hom x ⊗ₘ cellApp t.hom y)) ∧
        IsBraidedEquivalenceOf V m e α l r c (@CategoryTheory.Equivalence.refl (Ob A) _) := by
  let : MonoidalCategoryStruct (Ob A) :=
    { tensorObj := fun x y => mulObj V m x y
      tensorHom := fun f g => mulHom V m f g
      whiskerLeft := fun x _ _ g => mulHom V m (𝟙 x) g
      whiskerRight := fun f y => mulHom V m f (𝟙 y)
      tensorUnit := (linFunctor e).obj V.unitObj
      associator := fun x y z => assocObj V m α x y z
      leftUnitor := fun x => leftUnitObj V m e l x
      rightUnitor := fun x => rightUnitObj V m e r x }
  let : MonoidalCategory (Ob A) := MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun x y => mulHom_id V m x y)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (mulHom_comp V m f₁ g₁ f₂ g₂).symm)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (associator_naturality := fun f g h => assocObj_natural V m α f g h)
    (leftUnitor_naturality := fun f => leftUnitObj_natural V m e l f)
    (rightUnitor_naturality := fun f => rightUnitObj_natural V m e r f)
    (pentagon := fun x y z t => congrArg Iso.hom
      ((pentagonLaw_iff V generatesSummands_id).1 hp x y z t))
    (triangle := fun x w => congrArg Iso.hom
      ((triangleLaw_iff V generatesSummands_id).1 ht x w))
  let : BraidedCategory (Ob A) :=
    { braiding := fun x y => braidObj V m c x y
      braiding_naturality_right := fun x _ _ f => braidObj_natural V m c (𝟙 x) f
      braiding_naturality_left := fun f z => braidObj_natural V m c f (𝟙 z)
      hexagon_forward := fun x y z => congrArg Iso.hom
        ((hexagonLaw_iff V generatesSummands_id).1 hh x y z)
      hexagon_reverse := fun x y z => congrArg Iso.hom
        ((hexagonLaw'_iff V generatesSummands_id).1 hh' x y z) }
  refine ⟨inferInstance, inferInstance, fun t h =>
    (balanceLaw_iff V generatesSummands_id).1 h,
    inferInstanceAs (𝟭 (Ob A)).Additive, inferInstanceAs ((𝟭 (Ob A)).Linear k),
    fun _ _ => Iso.refl _, Iso.refl _, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun f g => (Category.comp_id _).trans (Category.id_comp _).symm
  · intro X Y W
    change (assocObj V m α X Y W).hom ≫ 𝟙 _ ≫ mulHom V m (𝟙 X) (𝟙 (mulObj V m Y W)) =
      𝟙 _ ≫ mulHom V m (𝟙 (mulObj V m X Y)) (𝟙 W) ≫ (assocObj V m α X Y W).hom
    simp only [mulHom_id, Category.id_comp]
    exact Category.comp_id _
  · intro X
    change (leftUnitObj V m e l X).hom =
      𝟙 _ ≫ mulHom V m (𝟙 ((linFunctor e).obj V.unitObj)) (𝟙 X) ≫ (leftUnitObj V m e l X).hom
    simp only [mulHom_id, Category.id_comp]
  · intro X
    change (rightUnitObj V m e r X).hom =
      𝟙 _ ≫ mulHom V m (𝟙 X) (𝟙 ((linFunctor e).obj V.unitObj)) ≫ (rightUnitObj V m e r X).hom
    simp only [mulHom_id, Category.id_comp]
  · exact fun X Y => (Category.comp_id _).trans (Category.id_comp _).symm

/-- Cells make a braided monoidal category of the category `A` exactly when they satisfy the
pentagon, triangle and hexagon equations of a braided pseudomonoid. -/
theorem exists_isBraidedEquivalenceOf_refl_iff :
    (∃ (_ : MonoidalCategory (Ob A)) (_ : BraidedCategory (Ob A)),
      IsBraidedEquivalenceOf V m e α l r c (@CategoryTheory.Equivalence.refl (Ob A) _)) ↔
      Pseudomonoid.PentagonLaw V.monoidal.pentagonator m α ∧
        Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l r ∧
        BalancedPseudomonoid.HexagonLaw V.symmetric.hexagonators m α c ∧
        BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators m α c :=
  ⟨fun ⟨_, _, h⟩ => laws_of_isBraidedEquivalenceOf V h, fun ⟨hp, ht, hh, hh'⟩ =>
    let ⟨i, j, _, h⟩ := exists_isBraidedEquivalenceOf_refl V hp ht hh hh'
    ⟨i, j, h⟩⟩

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {E : C ≌ Ob A}

/-- The **balanced pseudomonoid of the cells** that make a balanced category of `A`. -/
def balancedPseudomonoid (h : IsBraidedEquivalenceOf V m e α l r c E) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsTwist θ) (t : 𝟙 A ≅ 𝟙 A)
    (ht : ∀ X, E.functor.map (θ.hom.app X) = (appIso t (E.functor.obj X)).hom) :
    BalancedPseudomonoid V.toSymMonBicat where
  carrier := A
  mul := m
  one := e
  assoc := α
  leftUnit := l
  rightUnit := r
  pentagon := (laws_of_isBraidedEquivalenceOf V h).1
  triangle := (laws_of_isBraidedEquivalenceOf V h).2.1
  braid := c
  twist := t
  hexagon := (laws_of_isBraidedEquivalenceOf V h).2.2.1
  hexagon' := (laws_of_isBraidedEquivalenceOf V h).2.2.2
  balance := (twistLaws_of_isBraidedEquivalenceOf V h hθ ht).1
  twist_one := (twistLaws_of_isBraidedEquivalenceOf V h hθ ht).2

end Cells

/-- The underlying category of a balanced pseudomonoid `P` of `2Vect_k` is a balanced braided
monoidal category for the structure which the cells of `P` make, with the components of the twist of
`P` as twist. -/
theorem exists_isTwist_isBraidedEquivalenceOf_refl (P : BalancedPseudomonoid V.toSymMonBicat) :
    ∃ (_ : MonoidalCategory (@Ob k _ P.carrier)) (_ : BraidedCategory (@Ob k _ P.carrier))
      (θ : 𝟭 (@Ob k _ P.carrier) ≅ 𝟭 (@Ob k _ P.carrier)),
      IsTwist θ ∧ (∀ x, θ.app x = @appIso k _ P.carrier P.carrier _ _ P.twist x) ∧
        IsBraidedEquivalenceOf V P.mul P.one P.assoc P.leftUnit P.rightUnit P.braid
          (@CategoryTheory.Equivalence.refl (@Ob k _ P.carrier) _) := by
  obtain ⟨i, j, hθ, h⟩ := exists_isBraidedEquivalenceOf_refl V P.pentagon P.triangle P.hexagon
    P.hexagon'
  exact ⟨i, j, NatIso.ofComponents
    (fun x => @appIso k _ P.carrier P.carrier _ _ P.twist x)
    fun f => cellApp_naturality (k := k) (C := P.carrier) (D := P.carrier) P.twist.hom f,
    fun X Y => hθ P.twist P.balance X Y, fun _ => Iso.ext rfl, h⟩

/-- Every balanced braided monoidal linear structure on a Cauchy complete category comes from a
balanced pseudomonoid of `2Vect_k`. -/
theorem exists_balancedPseudomonoid (A : TwoVect.{u, u, u + 1} k)
    [MonoidalCategory (Ob A)] [BraidedCategory (Ob A)] [MonoidalPreadditive (Ob A)]
    [MonoidalLinear k (Ob A)] {θ : 𝟭 (Ob A) ≅ 𝟭 (Ob A)} (hθ : IsTwist θ) :
    ∃ (P : BalancedPseudomonoid V.toSymMonBicat) (E : Ob A ≌ @Ob k _ P.carrier),
      IsBraidedEquivalenceOf V P.mul P.one P.assoc P.leftUnit P.rightUnit P.braid E ∧
        ∀ X, E.functor.map (θ.hom.app X) =
          (@appIso k _ P.carrier P.carrier _ _ P.twist (E.functor.obj X)).hom := by
  obtain ⟨K⟩ := nonempty_braidedCells V A
  exact ⟨balancedPseudomonoid V K.isBraidedEquivalenceOf_refl hθ (homIsoMk θ) fun _ => rfl, _,
    K.isBraidedEquivalenceOf_refl, fun _ => rfl⟩

end FurtherTheorems.CauchyTarget
