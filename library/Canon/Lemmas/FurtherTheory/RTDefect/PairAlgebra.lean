/-
The algebra of a pair of algebras at a wall.
-/
import Canon.DefectTQFT.RTDefect.FoldedProduct
import Canon.Lemmas.RefinedNotions.RTDefect.FoldedTensor
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Pairs of algebras at a wall

A monoidal functor with `X ⊠ Y ↦ F X ⊗ G Y`, by the inverse of the braiding, carries the algebra
`A ⊠ B` to the tensor product of the images of `B` and `A`.

* `FurtherTheory.RTDefect.pairMon`, `FurtherTheory.RTDefect.pairOne`: pairs of algebras.
* `FurtherTheory.RTDefect.pairMonIso`, `FurtherTheory.RTDefect.pairOneIso`: their images.
-/

open CategoryTheory MonoidalCategory MonObj RefinedNotions

noncomputable section

universe v u

namespace FurtherTheory.RTDefect

section Pair

variable {C D : Type u} [Category.{v} C] [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D]

/-- A pair of algebras. -/
abbrev pairMon (A : Mon C) (B : Mon D) : Mon (C × D) where
  X := (A.X, B.X)
  mon :=
    { one := (η[A.X], η[B.X])
      mul := (μ[A.X], μ[B.X])
      one_mul := Prod.ext (MonObj.one_mul A.X) (MonObj.one_mul B.X)
      mul_one := Prod.ext (MonObj.mul_one A.X) (MonObj.mul_one B.X)
      mul_assoc := Prod.ext (MonObj.mul_assoc A.X) (MonObj.mul_assoc B.X) }

/-- An algebra of the first category, paired with the unit of the second. -/
abbrev pairOne (A : Mon C) : Mon (C × D) :=
  pairMon A (Mon.trivial D)

end Pair

variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] [BraidedCategory E] (F : C ⥤ E) (G : D ⥤ E)
  [F.Monoidal] [G.Monoidal]

/-- The functor `(X, Y) ↦ F X ⊗ G Y` carries a pair of algebras to the tensor product of their
images in the other order. -/
def prodPairIso (A : Mon C) (B : Mon D) :
    (F.prod G ⋙ foldedTensor E).mapMon.obj (pairMon A B) ≅ G.mapMon.obj B ⊗ F.mapMon.obj A :=
  Mon.mkIso (β_ (F.obj A.X) (G.obj B.X))
    (by
      change ((((λ_ (𝟙_ E)).inv ≫ (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε G)) ≫
        (F.map η[A.X] ⊗ₘ G.map η[B.X])) ≫ (β_ (F.obj A.X) (G.obj B.X)).hom) =
          (λ_ (𝟙_ E)).inv ≫ ((Functor.LaxMonoidal.ε G ≫ G.map η[B.X]) ⊗ₘ
            (Functor.LaxMonoidal.ε F ≫ F.map η[A.X]))
      rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc,
        BraidedCategory.braiding_naturality, braiding_tensorUnit_left]
      simp [← unitors_inv_equal])
    (by
      change (((@tensorμ E _ _ (reverseBraiding E) _ _ _ _ ≫
        (Functor.LaxMonoidal.μ F A.X A.X ⊗ₘ Functor.LaxMonoidal.μ G B.X B.X)) ≫
          (F.map μ[A.X] ⊗ₘ G.map μ[B.X])) ≫ (β_ (F.obj A.X) (G.obj B.X)).hom) =
            ((β_ (F.obj A.X) (G.obj B.X)).hom ⊗ₘ (β_ (F.obj A.X) (G.obj B.X)).hom) ≫
              tensorμ _ _ _ _ ≫ ((Functor.LaxMonoidal.μ G B.X B.X ≫ G.map μ[B.X]) ⊗ₘ
                (Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X]))
      rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc,
        BraidedCategory.braiding_naturality, ← Category.assoc, tensorμ_reverse_comp_braiding,
        Category.assoc])

/-- The image of the trivial algebra. -/
def trivialIso : Mon.trivial E ≅ G.mapMon.obj (Mon.trivial D) :=
  Mon.mkIso (Functor.Monoidal.εIso G)
    ((Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg _ (G.map_id _).symm)))
    (by
      change (λ_ (𝟙_ E)).hom ≫ Functor.LaxMonoidal.ε G =
        (Functor.LaxMonoidal.ε G ⊗ₘ Functor.LaxMonoidal.ε G) ≫ Functor.LaxMonoidal.μ G _ _ ≫
          G.map (λ_ (𝟙_ D)).hom
      rw [tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality,
        leftUnitor_naturality])

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] [Preadditive D]
  [Linear k D] [BraidedCategory D] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
  (P : DefectTQFT.RTDefect.FoldedProduct k θ θ') (H : P.carrier ⥤ E) [H.Monoidal]
  (e : P.pairing ⋙ H ≅ F.prod G ⋙ foldedTensor E) (he : NatTrans.IsMonoidal e.hom) (A : Mon C)

/-- A functor from a folded product with `X ⊠ Y ↦ F X ⊗ G Y` carries the algebra `A ⊠ B` to the
tensor product of the images of `B` and `A`. -/
def pairMonIso (B : Mon D) :
    H.mapMon.obj (P.pairing.mapMon.obj (pairMon A B)) ≅ G.mapMon.obj B ⊗ F.mapMon.obj A :=
  (Functor.mapMonCompIso (F := P.pairing) (G := H)).symm.app _ ≪≫
    (Functor.mapMonNatIso e).app _ ≪≫ prodPairIso F G A B

/-- So it carries `A ⊠ 1` to the image of `A`. -/
def pairOneIso : H.mapMon.obj (P.pairing.mapMon.obj (pairOne A)) ≅ F.mapMon.obj A :=
  pairMonIso F G P H e he A _ ≪≫ whiskerRightIso (trivialIso G).symm _ ≪≫ λ_ (F.mapMon.obj A)

/-- And `1 ⊠ B` to the image of `B`. -/
def onePairIso (B : Mon D) :
    H.mapMon.obj (P.pairing.mapMon.obj (pairMon (Mon.trivial C) B)) ≅ G.mapMon.obj B :=
  pairMonIso F G P H e he _ B ≪≫ whiskerLeftIso _ (trivialIso F).symm ≪≫ ρ_ (G.mapMon.obj B)

end FurtherTheory.RTDefect

end
