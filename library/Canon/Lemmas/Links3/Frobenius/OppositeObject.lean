import Canon.Lemmas.Frobenius.OpenClosed.FunctorImage

/-!
# The opposite of a Frobenius object

In a braided monoidal category the multiplication and the comultiplication of a Frobenius object may
be composed with the braiding.  This is the image of the object in the monoidal opposite, read in
the category itself.

## Main definitions

* `Published3.FrobeniusObj.opposite X`.
* `Published3.KnowledgeableFrobenius.oppositeFunctor V`: the knowledgeable Frobenius algebra with
  the opposite open part.

## Main statement

* `Published3.FrobeniusObj.isKnowledgeable_opposite`: the knowledgeable equations hold for the
  opposite of the open part.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj MonoidalOpposite

universe v u

namespace Published3.FrobeniusObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The opposite Frobenius structure on `X`: the factors of the product are multiplied in the other
order, and the legs of the coproduct are exchanged. -/
abbrev opposite (X : C) [FrobeniusObj X] : FrobeniusObj X :=
  letI F : FrobeniusObj (mop X) := CategoryTheory.FrobeniusObj.map (mopFunctor C) X
  { one := F.one.unmop
    mul := F.mul.unmop
    counit := F.counit.unmop
    comul := F.comul.unmop
    one_mul := congrArg Quiver.Hom.unmop F.mul_one
    mul_one := congrArg Quiver.Hom.unmop F.one_mul
    mul_assoc := ((Iso.eq_inv_comp (α_ X X X)).1 (congrArg Quiver.Hom.unmop F.mul_assoc)).symm
    counit_comul := congrArg Quiver.Hom.unmop F.comul_counit
    comul_counit := congrArg Quiver.Hom.unmop F.counit_comul
    comul_assoc := by
      have h : F.comul.unmop ≫ F.comul.unmop ▷ X =
          F.comul.unmop ≫ X ◁ F.comul.unmop ≫ (α_ X X X).inv :=
        congrArg Quiver.Hom.unmop F.comul_assoc
      rw [← Category.assoc, ← Iso.comp_inv_eq, Category.assoc]
      exact h.symm
    mul_comul := congrArg Quiver.Hom.unmop F.mul_comul'
    mul_comul' := congrArg Quiver.Hom.unmop F.mul_comul }

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (A C' : C)
  [FrobeniusObj A]

/-- The opposite of a symmetric Frobenius object is symmetric. -/
theorem isSymmetric_opposite [IsSymmetricFrobeniusObj A] :
    @IsSymmetricFrobeniusObj C _ _ _ A (opposite A) :=
  @IsSymmetricFrobeniusObj.mk C _ _ _ A (opposite A) (by
    change (β_ A A).hom ≫ ((β_ A A).hom ≫ μ[A]) ≫ ε[A] ≫ 𝟙 _ = ((β_ A A).hom ≫ μ[A]) ≫ ε[A] ≫ 𝟙 _
    simp only [Category.comp_id, Category.assoc, IsSymmetricFrobeniusObj.braiding_mul_counit])

/-- The knowledgeable equations hold for the opposite of the open part. -/
theorem isKnowledgeable_opposite [IsSymmetricFrobeniusObj A] [FrobeniusObj C'] [IsCommMonObj C']
    (ι : C' ⟶ A) (ιStar : A ⟶ C') [IsKnowledgeable A C' ι ιStar] :
    @IsKnowledgeable C _ _ _ A C' (opposite A) _ ι ιStar :=
  @IsKnowledgeable.mk C _ _ _ A C' (opposite A) _ ι ιStar
    (@IsMonHom.mk C _ _ C' A _ (opposite A).toMonObj ι
      (by
        change η[C'] ≫ ι = 𝟙 _ ≫ η[A]
        rw [Category.id_comp, IsMonHom.one_hom])
      (by
        change μ[C'] ≫ ι = (ι ⊗ₘ ι) ≫ (β_ A A).hom ≫ μ[A]
        rw [BraidedCategory.braiding_naturality_assoc, ← IsMonHom.mul_hom,
          IsCommMonObj.mul_comm_assoc]))
    (by
      change ι ▷ A ≫ (β_ A A).hom ≫ μ[A] = ι ▷ A ≫ (β_ A A).hom ≫ (β_ A A).hom ≫ μ[A]
      rw [SymmetricCategory.symmetry_assoc]
      exact (IsKnowledgeable.knowledge (ι := ι) (ιStar := ιStar)).symm)
    (by
      change C' ◁ ιStar ≫ μ[C'] ≫ ε[C'] = ι ▷ A ≫ ((β_ A A).hom ≫ μ[A]) ≫ ε[A] ≫ 𝟙 _
      rw [Category.comp_id, Category.assoc, IsSymmetricFrobeniusObj.braiding_mul_counit]
      exact IsKnowledgeable.duality)
    (by
      change (Δ[A] ≫ (β_ A A).inv) ≫ (β_ A A).hom ≫ (β_ A A).hom ≫ μ[A] = ιStar ≫ ι
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      exact IsKnowledgeable.cardy)

/-- A homomorphism of Frobenius objects is one of their opposites. -/
theorem isFrobeniusHom_opposite {A B : C} [FrobeniusObj A] [FrobeniusObj B] (f : A ⟶ B)
    [IsFrobeniusHom f] : @IsFrobeniusHom C _ _ A B (opposite A) (opposite B) f :=
  @IsFrobeniusHom.mk C _ _ A B (opposite A) (opposite B) f
    (@IsMonHom.mk C _ _ A B (opposite A).toMonObj (opposite B).toMonObj f
      (by
        change (𝟙 _ ≫ η[A]) ≫ f = 𝟙 _ ≫ η[B]
        rw [Category.id_comp, Category.id_comp, IsMonHom.one_hom])
      (by
        change ((β_ A A).hom ≫ μ[A]) ≫ f = (f ⊗ₘ f) ≫ (β_ B B).hom ≫ μ[B]
        rw [BraidedCategory.braiding_naturality_assoc, Category.assoc, IsMonHom.mul_hom]))
    (@IsComonHom.mk C _ _ A B (opposite A).toComonObj (opposite B).toComonObj f
      (by
        change f ≫ ε[B] ≫ 𝟙 _ = ε[A] ≫ 𝟙 _
        rw [Category.comp_id, Category.comp_id, IsComonHom.hom_counit])
      (by
        change f ≫ Δ[B] ≫ (β_ B B).inv = (Δ[A] ≫ (β_ A A).inv) ≫ (f ⊗ₘ f)
        rw [IsComonHom.hom_comul_assoc, Category.assoc, BraidedCategory.braiding_inv_naturality]))

end Symmetric

end Published3.FrobeniusObj

namespace Published3.KnowledgeableFrobenius

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

/-- The functor that replaces the open part of a knowledgeable Frobenius algebra by its opposite. -/
def oppositeFunctor : KnowledgeableFrobenius V ⥤ KnowledgeableFrobenius V where
  obj P :=
    { A := P.A
      C := P.C
      frobA := FrobeniusObj.opposite P.A
      symmA := FrobeniusObj.isSymmetric_opposite P.A
      ι := P.ι
      ιStar := P.ιStar
      isKnowledgeable := FrobeniusObj.isKnowledgeable_opposite P.A P.C P.ι P.ιStar }
  map f :=
    { homA := f.homA
      homC := f.homC
      isFrobeniusHomA := FrobeniusObj.isFrobeniusHom_opposite f.homA
      isFrobeniusHomC := f.isFrobeniusHomC
      ι_comm := f.ι_comm
      ιStar_comm := f.ιStar_comm }

end Published3.KnowledgeableFrobenius
