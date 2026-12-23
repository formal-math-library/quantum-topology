/-
The projection of a piece of a wall.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.RowActions
import Canon.Lemmas.FurtherNotions.RTDefect.StrandArc
import Canon.Lemmas.FurtherNotions.RTDefect.StrandProjection

/-!
# Strands along pieces of walls

Between two rows of objects there is a morphism, and a piece of a wall runs from one of the objects
to another one.  A strand of the algebra of the wall along this piece is joined to both objects.

## Main results

* `FurtherNotions.RTDefect.alongPiece`: a morphism with a strand along a piece of a wall.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat DefectTQFT.RTDefect
  FurtherTheory.RTDefect

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

section Turn

/-- After a turn of the strand an action of the opposite algebra is one of the opposite algebra for
the reverse braiding. -/
theorem isAction_turn {θ : 𝟭 B ≅ 𝟭 B} (h : IsTwist θ) {A : Mon B} {M : B} {a : A.X ⊗ M ⟶ M}
    (ha : IsAction (Mon.braidedOpposite A) a) :
    IsAction (@Mon.braidedOpposite B _ _ (reverseBraiding B) A) (θ.hom.app A.X ▷ M ≫ a) := by
  let t : A.X ⟶ A.X := θ.hom.app A.X
  have hη : η[A.X] ≫ t = η[A.X] :=
    (θ.hom.naturality η[A.X]).trans ((congrArg (· ≫ _) h.app_unit).trans (Category.id_comp _))
  have hμ : ((β_ A.X A.X).inv ≫ μ[A.X]) ≫ t = (t ⊗ₘ t) ≫ (β_ A.X A.X).hom ≫ μ[A.X] := by
    have h₁ : μ[A.X] ≫ t = θ.hom.app (A.X ⊗ A.X) ≫ μ[A.X] := θ.hom.naturality μ[A.X]
    rw [Category.assoc, h₁, h, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    exact (BraidedCategory.braiding_naturality_assoc _ _ _).symm
  exact ha.restrict (Mon.Hom.mk' (M := @Mon.braidedOpposite B _ _ (reverseBraiding B) A)
    (N := Mon.braidedOpposite A) t hη hμ)

/-- Commuting maps commute in the other order for the reverse braiding. -/
theorem braidCommute_reverse {A X M : B} {a : A ⊗ M ⟶ M} {c : X ⊗ M ⟶ M} (h : BraidCommute c a) :
    @BraidCommute B _ _ (reverseBraiding B) _ _ _ a c := by
  rw [BraidCommute] at h
  change X ◁ a ≫ c = (α_ X A M).inv ≫ (β_ A X).inv ▷ M ≫ (α_ A X M).hom ≫ A ◁ c ≫ a
  rw [h]
  simp

end Turn

variable (k : Type*) [CommRing k] [Preadditive B] [Linear k B] [MonoidalPreadditive B]
  [MonoidalLinear k B] {n : Bool → ℕ} {X : ∀ b, Fin (n b) → B} {A : B}

/-- The morphisms between two rows with a strand that is joined to them, as a linear map. -/
def strandMap (behind : Bool) : ∀ (b : Bool) (i : Fin (n b)), (A ⊗ X b i ⟶ X b i) →
    ((orderedTensor (X false) ⟶ orderedTensor (X true)) →ₗ[k]
      (A ⊗ orderedTensor (X false) ⟶ orderedTensor (X true)))
  | false, i, a => Linear.leftComp k _ (passAlong behind (X false) i a)
  | true, i, a => Linear.rightComp k _ (passAlong behind (X true) i a) ∘ₗ
      (tensorLeft A).mapLinearMap k

/-- The value of this map. -/
theorem strandMap_apply (behind : Bool) : ∀ (b : Bool) (i : Fin (n b)) (a : A ⊗ X b i ⟶ X b i)
    (f : orderedTensor (X false) ⟶ orderedTensor (X true)),
    strandMap k behind b i a f = withStrand f behind b i a
  | false, _, _, _ => rfl
  | true, _, _, _ => rfl

variable [FrobeniusObj A]

/-- The morphisms between two rows with a strand of `A` along a piece of a wall that runs from the
place `i` of the row `b` to the place `j` of the row `c`, where `a` and `a'` join it to the objects.
-/
def alongPiece (behind : Bool) : ∀ (b c : Bool) (i : Fin (n b)) (j : Fin (n c)),
    (A ⊗ X b i ⟶ X b i) → (A ⊗ X c j ⟶ X c j) →
      Module.End k (orderedTensor (X false) ⟶ orderedTensor (X true))
  | false, true, i, j, a, a' =>
    betweenStrands k 1 (passAlong behind (X false) i a) (passAlong behind (X true) j a')
  | true, false, i, j, a, a' =>
    betweenStrands k (-1) (passAlong behind (X false) j a') (passAlong behind (X true) i a)
  | false, false, i, j, a, a' => Linear.leftComp k _
      (arc (passAlong behind (X false) i a) (passAlong behind (X false) j a'))
  | true, true, i, j, a, a' => Linear.rightComp k _
      (arc (passAlong behind (X true) i a) (passAlong behind (X true) j a'))

end FurtherNotions.RTDefect

end
