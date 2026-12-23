import Canon.Lemmas.Links2.Proofs.ModuleCategory.InternalCoHom
import Canon.Lemmas.TensorCat.Dual.CohomCovariant
import Canon.Published2.ModuleCategory.InternalCoHom.Linear

/-!
# Internal co-Homs as functors of module categories

Let a monoidal category `B` act from the right on a category `M`. The proofs about dual tensor
categories and the official notion have the same canonical morphisms `⟨X, Y ⊙ᵣ b⟩ ⟶ ⟨X, Y⟩ ⊗ b`.
When the objects of `B` have right duals, these morphisms are invertible. The proofs build their
structure of a functor of right module categories on `Y ↦ ⟨X, Y⟩` from an adjunction, for linear
categories, the official structure consists of the canonical isomorphisms. The two are the same.

## Main statements

* `Published2.Links.InternalCoHom.sigma_eq`: the canonical morphisms.
* `Published2.Links.InternalCoHom.rightLinear_eq`: the structures of functors of module categories.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction Opposite

universe w v u

namespace Published2.Links.InternalCoHom

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {M : Type u} [Category.{v} M]
  [MonoidalRightAction B M]

/-- The canonical morphisms `⟨X, Y ⊙ᵣ b⟩ ⟶ ⟨X, Y⟩ ⊗ b` agree. -/
theorem sigma_eq (ch : ∀ X Y : M, TensorCat.CoHom B X Y) (X Y : M) (b : B) :
    TensorCat.CoHom.sigma ch X Y b =
      Published2.InternalCoHom.actComparison (coHomEquiv X Y (ch X Y))
        (coHomEquiv X (Y ⊙ᵣ b) (ch X (Y ⊙ᵣ b))) :=
  rfl

/-- Two structures of a functor of right module categories with the same lineators
`F (X ⊙ᵣ b) ⟶ F X ⊙ᵣ b` are equal. -/
private theorem rightLinear_ext {N : Type*} [Category* N] [MonoidalRightAction B N] {F : M ⥤ N}
    {s t : F.RightLinear B} (h : ∀ X (b : B), s.δᵣ X b = t.δᵣ X b) : s = t := by
  have hμ : ∀ X (b : B), s.μᵣ X b = t.μᵣ X b := fun X b => by
    rw [← Category.comp_id (s.μᵣ X b), ← t.δᵣ_comp_μᵣ, ← h, s.μᵣ_comp_δᵣ_assoc]
  obtain @⟨⟨μ, _, _, _, _⟩, ⟨δ, _, _, _, _⟩, _, _⟩ := s
  obtain @⟨⟨μ', _, _, _, _⟩, ⟨δ', _, _, _, _⟩, _, _⟩ := t
  obtain rfl : μ = μ' := funext₂ hμ
  obtain rfl : δ = δ' := funext₂ h
  rfl

variable {k : Type w} [Field k] [Preadditive B] [Linear k B] [Preadditive M] [Linear k M]
  [RightRigidCategory B]

/-- The structures of a functor of right module categories on `Y ↦ ⟨X, Y⟩` agree. -/
theorem rightLinear_eq (h : TensorCat.IsRightExactBilinear k (curriedAction B M))
    (ch : ∀ X Y : M, TensorCat.CoHom B X Y) (X : M) :
    TensorCat.CoHom.rightLinear h ch X =
      Published2.InternalCoHom.rightLinear (fun X Y => coHomEquiv X Y (ch X Y)) X :=
  rightLinear_ext (TensorCat.CoHom.δᵣ_rightLinear h ch X)

end Published2.Links.InternalCoHom
