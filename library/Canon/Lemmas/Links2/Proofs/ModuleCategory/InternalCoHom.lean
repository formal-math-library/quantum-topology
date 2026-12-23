import Canon.Lemmas.TensorCat.Dual.CoHom
import Canon.Published2.ModuleCategory.InternalCoHom.Functor

/-!
# Internal co-Homs for a right action

Let a monoidal category `B` act from the right on a category `M`. The proofs about dual tensor
categories give an internal co-Hom `⟨X, Y⟩` of two objects of `M` by bijections from the morphisms
`Y ⟶ X ⊙ᵣ Z` to the morphisms `⟨X, Y⟩ ⟶ Z`, the official notion gives it by their inverses. So the
two notions are the same, and so are the coevaluations, the induced morphisms, the functor of two
variables, the adjunction, and the internal co-Homs that a left adjoint gives.

## Main statements

* `Published2.Links.InternalCoHom.coHomEquiv`: internal co-Homs.
* `Published2.Links.InternalCoHom.coev_eq`, `map_eq`, `functor_eq`, `adjunction_eq`,
  `coHomEquiv_ofAdjunction`: their operations.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction Opposite

universe v₁ u₁ v₂ u₂

namespace Published2.Links.InternalCoHom

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The internal co-Homs of the proofs between two objects are the official ones, with the same
object and the inverse bijections. -/
def coHomEquiv (X Y : M) : TensorCat.CoHom B X Y ≃ Published2.InternalCoHom B X Y where
  toFun h :=
    { obj := h.obj
      homEquiv := fun Z => (h.homEquiv Z).symm
      homEquiv_naturality := fun f g => by
        rw [h.homEquiv_symm_apply, h.homEquiv_symm_apply, actionHomRight_comp, Category.assoc] }
  invFun h :=
    { obj := h.obj
      homEquiv := fun Z => (h.homEquiv Z).symm
      homEquiv_naturality := fun g f => by
        rw [Equiv.symm_apply_eq, h.homEquiv_naturality, Equiv.apply_symm_apply] }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coevaluations agree. -/
theorem coev_eq {X Y : M} (h : TensorCat.CoHom B X Y) : (coHomEquiv X Y h).coev = h.coev :=
  rfl

variable (ch : ∀ X Y : M, TensorCat.CoHom B X Y)

/-- The induced morphisms agree. -/
theorem map_eq {X X' Y Y' : M} (g : X ⟶ X') (f : Y ⟶ Y') :
    Published2.InternalCoHom.map (coHomEquiv X' Y (ch X' Y)) (coHomEquiv X Y' (ch X Y')) g f =
      TensorCat.CoHom.map ch g f :=
  rfl

/-- The functors of two variables agree. -/
theorem functor_eq :
    Published2.InternalCoHom.bifunctor (fun X Y => coHomEquiv X Y (ch X Y)) =
      TensorCat.CoHom.functor ch :=
  rfl

/-- The adjunctions between `Y ↦ ⟨X, Y⟩` and `Z ↦ X ⊙ᵣ Z` agree. -/
theorem adjunction_eq (X : M) :
    Published2.InternalCoHom.adjunction (fun X Y => coHomEquiv X Y (ch X Y)) X =
      TensorCat.CoHom.adjunction ch X :=
  rfl

/-- The internal co-Homs given by a left adjoint of `Z ↦ X ⊙ᵣ Z` agree. -/
theorem coHomEquiv_ofAdjunction {X : M} {L : M ⥤ B} (adj : L ⊣ actionLeft B X) (Y : M) :
    coHomEquiv X Y (TensorCat.CoHom.ofAdjunction adj Y) =
      Published2.InternalCoHom.ofAdjunction adj Y :=
  rfl

end Published2.Links.InternalCoHom
