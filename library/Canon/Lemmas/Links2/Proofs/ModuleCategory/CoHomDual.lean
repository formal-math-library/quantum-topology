import Canon.Lemmas.Links2.Proofs.ModuleCategory.InternalCoHom
import Canon.Lemmas.TensorCat.Dual.CohomContravariant
import Canon.Published2.ModuleCategory.InternalCoHom.Dual

/-!
# Internal co-Homs and duals

An object that acts on the first of two objects can be moved out of their internal co-Hom, or to the
second object, where its dual acts. The two versions of these isomorphisms agree.

## Main results

* `Published2.Links.InternalCoHom.uniqueIso_eq`: the isomorphism of two internal co-Homs.
* `Published2.Links.InternalCoHom.coHomEquiv_tensorLeft`, `leftLineator_eq`: the isomorphism
  `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩`.
* `Published2.Links.InternalCoHom.coHomEquiv_actLeft`, `balancing_eq`: the isomorphism
  `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩`.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace Published2.Links.InternalCoHom

section Right

universe v₁ u₁ v₂ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The isomorphisms between two internal co-Homs of the same objects agree. -/
theorem uniqueIso_eq {X Y : M} (h h' : TensorCat.CoHom B X Y) :
    TensorCat.CoHom.uniqueIso h h' = (coHomEquiv X Y h).uniqueIso (coHomEquiv X Y h') :=
  Iso.ext (congrArg (h.homEquiv h'.obj) (by
    rw [Category.id_comp, MonoidalRightAction.id_actionHomLeft, Category.comp_id, coev_eq]))

/-- Two internal co-Homs with the same object are equal when their bijections are. -/
theorem mk_eq_mk {X Y : M} {Z : B} {e e' : ∀ W, (Z ⟶ W) ≃ (Y ⟶ X ⊙ᵣ W)} {n n'}
    (h : ∀ W f, e W f = e' W f) : Published2.InternalCoHom.mk Z e n = .mk Z e' n' := by
  obtain rfl : e = e' := funext fun W => Equiv.ext (h W)
  rfl

/-- The isomorphism to an internal co-Hom depends only on its object and its bijections. -/
theorem uniqueIso_mk {X Y : M} (i : Published2.InternalCoHom B X Y) {Z : B}
    {e e' : ∀ W, (Z ⟶ W) ≃ (Y ⟶ X ⊙ᵣ W)} {n n'} (h : ∀ W f, e W f = e' W f) :
    i.uniqueIso (.mk Z e n) = i.uniqueIso (.mk Z e' n') := by
  obtain rfl : e = e' := funext fun W => Equiv.ext (h W)
  rfl

/-- The two structures of an internal co-Hom `⟨X ⊙ᵣ b', Y⟩` on `b ⊗ ⟨X, Y⟩` agree. -/
theorem coHomEquiv_tensorLeft {X Y : M} (h : TensorCat.CoHom B X Y) (b b' : B)
    [ExactPairing b' b] :
    coHomEquiv (X ⊙ᵣ b') Y (h.tensorLeft b b') = (coHomEquiv X Y h).tensorLeft b b' :=
  mk_eq_mk fun _ _ => Category.id_comp _

/-- The isomorphisms `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` agree. -/
theorem leftLineator_eq (ch : ∀ X Y : M, TensorCat.CoHom B X Y) (X Y : M) (b b' : B)
    [ExactPairing b' b] :
    TensorCat.CoHom.leftLineator ch X Y b b' =
      Published2.InternalCoHom.tensorLeftIso (coHomEquiv X Y (ch X Y)) b
        (coHomEquiv (X ⊙ᵣ b') Y (ch (X ⊙ᵣ b') Y)) :=
  (uniqueIso_eq _ _).trans (uniqueIso_mk _ fun _ _ => Category.id_comp _)

end Right

section Bimodule

universe v u

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [TensorCat.BimoduleCategory A B M]

/-- The two structures of an internal co-Hom `⟨a' ⊙ₗ X, Y⟩` on `⟨X, a ⊙ₗ Y⟩` agree. -/
theorem coHomEquiv_actLeft {X Y : M} (a a' : A) [ExactPairing a' a]
    (h : TensorCat.CoHom B X (a ⊙ₗ Y)) :
    coHomEquiv (a' ⊙ₗ X) Y (h.actLeft a a') = (coHomEquiv X (a ⊙ₗ Y) h).actLeft a' :=
  mk_eq_mk fun _ _ => Category.id_comp _

/-- The isomorphisms `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` agree. -/
theorem balancing_eq (ch : ∀ X Y : M, TensorCat.CoHom B X Y) (X Y : M) (a a' : A)
    [ExactPairing a' a] :
    TensorCat.CoHom.balancing ch X Y a a' =
      Published2.InternalCoHom.actLeftIso (coHomEquiv (a' ⊙ₗ X) Y (ch (a' ⊙ₗ X) Y))
        (coHomEquiv X (a ⊙ₗ Y) (ch X (a ⊙ₗ Y))) :=
  (uniqueIso_eq _ _).trans (uniqueIso_mk _ fun _ _ => Category.id_comp _)

end Bimodule

end Published2.Links.InternalCoHom
