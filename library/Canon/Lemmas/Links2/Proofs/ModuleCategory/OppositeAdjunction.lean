/-
Internal Homs and internal co-Homs in the opposite module category.
-/
import Canon.Lemmas.Links2.Proofs.InternalHom.Chosen
import Canon.Lemmas.Links2.Proofs.ModuleCategory.InternalCoHom
import Canon.Lemmas.TensorCat.Dual.PairingAdjunctionDualOp
import Canon.Published2.InternalHom.Opposite
import Canon.Published2.ModuleCategory.InternalCoHom.Opposite

/-!
# Internal Homs and internal co-Homs in the opposite module category

A monoidal category with left duals that acts on a category `M` from one side acts on the opposite
category of `M` from the other side. The proofs about dual tensor categories and the official
notions both give the internal Homs and the internal co-Homs of `M` there, by adjunctions. The
proofs take any choice of internal Homs, the official notion takes right adjoints.

## Main results

* `Published2.Links.OppositeAdjunction.ihomTransposeAdjunction_ofNatIsoRight`: internal Homs.
* `Published2.Links.OppositeAdjunction.cohomTransposeAdjunction_eq`: internal co-Homs.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite

universe v u v₁ u₁ v₂ u₂

namespace Published2.Links.OppositeAdjunction

/-- The isomorphism between an internal Hom and the official one respects the bijections between the
morphisms `a ⊙ₗ m₁ ⟶ m` and the morphisms from `a` to the internal Hom from `m₁` to `m`. -/
theorem homEquiv_comparison {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂}
    [Category.{v₂} M] [MonoidalLeftAction A M] [HasInternalHom A M] {m₁ m : M}
    (h : TensorCat.InternalHom A m₁ m) {a : A} (f : a ⊙ₗ m₁ ⟶ m) :
    h.homEquiv a f ≫ (InternalHom.comparison h).hom =
      (internalHomAdjunction A m₁).homEquiv a m f :=
  ((InternalHom.official m₁ m).homEquiv_naturality (h.homEquiv a f) h.ev).symm.trans
    (congrArg ((InternalHom.official m₁ m).homEquiv a) (h.homEquiv_actionHomLeft_comp_ev f))

variable {A M : Type u} [Category.{v} A] [MonoidalCategory A] [LeftRigidCategory A] [Category.{v} M]

/-- **Internal Homs in the opposite category.** Let `A` act on `M` from the left. For every choice
of internal Homs and every object `m`, the adjunction of the proofs between `a ↦ op m ⊙ᵣ a` and
`op m₁ ↦ Hom(m₁, m)` becomes the official one when `Hom(m₁, m)` is identified with the official
internal Hom. -/
theorem ihomTransposeAdjunction_ofNatIsoRight [MonoidalLeftAction A M] [HasInternalHom A M]
    (ih : ∀ m₁ m : M, TensorCat.InternalHom A m₁ m) (m : M) :
    (TensorCat.ihomTransposeAdjunction ih m).ofNatIsoRight ((InternalHom.functorIso ih).app m) =
      Published2.InternalHom.oppositeAdjunction A m :=
  Adjunction.ext (NatTrans.ext (funext fun _ => homEquiv_comparison (ih _ m) _))

/-- **Internal co-Homs in the opposite category.** Let `A` act on `M` from the right. For every
choice of internal co-Homs and every object `n`, the adjunction of the proofs between
`op m ↦ ⟨m, n⟩` and `a ↦ a ⊙ₗ op n` is the official one. -/
theorem cohomTransposeAdjunction_eq [MonoidalRightAction A M]
    (ch : ∀ m₁ m : M, TensorCat.CoHom A m₁ m) (n : M) :
    TensorCat.cohomTransposeAdjunction ch (op n) =
      Published2.InternalCoHom.oppositeAdjunction
        (fun X Y => InternalCoHom.coHomEquiv X Y (ch X Y)) n :=
  rfl

end Published2.Links.OppositeAdjunction
