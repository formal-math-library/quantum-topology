/-
The internal co-Hom pairing of a bimodule category with its dual.
-/
import Canon.Lemmas.Links2.Proofs.ModuleCategory.CoHomDual
import Canon.Lemmas.TensorCat.Dual.CohomPairingDualOp
import Canon.Published2.ModuleCategory.InternalCoHom.Pairing
import Canon.TensorCat.BalancedCategory

/-!
# The internal co-Hom pairing

The proofs on dual tensor categories pair a bimodule category with its dual by internal co-Homs.
For the same internal co-Homs their pairing and its structure of a module functor in the first
variable are the official ones.  For a finite bimodule category the proofs and the library choose
the internal co-Homs separately, and the isomorphisms that respect the coevaluations carry one
pairing to the other.

## Main results

* `Published2.Links.InternalCoHom.dualOpLeftLinear_eq`: the module functors `op X ↦ ⟨X, Y⟩`.
* `Published2.Links.InternalCoHom.dualOpBalanced_eq`: the balanced functors `(op X, Y) ↦ ⟨X, Y⟩`.
* `Published2.Links.InternalCoHom.existsUnique_iso_ofFinite`: internal co-Homs of a finite bimodule
  category.
* `Published2.Links.InternalCoHom.dualOpCohomIso`: their pairings.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction Opposite
open Published2.InternalCoHom

namespace Published2.Links.InternalCoHom

universe w v u

section Right

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {M : Type u} [Category.{v} M]
  [MonoidalRightAction B M]

/-- For two choices of internal co-Homs the isomorphisms that respect the coevaluations form an
isomorphism of the functors `(op X, Y) ↦ ⟨X, Y⟩`. -/
def bifunctorIso (h h' : ∀ X Y : M, Published2.InternalCoHom B X Y) :
    bifunctor h ≅ bifunctor h' :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents (fun Y => (h X.unop Y).uniqueIso (h' X.unop Y))
      fun f => (map_comp_map _ _ _ _ _ _ _).trans
        (Eq.trans (by simp) (map_comp_map _ _ _ _ _ _ _).symm))
    fun f => NatTrans.ext (funext fun Y => (map_comp_map _ _ _ _ _ _ _).trans
      (Eq.trans (by simp) (map_comp_map _ _ _ _ _ _ _).symm))

/-- **The module functors** `op X ↦ ⟨X, Y⟩` agree, for every choice of internal co-Homs: the
structure isomorphisms `⟨X ⊙ᵣ ᘁb, Y⟩ ≅ b ⊗ ⟨X, Y⟩` of the proofs are the official ones. -/
theorem dualOpLeftLinear_eq [LeftRigidCategory B] (ch : ∀ X Y : M, TensorCat.CoHom B X Y) (Y : M) :
    TensorCat.CoHom.dualOpLeftLinear ch Y =
      Published2.InternalCoHom.dualLinear (fun X Y => coHomEquiv X Y (ch X Y)) Y := by
  have h : (fun (b : B) (X : Mᵒᵖ) => TensorCat.CoHom.leftLineator ch X.unop Y b (ᘁb)) =
      fun (b : B) (X : Mᵒᵖ) =>
        Published2.InternalCoHom.tensorLeftIso (coHomEquiv X.unop Y (ch X.unop Y)) b
          (coHomEquiv (X.unop ⊙ᵣ (ᘁb : B)) Y (ch (X.unop ⊙ᵣ (ᘁb : B)) Y)) :=
    funext₂ fun b X => leftLineator_eq ch X.unop Y b (ᘁb)
  unfold TensorCat.CoHom.dualOpLeftLinear Published2.InternalCoHom.dualLinear
  congr 1

end Right

section Pairing

variable {k : Type w} [Field k] {A B : Type u} [Category.{v} A] [MonoidalCategory A]
  [LeftRigidCategory A] [Category.{v} B] [MonoidalCategory B] [LeftRigidCategory B]
  [Preadditive B] [Linear k B] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]
  (hB : TensorCat.IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))

/-- **The internal co-Hom pairings** agree, for every choice of internal co-Homs: the functors
`(op X, Y) ↦ ⟨X, Y⟩` and their balancings `⟨ᘁa ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` are the same. -/
theorem dualOpBalanced_eq (ch : ∀ X Y : M, TensorCat.CoHom B X Y) :
    TensorCat.CoHom.dualOpBalanced (A := A) hB ch =
      Published2.InternalCoHom.pairing k A (fun X Y => coHomEquiv X Y (ch X Y)) hB := by
  have h : (fun (X : Mᵒᵖ) (a : A) (Y : M) => TensorCat.CoHom.balancing ch X.unop Y a (ᘁa)) =
      fun (X : Mᵒᵖ) (a : A) (Y : M) => Published2.InternalCoHom.actLeftIso
        (coHomEquiv ((ᘁa : A) ⊙ₗ X.unop) Y (ch ((ᘁa : A) ⊙ₗ X.unop) Y))
        (coHomEquiv X.unop (a ⊙ₗ Y) (ch X.unop (a ⊙ₗ Y))) :=
    funext₃ fun X a Y => balancing_eq ch X.unop Y a (ᘁa)
  unfold TensorCat.CoHom.dualOpBalanced Published2.InternalCoHom.pairing
  congr 1

end Pairing

section Finite

variable {k : Type v} [Field k] {A B : TensorCat.FinTensorCat.{v, v, u} k}
  (M : TensorCat.FinBimodCat k A B)

/-- **The internal co-Homs of a finite bimodule category** agree: exactly one isomorphism from the
internal co-Hom `⟨X, Y⟩` that the proofs choose to the official one respects the coevaluations. -/
theorem existsUnique_iso_ofFinite (X Y : M.carrier) :
    ∃! e : (M.dualOpInternalCoHom X Y).obj ≅ (ofFinite M X Y).obj,
      (M.dualOpInternalCoHom X Y).coev ≫ X ⊴ᵣ e.hom = (ofFinite M X Y).coev := by
  have h := coev_map (coHomEquiv X Y (M.dualOpInternalCoHom X Y)) (ofFinite M X Y) (𝟙 X) (𝟙 Y)
  rw [Category.id_comp, MonoidalRightAction.id_actionHomLeft, Category.comp_id] at h
  exact ⟨(coHomEquiv X Y (M.dualOpInternalCoHom X Y)).uniqueIso (ofFinite M X Y), h, fun e he =>
    Iso.ext ((coHomEquiv X Y (M.dualOpInternalCoHom X Y)).hom_ext (Eq.trans he h.symm))⟩

attribute [local instance] TensorCat.FinTensorCat.rigidCategory

/-- **The internal co-Hom pairings of a finite bimodule category** are isomorphic as balanced
functors, by the isomorphisms of the internal co-Homs that respect the coevaluations. -/
noncomputable def dualOpCohomIso : M.dualOpCohom ≅ finitePairing M :=
  TensorCat.BalancedFunctor.isoMk
    (bifunctorIso (fun X Y => coHomEquiv X Y (M.dualOpInternalCoHom X Y)) (ofFinite M))
    fun X a Y => by
      have e := map_comp_actLeftIso_hom
        (coHomEquiv ((ᘁa : A.carrier) ⊙ₗ X.unop) Y (M.dualOpInternalCoHom _ Y))
        (ofFinite M ((ᘁa : A.carrier) ⊙ₗ X.unop) Y)
        (coHomEquiv X.unop (a ⊙ₗ Y) (M.dualOpInternalCoHom X.unop (a ⊙ₗ Y)))
        (ofFinite M X.unop (a ⊙ₗ Y)) (𝟙 X.unop) (𝟙 Y) (𝟙 a) (𝟙 (ᘁa : A.carrier)) (by simp)
      rw [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_id,
        MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.id_actionHomLeft,
        ← balancing_eq] at e
      exact e.symm

end Finite

end Published2.Links.InternalCoHom
