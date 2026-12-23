/-
Modules over an algebra as a bimodule category over the modules over two ground rings.
-/
import Canon.Lemmas.TensorCat.CommModules.Action
import Canon.Published2.ScalarAction

/-!
# Modules over an algebra as a bimodule category

Let `A` be an algebra over the commutative rings `S` and `T`.  The proofs let the finitely generated
modules over `S` and over `T` act on the finitely generated `A`-modules by tensor products, from the
left and from the right.  The two actions and the bimodule category that they form are the official
ones.

## Main results

* `Published2.Links.ScalarAction.leftAction_eq`, `rightAction_eq`: the actions agree.
* `Published2.Links.ScalarAction.bimoduleCategory_eq`: the bimodule categories agree.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace Published2.Links.ScalarAction

variable (S T : Type w) [CommRing S] [CommRing T] (A : Type w) [Ring A] [Algebra S A] [Algebra T A]

/-- **The left actions agree**: the tensor product of a module over `A` with a module over `S`, with
its associator and unit isomorphism, is the official action. -/
theorem leftAction_eq : CommModules.leftAction S A = Published2.ScalarAction.leftAction S A := by
  have ha : (CommModules.leftAction S A).actionAssocIso =
      (Published2.ScalarAction.leftAction S A).actionAssocIso :=
    funext fun _ => funext fun _ => funext fun _ =>
      Iso.ext (CommModules.actObj_hom_ext_tensor S fun _ _ _ => rfl)
  have h : (CommModules.leftAction S A).toMonoidalLeftActionStruct =
      (Published2.ScalarAction.leftAction S A).toMonoidalLeftActionStruct :=
    congrArg (fun a => { (CommModules.leftAction S A).toMonoidalLeftActionStruct with
      actionAssocIso := a }) ha
  generalize CommModules.leftAction S A = l at h
  generalize Published2.ScalarAction.leftAction S A = l' at h
  cases l
  cases l'
  cases h
  rfl

/-- **The right actions agree**: the right action of the modules over `T` is the official one, which
is the left action read from the right through the symmetry of the tensor product. -/
theorem rightAction_eq : CommModules.rightAction T A =
    @braidedRightAction (FGModuleCat.{w} T) _ _ _ (FGModuleCat.{w} A) _
      (Published2.ScalarAction.leftAction T A) := by
  have ha : (CommModules.rightAction T A).actionAssocIso =
      (@braidedRightAction (FGModuleCat.{w} T) _ _ _ (FGModuleCat.{w} A) _
        (Published2.ScalarAction.leftAction T A)).actionAssocIso :=
    funext fun _ => funext fun _ => funext fun _ =>
      Iso.ext (CommModules.actObj_hom_ext_tensor T fun _ _ _ => rfl)
  have hh : @(CommModules.rightAction T A).actionHom =
      @(@braidedRightAction (FGModuleCat.{w} T) _ _ _ (FGModuleCat.{w} A) _
        (Published2.ScalarAction.leftAction T A)).actionHom :=
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun f => funext fun g =>
      (CommModules.rightAction T A).actionHom_def f g
  have h : (CommModules.rightAction T A).toMonoidalRightActionStruct =
      (@braidedRightAction (FGModuleCat.{w} T) _ _ _ (FGModuleCat.{w} A) _
        (Published2.ScalarAction.leftAction T A)).toMonoidalRightActionStruct :=
    congrArg₂ (fun a h => { (CommModules.rightAction T A).toMonoidalRightActionStruct with
      actionAssocIso := a
      actionHom := h }) ha hh
  generalize CommModules.rightAction T A = r at h
  generalize @braidedRightAction (FGModuleCat.{w} T) _ _ _ (FGModuleCat.{w} A) _
    (Published2.ScalarAction.leftAction T A) = r' at h
  cases r
  cases r'
  cases h
  rfl

private theorem triple_eq {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
    [MonoidalCategory D] [Category.{v} M] {l l' : MonoidalLeftAction C M} (hl : l = l')
    {r r' : MonoidalRightAction D M} (hr : r = r') {B : @BimoduleCategory C _ _ D _ _ M _ l r}
    {B' : @BimoduleCategory C _ _ D _ _ M _ l' r'} (h : HEq B.middleAssocIso B'.middleAssocIso) :
    (⟨l, r, B⟩ : Σ' (l : MonoidalLeftAction C M) (r : MonoidalRightAction D M),
      @BimoduleCategory C _ _ D _ _ M _ l r) = ⟨l', r', B'⟩ := by
  subst hl hr
  cases B
  cases B'
  cases h
  rfl

/-- **The bimodule categories agree**: the two actions and the middle associator, which exchanges
the factors over `S` and over `T`, are the official ones. -/
theorem bimoduleCategory_eq :
    (⟨CommModules.leftAction S A, CommModules.rightAction T A, CommModules.bimoduleCategory S T A⟩ :
      Σ' (l : MonoidalLeftAction (FGModuleCat.{w} S) (FGModuleCat.{w} A))
        (r : MonoidalRightAction (FGModuleCat.{w} T) (FGModuleCat.{w} A)),
        @BimoduleCategory (FGModuleCat.{w} S) _ _ (FGModuleCat.{w} T) _ _ _ _ l r) =
      ⟨Published2.ScalarAction.leftAction S A,
        @braidedRightAction (FGModuleCat.{w} T) _ _ _ (FGModuleCat.{w} A) _
          (Published2.ScalarAction.leftAction T A),
        Published2.ScalarAction.bimoduleCategory S T A⟩ :=
  triple_eq (leftAction_eq S A) (rightAction_eq T A) <| heq_of_eq <|
    funext fun _ => funext fun _ => funext fun _ =>
      Iso.ext (CommModules.actObj_hom_ext₂ S T fun _ _ _ => rfl)

end Published2.Links.ScalarAction
