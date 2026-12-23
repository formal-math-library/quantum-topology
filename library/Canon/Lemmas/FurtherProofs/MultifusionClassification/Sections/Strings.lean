import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Involutive

/-!
# Strings in a category as equivariant functors

The strings of morphisms of a category are the functors on the standard simplices, which are
categories with the trivial involution.

## Main definitions

* `simplexDiagram`: the standard simplices as categories with the trivial involution.
* `constString E n`: the constant strings.
* `nerveIsoColumn E`: the nerve as the first column of the spaces of strings.

## Main results

* `isWeakEquivalence_constString`: the constant strings are equivalent to all strings.
-/

universe v w

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- The standard simplices as categories with the trivial involution. -/
def simplexDiagram : SimplexCategory ⥤ InvolutiveCat.{0} where
  obj n := { carrier := Fin (n.len + 1), involution := trivialInvolution _ }
  map f := ⟨f.toOrderHom.monotone.functor, fun _ => rfl⟩

/-- The constant strings. -/
def constString (E : Type w) [Category.{v} E] (n : ℕ) :
    E ⥤ EquivariantFunctor (trivialInvolution (Fin (n + 1))) (trivialInvolution E) :=
  ObjectProperty.lift _ (Functor.const _) fun _ _ => rfl

/-- The constant strings are equivalent to all strings. -/
theorem isWeakEquivalence_constString (E : Type max w v) [Category.{v} E] (n : ℕ) :
    IsWeakEquivalence (nerveMap (constString E n)) :=
  let r : EquivariantFunctor (trivialInvolution (Fin (n + 1))) (trivialInvolution E) ⥤ E :=
    ObjectProperty.ι _ ⋙ (evaluation _ _).obj 0
  let α : r ⋙ constString E n ⟶ 𝟭 _ :=
    { app := fun F => ObjectProperty.homMk
        { app := fun i => F.obj.map (homOfLE (Fin.zero_le i))
          naturality := fun _ _ f => (Category.id_comp _).trans (F.obj.map_comp _ f) }
      naturality := fun _ _ t => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
        (t.hom.naturality _).symm)) }
  isWeakEquivalence_of_homotopyInverse _ (nerveMap r) rfl (homotopyClass_nerveMap_eq α)

/-- The nerve of a category as the first column of the spaces of strings. -/
noncomputable def nerveIsoColumn (E : Type w) [Category.{v} E] :
    (nerve E : SSet.{max w v}) ≅
      (simplexDiagram.op ⋙ functorSpace (trivialInvolution E)).flip.obj (op ⦋0⦌) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun F => ComposableArrows.mk₀ ⟨F, F.map_id⟩
      invFun := fun G => (G.obj 0).obj
      left_inv := fun _ => rfl
      right_inv := fun _ => ComposableArrows.ext₀ rfl }) fun f => by
    ext F
    exact ComposableArrows.ext₀ rfl

end FurtherProofs.MultifusionClassification
