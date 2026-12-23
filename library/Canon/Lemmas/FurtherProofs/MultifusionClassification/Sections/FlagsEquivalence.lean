import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.BisimplicialZero
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Columns
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.ConstantDiagrams
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.KanFlags
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Strings

/-!
# The nerve and the space of flags

The space of flags of a category with sections of contractible diagrams is equivalent to its nerve:
the strings and the diagrams of flags are both equivalent to the constant ones.

## Main definitions

* `flagDiagram`: the flags of the standard simplices as categories with the trivial involution.

## Main results

* `isEquivariantWeakEquivalence_toFlagSuperspace`
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

noncomputable section

namespace FurtherProofs.MultifusionClassification

/-- The flags of the standard simplices as categories with the trivial involution. -/
def flagDiagram : SimplexCategory ⥤ InvolutiveCat.{0} where
  obj n := { carrier := Flags n.len, involution := trivialInvolution _ }
  map f := ⟨(Flags.map f.toOrderHom).monotone.functor, fun _ => rfl⟩
  map_id _ := Subtype.ext (Flags.functor_ext Flags.map_id)
  map_comp f g := Subtype.ext (Flags.functor_ext (Flags.map_comp f.toOrderHom g.toOrderHom))

/-- The last vertices of flags. -/
def flagLast : flagDiagram ⟶ simplexDiagram where
  app n := ⟨(Flags.last n.len).monotone.functor, fun _ => rfl⟩
  naturality _ n f := Subtype.ext (Flags.functor_ext (E := Fin (n.len + 1))
    (Flags.last_map f.toOrderHom))

variable {V : Type w} [Category.{v} V]

variable (V) in
/-- The space of flags as the first column of the spaces of strings of diagrams. -/
def flagSpaceIsoColumn :
    flagSpace V ≅ (flagDiagram.op ⋙ functorSpace (trivialInvolution V)).flip.obj (op ⦋0⦌) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun F => ComposableArrows.mk₀ ⟨F, F.map_id⟩
      invFun := fun G => (G.obj 0).obj
      left_inv := fun _ => rfl
      right_inv := fun _ => ComposableArrows.ext₀ rfl }) fun f => by
    ext F
    exact ComposableArrows.ext₀ rfl

/-- The space of flags of a category with sections is equivalent to its nerve. -/
theorem isEquivariantWeakEquivalence_toFlagSuperspace {θ : IdInvolution V} (S : Sections.{u} θ) :
    IsEquivariantWeakEquivalence (toFlagSuperspace θ) := by
  let α := Functor.whiskerRight (NatTrans.op flagLast) (functorSpace (trivialInvolution V))
  have e : (toFlagSuperspace θ).hom = (nerveIsoColumn V).hom ≫
      ((flipFunctor _ _ _).map α).app (op ⦋0⦌) ≫ (flagSpaceIsoColumn V).inv := by
    ext n F
    rfl
  have h := isWeakEquivalence_flip_zero α (fun n => isWeakEquivalence_restrictDiagram
      (Flags.last n.unop.len).monotone.functor S
      ⟨0, Zigzag.of_inv { app := fun i => homOfLE (Fin.zero_le i) }⟩ (contracts_flags _))
    (isWeakEquivalence_column _ simplexDiagram (fun _ => 𝟭 _) fun _ _ => rfl)
    (isWeakEquivalence_column _ flagDiagram (fun n => (Flags.last n.len).monotone.functor)
      fun f x => Flags.last_map f.toOrderHom x)
  exact (congrArg IsWeakEquivalence e).mpr ((isWeakEquivalence_of_isIso (nerveIsoColumn V).hom).comp
    (h.comp (isWeakEquivalence_of_isIso (flagSpaceIsoColumn V).inv)))

end FurtherProofs.MultifusionClassification
