import Canon.Lemmas.Links3.Proofs.HigherCategory.VerticalComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Composite

/-!
# Composites with the dual of a centred bimodule

In the proofs on the Morita theory of braided tensor categories the dual of a centred bimodule `M`,
composed with another bimodule `L`, is presented as the bimodule of module functors from `M` to `L`.
This is an official composite.

## Main results

* `Published3.Links.DualComposition.exists_composite`: a presentation of a composite in the proofs
  is an official one, with the same balanced functor.
* `Published3.Links.DualComposition.exists_composite_dualComposition`: the composite with the dual.
* `Published3.Links.DualComposition.dualComposition_obj`: its balanced functor.
-/

universe u

namespace Published3.Links.DualComposition

open CategoryTheory MonoidalCategory Limits Canon.Bridge.PrTensorCells BraidedDualizability
open scoped MonoidalLeftAction

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided
  bimoduleCategory carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal
  rightFunctorMonoidal algLeftMonoidal algRightMonoidal

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k}

section Official

variable {C D E : PrTensor.CentralAlg A B}

/-- The centred structure for `A` is kept by the passage to the official notion and back. -/
theorem centeredLeft_centeredBack (U : Canon.CenteredBimodule (alg C) (alg D)) :
    (centered (centeredBack U)).centeredLeft = U.centeredLeft := by
  obtain ⟨T, L, R⟩ := U
  let _ := T.leftAction
  let _ := T.rightAction
  let _ := T.bimodule
  exact centeredStructure_ext (funext fun a => pairCentering_left (bimodBack T) L R a)

/-- The centred structure for `B` is kept by the passage to the official notion and back. -/
theorem centeredRight_centeredBack (U : Canon.CenteredBimodule (alg C) (alg D)) :
    (centered (centeredBack U)).centeredRight = U.centeredRight := by
  obtain ⟨T, L, R⟩ := U
  let _ := T.leftAction
  let _ := T.rightAction
  let _ := T.bimodule
  exact centeredStructure_ext (funext fun b => pairCentering_right (bimodBack T) L R b)

/-- Over official central algebras a presentation of a composite in the proofs is an official
one. -/
theorem exists_composite_centeredBack {U : Canon.CenteredBimodule (alg C) (alg D)}
    {V : Canon.CenteredBimodule (alg D) (alg E)} {Y : Canon.CenteredBimodule (alg C) (alg E)}
    (T : Canon.VerticalComposition U V Y) :
    ∃ c : PrTensor.CenteredBimod.Composite (centeredBack U) (centeredBack V) (centeredBack Y),
      c.toComposite = bimodCompositeBack T.toBimoduleBalancedFunctor T.universal := by
  refine ⟨⟨_, (VerticalComposites.eq_ofBimodComposite_iff _).2 ⟨?_, ?_⟩⟩, rfl⟩
  · rw [centeredLeft_centeredBack, centeredLeft_centeredBack, centeredLeft_centeredBack]
    exact T.centeredLeft
  · rw [centeredRight_centeredBack, centeredRight_centeredBack, centeredRight_centeredBack]
    exact T.centeredRight

end Official

variable {Z W X : Canon.CentralAlgebra (br A) (br B)}

/-- **Composites.**  A presentation of `Y` as the composite of `U` and `V` in the proofs is an
official one, with the same balanced functor. -/
theorem exists_composite {U : Canon.CenteredBimodule Z W} {V : Canon.CenteredBimodule W X}
    {Y : Canon.CenteredBimodule Z X} (T : Canon.VerticalComposition U V Y) :
    ∃ c : PrTensor.CenteredBimod.Composite ((centeredBimoduleEquiv Z W).symm U)
        ((centeredBimoduleEquiv W X).symm V) ((centeredBimoduleEquiv Z X).symm Y),
      c.toComposite = bimodCompositeBack T.toBimoduleBalancedFunctor T.universal :=
  exists_composite_centeredBack (VerticalComposites.moveVertical (algBackIso Z).symm
    (algBackIso W).symm (algBackIso X).symm U V Y T)

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

variable (M : Canon.CenteredBimodule Z W) (L : Canon.CenteredBimodule Z X)
  [LocallySmall.{u} (Canon.CocontinuousModuleFunctor k Z.carrier M.carrier Z.carrier)]
  [LocallySmall.{u} (Canon.CocontinuousModuleFunctor k Z.carrier M.carrier L.carrier)]
  [IsLocallyPresentable.{u}
    (ShrinkHoms (Canon.CocontinuousModuleFunctor k Z.carrier M.carrier Z.carrier))]
  [IsLocallyPresentable.{u}
    (ShrinkHoms (Canon.CocontinuousModuleFunctor k Z.carrier M.carrier L.carrier))]
  (hZ : Z.IsMultifusion) (hL : L.IsFiniteSemisimple)

/-- The balanced functor of the composite with the dual takes a module functor `φ` and an object `l`
to the module functor `m ↦ φ m ⊙ₗ l`. -/
theorem dualComposition_obj
    (φ : ShrinkHoms (Canon.CocontinuousModuleFunctor k Z.carrier M.carrier Z.carrier))
    (l : L.carrier) (m : M.carrier) :
    (ShrinkHoms.fromShrinkHoms (C' := Canon.CocontinuousModuleFunctor k Z.carrier M.carrier
      L.carrier) (((M.dualComposition L hZ hL).toFunctor.obj φ).obj l)).obj.functor.obj m =
        (ShrinkHoms.fromShrinkHoms φ).obj.functor.obj m ⊙ₗ l :=
  rfl

/-- **Composites with the dual.**  In the proofs the bimodule of module functors from `M` to `L` is
presented as the composite of the dual of `M` with `L`.  This is an official presentation of the
corresponding official bimodules, with the same balanced functor. -/
theorem exists_composite_dualComposition :
    ∃ c : PrTensor.CenteredBimod.Composite ((centeredBimoduleEquiv W Z).symm M.dual)
        ((centeredBimoduleEquiv Z X).symm L)
          ((centeredBimoduleEquiv W X).symm (M.moduleFunctors L)),
      c.toComposite = bimodCompositeBack (M.dualComposition L hZ hL).toBimoduleBalancedFunctor
        (M.dualComposition L hZ hL).universal :=
  exists_composite _

end Published3.Links.DualComposition
