import Canon.Lemmas.QuasiHopf.Reconstruction
import Canon.Published2.QuasiFibreTwist
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# The twist of a monoidal functor between categories of representations

A monoidal functor `F` between the categories of representations of two quasi-bialgebras, with a
comparison of the space of `X` with the space of `F X`, makes the functor that forgets the action of
`H` a quasi-fibre functor in two ways: the space of a tensor product is the tensor product of the
spaces, and it is also identified with it by the tensorator of `F`.  The invertible element of
`H ⊗ H` which the proofs attach to `F` is the official twist of these two structures.

## Main results

* `Published2.Links.QuasiFibre.twist_eq_iff`
-/

open CategoryTheory MonoidalCategory TensorProduct Hopf Hopf.QuasiBialgebra Hopf.QuasiBialgebra.Rep

universe u v

noncomputable section

namespace Published2.Links.QuasiFibre

variable {k : Type u} {H H' : Type v} [Field k] [Ring H] [Algebra k H] [Ring H'] [Algebra k H']
  (Q : Hopf.QuasiBialgebra k H) {Q' : Hopf.QuasiBialgebra k H'}

/-- The functor which forgets the action on a representation. -/
def space : Rep Q ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k X.V
  map f := ModuleCat.ofHom f.1

/-- The space of a tensor product of representations is the tensor product of the spaces. -/
def spaceTensor : (space Q).prod (space Q) ⋙ tensor (ModuleCat k) ≅ tensor (Rep Q) ⋙ space Q :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

variable {Q} {F : Rep Q ⥤ Rep Q'} (c : FiberComparison F) [F.Monoidal]

/-- The tensorator of `F`, read through the comparison of the spaces. -/
def comparedTensor :
    (space Q).prod (space Q) ⋙ tensor (ModuleCat k) ≅ tensor (Rep Q) ⋙ space Q :=
  NatIso.ofComponents (fun X =>
    (TensorProduct.congr (c.θ X.1) (c.θ X.2)).toModuleIso ≪≫
      (space Q').mapIso (Functor.Monoidal.μIso F X.1 X.2) ≪≫ (c.θ₂ X.1 X.2).toModuleIso.symm)
    fun f => ModuleCat.hom_ext (c.twistMap_natural f.1 f.2).symm

/-- **Twists.**  For a monoidal functor with a comparison of the spaces, an invertible element of
`H ⊗ H` acts as the official twist on the tensor products of all pairs of representations exactly if
it is the element which the proofs attach to the functor. -/
theorem twist_eq_iff [Module.Finite k H] (J : (H ⊗[k] H)ˣ) :
    (∀ X Y : Rep Q,
      (Published2.QuasiFibre.twist (spaceTensor Q) (comparedTensor c)).hom.app (X, Y) =
        ModuleCat.ofHom (extTensorRep X.ρ Y.ρ J)) ↔ J = c.twistUnit := by
  have h : ∀ X Y : Rep Q,
      (Published2.QuasiFibre.twist (spaceTensor Q) (comparedTensor c)).hom.app (X, Y) =
        ModuleCat.ofHom (extTensorRep X.ρ Y.ρ c.twistUnit) := fun X Y =>
    ModuleCat.hom_ext (c.twistMap_eq X Y)
  refine ⟨fun hJ => Units.ext (extTensorRep_regular_injective Q ?_), fun hJ => hJ ▸ h⟩
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((hJ (regular Q) (regular Q)).symm.trans (h _ _))) (cyc Q ⊗ₜ[k] cyc Q)

end Published2.Links.QuasiFibre
