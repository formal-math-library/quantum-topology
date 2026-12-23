/-
The functor `d ↦ - ⊙ᵣ d` as a functor of bimodule categories.
-/
import Canon.Published3.ModuleCategory.CocontinuousModuleFunctor
import Canon.TensorCat.BimoduleBalanced

/-!
# The functor from the acting category to module endofunctors

Let `M` be a `(C, D)`-bimodule category. The functor `d ↦ - ⊙ᵣ d` from `D` to the category of
`C`-module functors from `M` to `M` commutes with both actions of `D`, by the associativity
constraints `m ⊙ᵣ (d ⊗ d') ≅ (m ⊙ᵣ d) ⊙ᵣ d'`.
-/

namespace Published3.CocontinuousModuleFunctor

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction PrTensor TensorCat
open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe u

variable {k : Type u} [Field k] {C D : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  [Category.{u} D] [MonoidalCategory D] {M : Type (u + 1)} [Category.{u} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  (hM : ∀ d : D, IsCocontinuousLinear k (MonoidalRightAction.actionRight M d))

/-- The isomorphism of module functors `- ⊙ᵣ (d ⊗ d') ≅ (- ⊙ᵣ d) ⊙ᵣ d'`. -/
def rightActionFunctorIso (d d' : D) :
    (rightActionFunctor (C := C) hM).obj (d ⊗ d') ≅
      (bimoduleStructure hM hM).leftAction.actionObj d ((rightActionFunctor hM).obj d') :=
  ObjectProperty.isoMk _ (ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m => αᵣ m d d') fun f => by
      change f ⊵ᵣ (d ⊗ d') ≫ _ = _ ≫ (f ⊵ᵣ d) ⊵ᵣ d'
      simp) fun c m => by
    change (αᵣ (c ⊙ₗ m) d d').hom ≫ (BimoduleCategory.middleAssocIso c m d).hom ⊵ᵣ d' ≫
        (BimoduleCategory.middleAssocIso c (m ⊙ᵣ d) d').hom =
      (BimoduleCategory.middleAssocIso c m (d ⊗ d')).hom ≫ c ⊴ₗ (αᵣ m d d').hom
    rw [BimoduleCategory.pentagon_right])

/-- The functor `d ↦ - ⊙ᵣ d` commutes with the left actions of `D`. -/
@[instance_reducible]
def leftLinearRightActionFunctor :
    letI := (bimoduleStructure (C := C) hM hM).leftAction
    (rightActionFunctor (C := C) hM).LeftLinear D :=
  letI := (bimoduleStructure (C := C) hM hM).leftAction
  leftLinearOfLineator _ (rightActionFunctorIso hM)
    (fun {d d'} f e => by
      ext m
      change m ⊴ᵣ (f ▷ e) ≫ (αᵣ m d' e).hom = (αᵣ m d e).hom ≫ (m ⊴ᵣ f) ⊵ᵣ e
      simp)
    (fun d e e' f => by
      ext m
      change m ⊴ᵣ (d ◁ f) ≫ (αᵣ m d e').hom = (αᵣ m d e).hom ≫ (m ⊙ᵣ d) ⊴ᵣ f
      simp)
    (fun d d' e => by
      ext m
      change (αᵣ m (d ⊗ d') e).hom ≫ (αᵣ m d d').hom ⊵ᵣ e =
        m ⊴ᵣ (α_ d d' e).hom ≫ (αᵣ m d (d' ⊗ e)).hom ≫ (αᵣ (m ⊙ᵣ d) d' e).hom
      simp)
    (fun d => by
      ext m
      change (αᵣ m (𝟙_ D) d).hom ≫ (ρᵣ m).hom ⊵ᵣ d = m ⊴ᵣ (λ_ d).hom
      simp)

/-- The functor `d ↦ - ⊙ᵣ d` commutes with the right actions of `D`. -/
@[instance_reducible]
def rightLinearRightActionFunctor :
    letI := (bimoduleStructure (C := C) hM hM).rightAction
    (rightActionFunctor (C := C) hM).RightLinear D :=
  letI := (bimoduleStructure (C := C) hM hM).rightAction
  rightLinearOfLineator _ (rightActionFunctorIso hM)
    (fun d {e e'} f => by
      ext m
      change m ⊴ᵣ (d ◁ f) ≫ (αᵣ m d e').hom = (αᵣ m d e).hom ≫ (m ⊙ᵣ d) ⊴ᵣ f
      simp)
    (fun {d d'} f e => by
      ext m
      change m ⊴ᵣ (f ▷ e) ≫ (αᵣ m d' e).hom = (αᵣ m d e).hom ≫ (m ⊴ᵣ f) ⊵ᵣ e
      simp)
    (fun d e e' => by
      ext m
      change (αᵣ m d (e ⊗ e')).hom ≫ (αᵣ (m ⊙ᵣ d) e e').hom =
        m ⊴ᵣ (α_ d e e').inv ≫ (αᵣ m (d ⊗ e) e').hom ≫ (αᵣ m d e).hom ⊵ᵣ e'
      rw [← MonoidalRightAction.actionHom_associator, ← MonoidalRightAction.actionHomRight_comp_assoc,
        Iso.inv_hom_id, MonoidalRightAction.actionHomRight_id, Category.id_comp])
    (fun d => by
      ext m
      change (αᵣ m d (𝟙_ D)).hom ≫ (ρᵣ (m ⊙ᵣ d)).hom = m ⊴ᵣ (ρ_ d).hom
      simp)

/-- The functor `d ↦ - ⊙ᵣ d` is a functor of bimodule categories. -/
theorem rightActionFunctor_middle (d d' d'' : D) :
    letI := (bimoduleStructure (C := C) hM hM).leftAction
    letI := (bimoduleStructure (C := C) hM hM).rightAction
    letI := leftLinearRightActionFunctor (C := C) hM
    letI := rightLinearRightActionFunctor (C := C) hM
    (rightActionFunctor (C := C) hM).map (α_ d d' d'').hom ≫
        δₗ (rightActionFunctor (C := C) hM) d (d' ⊗ d'') ≫
          d ⊴ₗ δᵣ (rightActionFunctor (C := C) hM) d' d'' =
      δᵣ (rightActionFunctor (C := C) hM) (d ⊗ d') d'' ≫
        δₗ (rightActionFunctor (C := C) hM) d d' ⊵ᵣ d'' ≫
          ((bimoduleStructure hM hM).middle d ((rightActionFunctor hM).obj d') d'').hom := by
  ext m
  change m ⊴ᵣ (α_ d d' d'').hom ≫ (αᵣ m d (d' ⊗ d'')).hom ≫ (αᵣ (m ⊙ᵣ d) d' d'').hom =
    (αᵣ m (d ⊗ d') d'').hom ≫ (αᵣ m d d').hom ⊵ᵣ d'' ≫ 𝟙 _
  simp

end Published3.CocontinuousModuleFunctor
