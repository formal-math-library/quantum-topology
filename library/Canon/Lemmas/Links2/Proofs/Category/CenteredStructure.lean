/-
Centred structures on bimodule categories: the proofs' version and the official one.
-/
import Canon.CategoryTheory.Monoidal.Braided.BrTens
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Centered

/-!
# Centred structures on bimodule categories: the proofs' version and the official one

A centred structure on a bimodule category `M` over `C` and `D` identifies the actions on `M` of an
object of `X` through two monoidal functors from `X` to the centres of `C` and `D`. The proofs
define it for all linear bimodule categories with right exact actions, the official version for
locally presentable ones with cocontinuous actions. Where both are defined they agree.

## Main results

* `Published2.Links.CenteredStructure.bimoduleActionEquiv`: for cocontinuous actions the bimodule
  structures of the proofs are the official ones.
* `Published2.Links.CenteredStructure.centeredStructureEquiv`: on an official bimodule category the
  centred structures of the proofs are the official ones, with the same isomorphisms.
-/

universe w v u u₁ v₁

open CategoryTheory MonoidalCategory Limits

namespace Published2.Links.CenteredStructure

variable {k : Type w} [CommRing k] {C D M : Pr.{w, v, u} k} [MonoidalCategory C]
  [Pr.IsTensorCategory k C] [MonoidalCategory D] [Pr.IsTensorCategory k D]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- A functor that is linear and cocontinuous is linear and right exact. -/
theorem isRightExactLinear {N P : Pr.{w, v, u} k} {F : N ⥤ P}
    (h : ∃ _ : F.Additive, F.Linear k ∧ PreservesColimitsOfSize.{v, v} F) :
    Canon.IsRightExactLinear k F :=
  have := h.2.2
  ⟨h.1, h.2.1, PreservesColimitsOfSize.preservesFiniteColimits _⟩

variable (C D M) in
/-- For cocontinuous actions of tensor categories on a locally presentable linear category, the
bimodule structures of the proofs are the official ones, with the same middle isomorphisms. -/
def bimoduleActionEquiv [Pr.IsLeftModuleCategory k C M] [Pr.IsRightModuleCategory k D M] :
    Canon.BimoduleCategory k C D M ≃ BimoduleAction C D M where
  toFun h :=
    { middleAssoc := h.middle
      middleAssoc_naturality_left := h.middle_naturality_left
      middleAssoc_naturality_mid := h.middle_naturality
      middleAssoc_naturality_right := h.middle_naturality_right
      pentagon_left := h.pentagon_left
      pentagon_right := h.pentagon_right
      triangle_left := h.triangle_left
      triangle_right := h.triangle_right }
  invFun h :=
    have hC := Pr.IsLeftModuleCategory.isBilinearCocontinuous_leftAction (k := k) (A := C) (M := M)
    have hD := Pr.IsRightModuleCategory.isBilinearCocontinuous_rightAction
      (k := k) (A := D) (M := M)
    { left_actionLeft := fun c => isRightExactLinear (hC.1 c)
      left_actionRight := fun m => isRightExactLinear (hC.2 m)
      right_actionRight := fun d => isRightExactLinear (hD.2 d)
      right_actionLeft := fun m => isRightExactLinear (hD.1 m)
      middle := h.middleAssoc
      middle_naturality_left := h.middleAssoc_naturality_left
      middle_naturality := h.middleAssoc_naturality_mid
      middle_naturality_right := h.middleAssoc_naturality_right
      pentagon_left := h.pentagon_left
      pentagon_right := h.pentagon_right
      triangle_left := h.triangle_left
      triangle_right := h.triangle_right }

/-- The official bimodule structure as one of the proofs. -/
abbrev otherBimodule (C D M : Pr.{w, v, u} k) [MonoidalCategory C] [Pr.IsTensorCategory k C]
    [MonoidalCategory D] [Pr.IsTensorCategory k D] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [Pr.BimoduleCategory C D M] : Canon.BimoduleCategory k C D M :=
  (bimoduleActionEquiv C D M).symm inferInstance

attribute [local instance] otherBimodule

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]

/-- A functor to the centre, with values in the centre of the proofs, which is the same category. -/
abbrev toDrinfeldCenter {C : Type*} [Category* C] [MonoidalCategory C] (F : X ⥤ Center C) :
    X ⥤ Canon.DrinfeldCenter C :=
  F

instance {C : Type*} [Category* C] [MonoidalCategory C] (F : X ⥤ Center C) [F.Monoidal] :
    (toDrinfeldCenter F).Monoidal :=
  inferInstanceAs F.Monoidal

/-- **Centred structures agree**: let `M` be a bimodule category over tensor categories `C` and `D`
in the official sense, all locally presentable, and let `F` and `G` be monoidal functors from `X` to
the centres of `C` and `D`. The centred structures of the proofs on `M` are the official ones, with
the same isomorphisms between the two actions of an object of `X`. -/
def centeredStructureEquiv [Pr.BimoduleCategory C D M] (F : X ⥤ Center C) [F.Monoidal]
    (G : X ⥤ Center D) [G.Monoidal] :
    Canon.CenteredStructure k (toDrinfeldCenter F) (toDrinfeldCenter G) M ≃
      Pr.CenteredStructure F G M where
  toFun h :=
    { η := h.iso
      naturality_left := h.naturality_left
      naturality_right := h.naturality_right
      action_left := h.iso_left_action
      action_right := h.iso_right_action
      tensor := h.iso_tensor }
  invFun h :=
    { iso := h.η
      naturality_left := h.naturality_left
      naturality_right := h.naturality_right
      iso_left_action := h.action_left
      iso_right_action := h.action_right
      iso_tensor := h.tensor }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence of centred structures keeps the isomorphisms between the two actions. -/
theorem centeredStructureEquiv_η [Pr.BimoduleCategory C D M] (F : X ⥤ Center C) [F.Monoidal]
    (G : X ⥤ Center D) [G.Monoidal]
    (h : Canon.CenteredStructure k (toDrinfeldCenter F) (toDrinfeldCenter G) M) (x : X) (m : M) :
    (centeredStructureEquiv F G h).η x m = h.iso x m :=
  rfl

end Published2.Links.CenteredStructure
