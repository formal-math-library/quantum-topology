/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsIso
import Canon.Lemmas.LanglandsSatake.Convolution.OpenExtensionRestrict
import Canon.Lemmas.LanglandsSatake.Fibre.CutFibre
import Canon.Lemmas.LanglandsSatake.Fibre.LocalisationExtension
import Canon.Lemmas.LanglandsSatake.Fibre.LocalisationStalk
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact

/-!
# Modules of a fibre are determined near it

A module that vanishes on an open `D'` is determined on every open `D` that covers the space with
`D'`. So the target of the cut of a function is determined on the opens containing its zeros: a
fibre of a family lying where another function is invertible is read there, as the central fibre
is through the localisation.

## Main results

* `LanglandsSatake.isIso_extendFromOpenUnit_of_isZeroOn`
* `LanglandsSatake.isQuasicoherentDModule_cutTarget`
* `LanglandsSatake.isIso_extendFromOpenUnit_cutTarget`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- **A module vanishing on `D'` is determined on `D`** when the two opens cover. -/
theorem isIso_extendFromOpenUnit_of_isZeroOn {D D' : X.left.Opens} (h : D ⊔ D' = ⊤)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsZeroOn M D') :
    IsIso ((extendFromOpenUnit D (differentialOperatorSheaf X)).app M) := by
  refine SheafOfModules.isIso_of_stalkAb _ fun x => (ConcreteCategory.isIso_iff_bijective _).2 ?_
  rcases (h.ge (Opens.mem_top x) : x ∈ D ⊔ D') with hx | hx
  · exact bijective_stalkAb_map_of_app _ (fun W hW =>
      bijective_resHom_of_eq M inf_le_right (inf_eq_right.2 hW)) hx
  · exact bijective_stalkAb_map_of_app _ (fun W hW => by
      have h₁ : Subsingleton (M.val.obj (op W)) := hM W hW
      have h₂ : Subsingleton (((extendFromOpen D (differentialOperatorSheaf X)).obj M).val.obj
          (op W)) := hM (D ⊓ W) (inf_le_right.trans hW)
      exact ⟨fun a b _ => h₁.elim a b, fun b => ⟨0, h₂.elim _ b⟩⟩) hx

variable [CharZero k] [Smooth X.hom] (s : Γ(X.left, ⊤))
  {L : SheafOfModules.{u} (differentialOperatorSheaf X)} [Mono ((localisationUnit s).app L)]

/-- The target of the cut of a quasi-coherent module is quasi-coherent. -/
theorem isQuasicoherentDModule_cutTarget (hL : isQuasicoherentDModule X L) :
    isQuasicoherentDModule X ((cutTarget s).obj L) := by
  have hS := shortExact_cutSequence (K := L) s
  let η := (localisationUnit s).app L
  have hc : isQuasicoherentDModule X (cokernel η) :=
    isQuasicoherentDModule_cokernel η hL (isQuasicoherentDModule_localisation s hL)
  let e : cokernel η ≅ (cutTarget s).obj L :=
    (cokernelIsCokernel η).coconePointUniqueUpToIso hS.gIsCokernel
  exact (isQuasicoherentDModule X).prop_of_iso e hc

/-- **The target of the cut of `s` is determined on every open containing the zeros of `s`.** -/
theorem isIso_extendFromOpenUnit_cutTarget {D : X.left.Opens} (h : D ⊔ X.left.basicOpen s = ⊤) :
    IsIso ((extendFromOpenUnit D (differentialOperatorSheaf X)).app ((cutTarget s).obj L)) :=
  isIso_extendFromOpenUnit_of_isZeroOn h
    (isZeroOn_basicOpen_of_isZero_localisation s (isZero_localisation_cutTarget s L))

end LanglandsSatake

end
