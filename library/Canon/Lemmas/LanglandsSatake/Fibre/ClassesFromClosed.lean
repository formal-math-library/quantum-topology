import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.Lemmas.LanglandsSatake.Fibre.SupportedClasses
import Canon.Lemmas.SatakeTheory.CompactDeRham.SupportedPart
import Canon.Lemmas.SatakeTheory.ExtensionByZero.InverseImage
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Classes supported on a closed subset

For a closed subset `T` let `O_T` be the extension by zero of the restriction of a sheaf of modules
`O` to `T`. A class in `Ext^m(O, M)` comes from `Ext^m(O_T, M)`, the extensions with support in `T`,
exactly if it vanishes on the complement of `T`, and exactly if its map in the derived category
factors through a complex that vanishes there.

## Main results

* `LanglandsSatake.mem_classesOutside_iff`: classes that vanish on an open.
* `LanglandsSatake.mem_classesOutside_compl_iff`: classes that come from a closed subset.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian TopologicalSpace SheafOfModules ClassicalLanglands
  LanglandsStatement DerivedCategory

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {O M : SheafOfModules.{u} R} {m : ℕ}

/-- **The classes supported outside an open are those that vanish on it.** -/
theorem mem_classesOutside_iff (U : Opens X) (a : Ext O M m) :
    a ∈ classesOutside U O M m ↔
      (Ext.mk₀ (sectionsSupportedInι O U)).comp a (zero_add m) = 0 := by
  constructor
  · rintro ⟨N, u, v, hN, huv⟩
    ext
    have h0 : IsIso (sectionsSupportedInι (sectionsSupportedIn O U) U) :=
      isIso_sectionsSupportedInι_self _ O le_rfl
    have h := SatakeTheory.leftOrthogonal_supportOutside (R := R) U (N := sectionsSupportedIn O U) 0
      ((singleFunctor _ 0).map (sectionsSupportedInι O U) ≫ u) hN
    rw [Ext.comp_hom, Ext.mk₀_hom, Ext.zero_hom, ShiftedHom.mk₀_comp, ← huv, ← Category.assoc]
    exact (congrArg (· ≫ v) h).trans zero_comp
  · intro h
    have hS : (ShortComplex.mk (sectionsSupportedInι O U) (cokernel.π _)
        (cokernel.condition _)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₂ hS M a h
    refine ⟨(singleFunctor _ 0).obj (cokernel (sectionsSupportedInι O U)),
      (singleFunctor _ 0).map (cokernel.π _), b.hom,
      SatakeTheory.supportOutside_single U (fun x hx => ?_) 0, ?_⟩
    · exact (hS.map_of_exact (stalkAb R x)).isIso_f_iff.1 (isIso_stalkAb_sectionsSupportedInι O hx)
    · rw [← hb, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]

/-- **The classes supported outside the complement of a closed subset `T` are those that come from
extensions of `O_T`.** -/
theorem mem_classesOutside_compl_iff {T : Set X} (hT : IsClosed T) (a : Ext O M m) :
    a ∈ classesOutside ⟨Tᶜ, hT.isOpen_compl⟩ O M m ↔
      ∃ b : Ext ((extendByZero hT.isLocallyClosed).obj O) M m,
        (Ext.mk₀ (restrictToClosed O hT)).comp b (zero_add m) = a := by
  have hU : (⟨Tᶜ, hT.isOpen_compl⟩ : Opens X) = exteriorOpens T :=
    Opens.ext (congrArg (·ᶜ) hT.closure_eq.symm)
  rw [hU, mem_classesOutside_iff]
  refine ⟨Ext.contravariant_sequence_exact₂ (shortExact_restrictToClosed hT O) M a, ?_⟩
  rintro ⟨b, rfl⟩
  rw [Ext.mk₀_comp_mk₀_assoc, sectionsSupportedInι_restrictToClosed, Ext.mk₀_zero, Ext.zero_comp]

end

end LanglandsSatake
