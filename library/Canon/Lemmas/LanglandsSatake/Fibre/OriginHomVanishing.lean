/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyNoQuotient
import Canon.Lemmas.LanglandsSatake.Fibre.SwapModule
import Canon.Lemmas.LanglandsSatake.HolonomicPreservation

/-!
# No map from the module of a family over the line to its fibre at the origin

A quasi-coherent module on a product with the line without quasi-coherent quotient at the origin,
as is the module of the family of pairs, has no non-zero map to the direct image of a holonomic
module on the fibre at the origin, in particular to that of a cohomology of a direct image to the
fibre of a holonomic module.

## Main results

* `LanglandsSatake.eq_zero_to_originSlice`
* `LanglandsSatake.eq_zero_to_originSlice_homology`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory
open scoped Polynomial
open Polynomial (X)

noncomputable section

namespace LanglandsSatake

attribute [local instance] smooth_line

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  (A : SmoothVariety k)
  [Smooth (prodVariety A (parameterVariety k k[X])).obj.hom]
  {L : SheafOfModules.{u}
    (differentialOperatorSheaf (prodVariety A (parameterVariety k k[X])).obj)}
  (hL : isQuasicoherentDModule (prodVariety A (parameterVariety k k[X])).obj L)
  (hquot : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (p : L ⟶ Q), Epi p →
    isQuasicoherentDModule (prodVariety A (parameterVariety k k[X])).obj Q →
    IsZero (Q.over (puncture A (X : k[X]))) → IsZero Q)

include hL hquot in
/-- **No map to a module on the fibre at the origin.** -/
theorem eq_zero_to_originSlice [Smooth A.obj.hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf A.obj)} (hM : IsHolonomicDModule M)
    (g : L ⟶ (pushforwardDModule (originSlice A).hom).obj M) : g = 0 := by
  have : IsClosedImmersion (toSchemeHom (originSlice A)) :=
    isClosedImmersion_slice (originSlice_fst _) (originSlice_snd _)
  have : IsClosedImmersion (originSlice A).hom.left :=
    ‹IsClosedImmersion (toSchemeHom (originSlice A))›
  exact eq_zero_of_no_quotient hL hquot (isHolonomicDModule_pushforward (originSlice A) hM).1.1
    ((isZeroOn_pushforwardDModule_iff (originSlice A).hom _).2 fun _ hV =>
      subsingleton_of_forall_eq 0 fun _ => dSections_ext_nhds fun z hz =>
        (notMem_puncture A _ (ker_lineOrigin k) rfl (originSlice_snd A) z (hV hz)).elim) g

include hL hquot in
/-- **No map to a cohomology of a direct image to the fibre at the origin.** -/
theorem eq_zero_to_originSlice_homology [Smooth A.obj.hom] {S₀ : SmoothVariety k}
    [Smooth S₀.obj.hom] (f₀ : S₀ ⟶ A)
    {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj)} (hK₀ : IsHolonomicDModule K₀)
    (n : ℤ)
    (g : L ⟶ (pushforwardDModule (originSlice A).hom).obj ((homologyFunctor _ n).obj
      ((directImage f₀.hom).obj ((singleFunctor _ 0).obj K₀)))) : g = 0 :=
  eq_zero_to_originSlice A hL hquot
    ((holonomicPreservation.push f₀ _ (holonomicComplexes_single S₀.obj hK₀)).2 n) g

end LanglandsSatake

end
