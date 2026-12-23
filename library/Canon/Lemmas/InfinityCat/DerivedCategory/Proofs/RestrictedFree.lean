import Canon.Lemmas.Algebra.Homology.FreeChainClasses
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive

/-!
# The free module after restriction of scalars, in localisations of complexes

A map of localisations of complexes of modules that agrees with restriction of scalars along a
map of rings carries the free module of the larger ring to an object receiving a universal class
from the free module of the smaller one, and it detects zero objects. The endomorphisms of the
free module in a localisation are those of the ring.

## Main results

* `InfinityCat.exists_bijective_restrictedFree`;
* `InfinityCat.isZero_of_isZero_restricted`;
* `InfinityCat.bijective_freeClass`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet
open CobordismGeneral.Localisation
open SSet.Truncated (mapHomotopyCategory)

namespace InfinityCat

variable {A S : Type u} [Ring A] [Ring S] (f : A →+* S) {LA LB : SSet.{u + 1}}
  [Quasicategory LA] [Quasicategory LB]
  {i : nerve (ChainComplex (ModuleCat.{u} S) ℤ) ⟶ LA}
  {j : nerve (ChainComplex (ModuleCat.{u} A) ℤ) ⟶ LB}

/-- The class of a map of complexes in a localisation. -/
abbrev complexClass (i : nerve (ChainComplex (ModuleCat.{u} S) ℤ) ⟶ LA) :
    ChainComplex (ModuleCat.{u} S) ℤ ⥤ hoFunctor.obj LA :=
  nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map i)

variable
  (hi : IsLocalizationAt
    (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.down ℤ))) i)
  (hj : IsLocalizationAt
    (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.down ℤ))) j)
  {L : LA ⟶ LB}
  (hL : NatEquiv (i ≫ L)
    (nerveMap ((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex _) ≫ j))

omit [Quasicategory LA] in
include hL in
/-- A map that agrees with restriction of scalars agrees with it on the classes of maps. -/
theorem nonempty_iso_complexClass_restrict :
    Nonempty (complexClass i ⋙ (hoFunctor.map L).toFunctor ≅
      (ModuleCat.restrictScalars.{u} f).mapHomologicalComplex _ ⋙ complexClass j) := by
  obtain ⟨θ⟩ := (areNaturallyEquivalent_of_natEquiv hL).nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at θ
  exact ⟨Functor.isoWhiskerLeft nerveToHo θ ≪≫ eqToIso (congrArg
    (· ⋙ mapHomotopyCategory ((truncation 2).map j))
    (nerveToHo_comp_nerveMap ((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex _)))⟩

include hi hj hL in
/-- **The restriction of the free module is corepresented by the free module.** -/
theorem exists_bijective_restrictedFree (n : ℤ) :
    ∃ u : hoObj (j.app (op ⦋0⦌) (ComposableArrows.mk₀ (ModuleCat.freeSingle A n))) ⟶
        (hoFunctor.map L).toFunctor.obj
          (hoObj (i.app (op ⦋0⦌) (ComposableArrows.mk₀ (ModuleCat.freeSingle S n)))),
      ∀ Y, Function.Bijective
        fun g : hoObj (i.app (op ⦋0⦌) (ComposableArrows.mk₀ (ModuleCat.freeSingle S n))) ⟶ Y =>
          u ≫ (hoFunctor.map L).toFunctor.map g := by
  have : (complexClass i).IsLocalization (HomologicalComplex.quasiIso _ _) :=
    isLocalization_nerveToHo_comp hi
  have : (complexClass j).IsLocalization (HomologicalComplex.quasiIso _ _) :=
    isLocalization_nerveToHo_comp hj
  obtain ⟨θ⟩ := nonempty_iso_complexClass_restrict f hL
  obtain ⟨u, hu⟩ := ModuleCat.exists_freeSingle_restrict f n
  exact ⟨_, fun Y =>
    ModuleCat.bijective_freeSingle_restrict f (complexClass i) (complexClass j) θ u hu Y⟩

include hi hj hL in
/-- **Restriction of scalars detects zero objects.** -/
theorem isZero_of_isZero_restricted (hLA : IsStableCategory LA) {X : hoFunctor.obj LA}
    (hX : IsZero ((hoFunctor.map L).toFunctor.obj X)) : IsZero X := by
  have : (complexClass i).IsLocalization (HomologicalComplex.quasiIso _ _) :=
    isLocalization_nerveToHo_comp hi
  have : (complexClass j).IsLocalization (HomologicalComplex.quasiIso _ _) :=
    isLocalization_nerveToHo_comp hj
  have := hasZeroObject_hoFunctor hLA.exists_zero
  obtain ⟨θ⟩ := nonempty_iso_complexClass_restrict f hL
  exact ModuleCat.isZero_of_isZero_restrict f (complexClass i) (complexClass j) θ hX

include hi in
/-- **The endomorphisms of the free module in a localisation are those of the ring.** -/
theorem bijective_freeClass (n : ℤ) :
    Function.Bijective fun a : End (ModuleCat.of S S) =>
      (complexClass i).map ((HomologicalComplex.single (ModuleCat.{u} S) (ComplexShape.down ℤ)
        n).map a) := by
  have : (complexClass i).IsLocalization (HomologicalComplex.quasiIso _ _) :=
    isLocalization_nerveToHo_comp hi
  refine Function.Bijective.comp (f := fun a : End (ModuleCat.of S S) => a.hom)
    (ModuleCat.bijective_map_single_map (complexClass i) n) ⟨fun a b h => ?_, fun a => ?_⟩
  · exact ModuleCat.hom_ext h
  · exact ⟨ModuleCat.ofHom a, rfl⟩

end InfinityCat

end
