import Canon.Lemmas.ClassicalLanglands.DModule.StructureSimple
import Canon.Lemmas.LanglandsSatake.Fibre.LowestFactor
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitComparison
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SupportedBounds
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Crystals with proper support have no flat sections

On an irreducible smooth scheme of dimension `d` a crystal with values in cohomological degrees at
least `0` that vanishes on a non-empty open part has no map from the structure sheaf but zero: such
a map is one of D-modules from the functions to the cohomology in degree zero, and the functions are
a simple D-module.

## Main results

* `LanglandsStatement.subsingleton_hom_structureSheaf_of_vanishesOn`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint SatakeTheory TopologicalSpace
open ClassicalLanglands hiding schemePrestack

attribute [local instance 10000] instHasWeakSheafifyOfHasSheafify

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]
  {W : (smoothSeparatedFiniteType k).FullSubcategory} [IrreducibleSpace W.obj.left]
  {U : W.obj.left.Opens}

/-- The functions have no maps but zero to D-modules without sections over a non-empty open part. -/
theorem eq_zero_of_dModulesOff (hU : (U : Set W.obj.left).Nonempty) {N : DModule W.obj}
    (hN : dModulesOff W U N) (f : DModule.structureSheaf W.obj ⟶ N) : f = 0 := by
  have := W.property.1
  obtain ⟨_, hs⟩ := isSimpleDModule_structureModule W.obj
  have : Simple (DModule.structureSheaf W.obj) := hs
  by_contra hf
  have : Mono f := mono_of_nonzero_from_simple hf
  obtain ⟨x, hx⟩ := hU
  obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.1 W.obj.left.isBasis_affineOpens hx
  have h := ModuleCat.subsingleton_of_isZero (dModulesOff_of_mono f hN V hV hVU)
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  exact not_subsingleton Γ(W.obj.left, V) h

/-- **Crystals with proper support have no flat sections.** -/
theorem subsingleton_hom_structureSheaf_of_vanishesOn [IsAlgClosed k] {d : ℕ}
    (hW : dimensionLocus W.obj d = ⊤) (hU : (U : Set W.obj.left).Nonempty)
    {K : (QCoh (schemePrestack W.obj).deRham : SSet.{u + 1}) _⦋0⦌}
    (hK : HasChartBound (schemePrestack W.obj) d K) (hKU : VanishesOn U K) :
    Subsingleton (hoObj (structureSheaf (schemePrestack W.obj).deRham) ⟶ hoObj K) := by
  let := HasDerivedCategory.standard (DModule W.obj)
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_isCrystalComparison_unit W
  have := hE.isEquivalence
  let M := E.objPreimage (hoObj K)
  let j : E.obj M ≅ hoObj K := E.objObjPreimageIso (hoObj K)
  have hM := (hE.vanishesOn_iff j U).1 hKU
  have : M.IsGE 0 := sub_self (d : ℤ) ▸
    (hE.hasChartBound_iff j (hW ▸ fun _ _ => trivial) hM d).1 hK
  have h₀ (f : (DerivedCategory.singleFunctor (DModule W.obj) 0).obj
      (DModule.structureSheaf W.obj) ⟶ M) : f = 0 :=
    LanglandsSatake.eq_zero_of_forall_homology (eq_zero_of_dModulesOff hU (hM 0)) f
  have : Subsingleton ((DerivedCategory.singleFunctor (DModule W.obj) 0).obj
      (DModule.structureSheaf W.obj) ⟶ M) := ⟨fun f g => (h₀ f).trans (h₀ g).symm⟩
  exact ((e.homCongr j).symm.trans
    (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm).subsingleton

end LanglandsStatement

end
