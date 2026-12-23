/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.PairSliceFacts
import Canon.Lemmas.LanglandsSatake.Fibre.ProductFactorFibre

/-!
# The squares of the multiplication of a family with the slices of windows

At a point of the parameters the multiplication of a family, read in the graphs of level zero,
gives a map `windowMultAt` of the pair of windows; the multiplication commutes with it through
the retractions and through the slices, and carries the functions of the parameters to those of
the source. Where the root is the origin this map is the composition of graphs and its parts are
those of the multiplication.

## Main definitions

* `LanglandsSatake.windowMultAt`: the multiplication at a point, in the graphs of level zero.

## Main results

* `LanglandsSatake.familyMult_inverseLattice`: the square with the retractions.
* `LanglandsSatake.pairSlice_familyMult_at`: the square with the slices.
* `LanglandsSatake.preimage_codimensionLocus_familyMult_graphComp`: the parts at the origin.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R : Type u} [CommRing R] [Algebra k R] (b c : ℕ) (s : R) (φ : R →ₐ[k] k)

/-- The multiplication at a point, read in the graphs of level zero. -/
abbrev windowMultAt : graphAmbient ρ b c ⨯ graphAmbient ρ 0 b ⟶ graphAmbient ρ 0 c :=
  pairSlice ρ b c φ ≫ familyMult ρ b c s ≫ prod.fst ≫ inverseLattice ρ c

/-- **The square with the retractions**: the multiplication in the graphs of level zero is the
retraction followed by its value at the point. -/
theorem familyMult_inverseLattice :
    familyMult ρ b c s ≫ prod.fst ≫ inverseLattice ρ c =
      prod.map (sliceRetraction (familyShiftIso ρ b c s) φ) (𝟙 _) ≫ windowMultAt ρ b c s φ := by
  have h := congrArg (· ≫ inverseLattice ρ c) (familyMult_sliceRetraction ρ b c s φ)
  simpa only [windowMultAt, pairSlice, Category.assoc] using h.symm

/-- **Where the root is the origin** the value is the composition of graphs. -/
theorem windowMultAt_eq_graphComp (h0 : φ s = 0) :
    windowMultAt ρ b c s φ = graphComp ρ 0 b c := by
  have := isIso_graphLattice_zero ρ c
  have h := congrArg (· ≫ inverseLattice ρ c) (rationalSlice_familyMult ρ b c s φ h0)
  simp only [Category.assoc] at h
  rw [windowMultAt, pairSlice, h, inverseLattice, IsIso.hom_inv_id, Category.comp_id]

/-- The multiplication is over the parameters. -/
theorem familyMult_snd :
    familyMult ρ b c s ≫ prod.snd =
      (prod.fst : (graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b ⟶ _) ≫ prod.snd :=
  prod.lift_snd _ _

/-- **The functions of the parameters along the multiplication** are those of the source. -/
theorem familyMult_appTop_parameterFunction (r : R) :
    (familyMult ρ b c s).left.appTop (parameterFunction (ρ.latticeAmbient c k) r) =
      pairParameter ρ b c r := by
  rw [pairParameter, parameterFunction, parameterFunction, ← CommRingCat.comp_apply,
    ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← Over.comp_left, ← Over.comp_left,
    familyMult_snd]

/-- **The square with the slices** at any point. -/
theorem pairSlice_familyMult_at :
    pairSlice ρ b c φ ≫ familyMult ρ b c s =
      windowMultAt ρ b c s φ ≫ graphLattice ρ 0 c ≫ rationalSlice φ _ := by
  have := isIso_graphLattice_zero ρ c
  refine Limits.prod.hom_ext ?_ ?_
  · simp only [windowMultAt, inverseLattice, Category.assoc, rationalSlice, prod.lift_fst,
      IsIso.inv_hom_id_assoc, Category.comp_id]
  · simp only [Category.assoc, familyMult_snd, rationalSlice, prod.lift_snd]
    rw [pairSlice, prod.map_fst_assoc, rationalSlice, prod.lift_snd]
    simp only [← Category.assoc, comp_toBaseOver]

/-- The square with the slices where the root is the origin. -/
theorem pairSlice_familyMult_origin (h0 : φ s = 0) :
    pairSlice ρ b c φ ≫ familyMult ρ b c s =
      graphComp ρ 0 b c ≫ graphLattice ρ 0 c ≫ rationalSlice φ _ := by
  rw [pairSlice_familyMult_at, windowMultAt_eq_graphComp ρ b c s φ h0]

variable [Smooth ((graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b).hom]
  [Smooth (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b).hom] [Smooth (ρ.latticeAmbient c k).hom]
  [Smooth (graphAmbient ρ 0 c).hom] [Smooth (ρ.latticeAmbient c k ⨯ baseOver k R).hom]

/-- **The parts of the composition of graphs are those of the multiplication of the family.** -/
theorem preimage_codimensionLocus_familyMult_graphComp
    (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom) (h0 : φ s = 0) (δ n : ℕ) :
    (pairSlice ρ b c φ).left ⁻¹ᵁ codimensionLocus (familyMult ρ b c s) δ n =
      codimensionLocus (graphComp ρ 0 b c) δ n :=
  (preimage_codimensionLocus_familyMult ρ b c s φ hd h0 δ n).trans
    (codimensionLocus_graphComp_lattice ρ b c δ n)

end LanglandsSatake

end
