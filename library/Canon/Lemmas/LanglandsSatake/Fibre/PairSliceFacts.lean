/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.LatticeLevelZero
import Canon.Lemmas.LanglandsSatake.Convolution.ProductDimension
import Canon.Lemmas.LanglandsSatake.Convolution.ProductParts
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyJointFactor
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyRetraction
import Canon.Lemmas.LanglandsSatake.Fibre.SliceImageIso

/-!
# The slice of the source of the multiplication of a family

The source of the multiplication of the family is a window times the parameters times a lower
window. The retraction of the translation on the first factor makes it the pair of windows times
the parameters, in a way that carries the slice at a point to the slice. So its slice image is
exact, on holonomic modules it is the direct image from the slice and is bijective on their
classes, and the parts of the composition of graphs are those of the multiplication.

## Main results

* `LanglandsSatake.exists_pairSliceIso`
* `LanglandsSatake.exact_sliceImage_pairSlice`
* `LanglandsSatake.nonempty_sliceImage_pairSlice_iso_pushforward`
* `LanglandsSatake.bijective_mapExactFunctor_sliceImage_pairSlice`
* `LanglandsSatake.preimage_codimensionLocus_familyMult`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

attribute [local simp] prod.lift_fst prod.lift_snd prod.lift_fst_assoc prod.lift_snd_assoc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R : Type u} [CommRing R] [Algebra k R] (b c : ℕ) (s : R) (φ : R →ₐ[k] k)

/-- The retraction of the source of the multiplication onto its slice. -/
abbrev pairRetraction :
    (graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b ⟶
      graphAmbient ρ b c ⨯ graphAmbient ρ 0 b :=
  prod.map (sliceRetraction (familyShiftIso ρ b c s) φ) (𝟙 _)

/-- The slice in the source of the multiplication. -/
abbrev pairSlice :
    graphAmbient ρ b c ⨯ graphAmbient ρ 0 b ⟶
      (graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b :=
  prod.map (rationalSlice φ _) (𝟙 _)

/-- A function of the parameters on the source of the multiplication. -/
abbrev pairParameter (r : R) :
    Γ(((graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b).left, ⊤) :=
  (prod.fst : (graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b ⟶ _).left.appTop
    (parameterFunction (graphAmbient ρ b c) r)

/-- **The source is the pair of windows times the parameters**, the retraction being the
projection and the slice the slice. -/
theorem exists_pairSliceIso :
    ∃ U : (graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b ≅
        (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b) ⨯ baseOver k R,
      U.hom ≫ prod.fst = pairRetraction ρ b c s φ ∧
        (∀ r, U.hom.left.appTop (parameterFunction _ r) = pairParameter ρ b c r) ∧
        pairSlice ρ b c φ ≫ U.hom = rationalSlice φ _ := by
  obtain ⟨E, h₁, h₂⟩ := exists_iso_sliceRetraction (familyShiftIso ρ b c s) φ
    (familyShiftIso_snd ρ b c s)
  let σ : (graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b ≅
      (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b) ⨯ baseOver k R :=
    { hom := prod.lift
        (prod.lift (prod.fst ≫ (prod.fst : graphAmbient ρ b c ⨯ baseOver k R ⟶ _))
          (prod.snd : (graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b ⟶ _))
        (prod.fst ≫ prod.snd)
      inv := prod.lift
        (prod.lift (prod.fst ≫ (prod.fst : graphAmbient ρ b c ⨯ graphAmbient ρ 0 b ⟶ _))
          (prod.snd : (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b) ⨯ baseOver k R ⟶ _))
        (prod.fst ≫ prod.snd)
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  let U := prod.mapIso E (Iso.refl (graphAmbient ρ 0 b)) ≪≫ σ
  have hfst : U.hom ≫ prod.fst = pairRetraction ρ b c s φ := by
    refine Limits.prod.hom_ext ?_ ?_
    · simp [U, σ, h₁]
    · simp [U, σ]
  have hsnd : U.hom ≫ prod.snd = prod.fst ≫ prod.snd := by
    simp [U, σ, h₂]
  refine ⟨U, hfst, fun r => ?_, Limits.prod.hom_ext ?_ ?_⟩
  · have h : ∀ z, U.hom.left.appTop
        ((prod.snd : (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b) ⨯ baseOver k R ⟶ _).left.appTop z) =
      (prod.fst : (graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b ⟶ _).left.appTop
        ((prod.snd : graphAmbient ρ b c ⨯ baseOver k R ⟶ _).left.appTop z) := fun z => by
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        ← Scheme.Hom.comp_appTop, ← Over.comp_left, ← Over.comp_left, hsnd]
    exact h _
  · rw [Category.assoc, hfst, pairRetraction, pairSlice, prod.map_map,
      rationalSlice_sliceRetraction _ φ (familyShiftIso_snd ρ b c s), Category.id_comp,
      prod.map_id_id, rationalSlice, prod.lift_fst]
  · rw [Category.assoc, hsnd, pairSlice, prod.map_fst_assoc, rationalSlice, prod.lift_snd,
      ← Category.assoc, comp_toBaseOver, rationalSlice, prod.lift_snd]

/-- The slice in the source is a closed immersion. -/
theorem isClosedImmersion_pairSlice : IsClosedImmersion (pairSlice ρ b c φ).left := by
  obtain ⟨U, -, -, hU⟩ := exists_pairSliceIso ρ b c (0 : R) φ
  rw [(Iso.eq_comp_inv U).2 hU, Over.comp_left]
  have : IsIso U.inv.left := inferInstanceAs (IsIso ((Over.forget _).map U.inv))
  have := isClosedImmersion_rationalSlice φ (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b)
  infer_instance

/-- The source of the multiplication is quasi-compact. -/
theorem compactSpace_pairSource [Algebra.Smooth k R] :
    CompactSpace ((graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b).left := by
  have : QuasiCompact ((graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b).hom :=
    (prodVariety (prodVariety (graphVariety ρ b c) (parameterVariety k R))
      (graphVariety ρ 0 b)).property.2.2
  exact compactSpace_of_quasiCompact _

section Parts

variable [Algebra.Smooth k R] (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)
  (hs0 : φ s = 0)

omit [Algebra.Smooth k R] in
include hd in
/-- A slice raises the dimension by one. -/
theorem mem_dimensionLocus_rationalSlice {X : Over (Spec (CommRingCat.of k))} {m : ℕ} {x : X.left}
    (hx : x ∈ dimensionLocus X m) :
    (rationalSlice φ X).left x ∈ dimensionLocus (X ⨯ baseOver k R) (m + 1) := by
  refine mem_dimensionLocus_prod ?_
    ((dimensionLocus_eq_top_of_smoothOfRelativeDimension 1).ge trivial)
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, rationalSlice, prod.lift_fst]
  exact hx

omit [Algebra.Smooth k R] in
include hs0 in
/-- The square of the slices with the multiplication. -/
theorem pairSlice_familyMult :
    pairSlice ρ b c φ ≫ familyMult ρ b c s =
      (graphComp ρ 0 b c ≫ graphLattice ρ 0 c) ≫ rationalSlice φ _ := by
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, rationalSlice_familyMult ρ b c s φ hs0, Category.assoc, rationalSlice,
      prod.lift_fst, Category.comp_id]
  · rw [Category.assoc, familyMult, prod.lift_snd, pairSlice, prod.map_fst_assoc, rationalSlice,
      prod.lift_snd, ← Category.assoc, comp_toBaseOver, Category.assoc, rationalSlice,
      prod.lift_snd, ← Category.assoc, comp_toBaseOver]

variable [CharZero k] [Smooth ((graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b).hom]
  [Smooth (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b).hom] [Smooth (ρ.latticeAmbient c k).hom]
  [Smooth (ρ.latticeAmbient c k ⨯ baseOver k R).hom]

omit [Algebra.Smooth k R] [CharZero k] in
include hd hs0 in
/-- **The parts of the composition of graphs are those of the multiplication of the family.** -/
theorem preimage_codimensionLocus_familyMult (δ n : ℕ) :
    (pairSlice ρ b c φ).left ⁻¹ᵁ codimensionLocus (familyMult ρ b c s) δ n =
      codimensionLocus (graphComp ρ 0 b c ≫ graphLattice ρ 0 c) δ n := by
  refine preimage_codimensionLocus_of_square _ _ _ (rationalSlice φ _)
    (pairSlice_familyMult ρ b c s φ hs0) 1 (fun m x hx => ?_)
    (fun m y hy => mem_dimensionLocus_rationalSlice φ hd hy) δ n
  obtain ⟨U, -, -, hU⟩ := exists_pairSliceIso ρ b c s φ
  refine mem_dimensionLocus_of_isIso U.hom ?_
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hU]
  exact mem_dimensionLocus_rationalSlice φ hd hx

omit [Smooth ((graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b).hom]
  [Smooth (ρ.latticeAmbient c k ⨯ baseOver k R).hom] [Algebra.Smooth k R] [CharZero k] in
/-- At level zero the lattices of graphs do not change the parts. -/
theorem codimensionLocus_graphComp_lattice [Smooth (graphAmbient ρ 0 c).hom] (δ n : ℕ) :
    codimensionLocus (graphComp ρ 0 b c ≫ graphLattice ρ 0 c) δ n =
      codimensionLocus (graphComp ρ 0 b c) δ n := by
  have h := preimage_codimensionLocus_of_square (graphComp ρ 0 b c ≫ graphLattice ρ 0 c)
    (graphComp ρ 0 b c) (𝟙 _) (graphLattice ρ 0 c) (Category.id_comp _) 0 (fun m x hx => hx)
    (fun m y hy => ?_) δ n
  · simpa using h
  · have := isIso_graphLattice_zero ρ c
    refine mem_dimensionLocus_of_isIso (inv (graphLattice ρ 0 c)) ?_
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, IsIso.hom_inv_id]
    exact hy

end Parts

variable [CharZero k] [Algebra.Smooth k R]
  [Smooth ((graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b).hom]
  [Smooth (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b).hom]
  [Smooth ((graphAmbient ρ b c ⨯ graphAmbient ρ 0 b) ⨯ baseOver k R).hom] {r : R}

/-- **Its slice image is exact and linear.** -/
theorem exact_sliceImage_pairSlice :
    PreservesFiniteLimits (sliceImage (pairRetraction ρ b c s φ) (pairParameter ρ b c r)) ∧
      PreservesFiniteColimits (sliceImage (pairRetraction ρ b c s φ) (pairParameter ρ b c r)) ∧
      (sliceImage (pairRetraction ρ b c s φ) (pairParameter ρ b c r)).Additive ∧
      (sliceImage (pairRetraction ρ b c s φ) (pairParameter ρ b c r)).Linear k := by
  obtain ⟨U, hp, hs, -⟩ := exists_pairSliceIso ρ b c s φ
  have : Smooth (prodVariety (graphVariety ρ b c) (graphVariety ρ 0 b)).obj.hom :=
    inferInstanceAs (Smooth (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b).hom)
  have : Smooth ((prodVariety (graphVariety ρ b c) (graphVariety ρ 0 b)).obj ⨯ baseOver k R).hom :=
    inferInstanceAs (Smooth ((graphAmbient ρ b c ⨯ graphAmbient ρ 0 b) ⨯ baseOver k R).hom)
  exact exact_sliceImage_iso (prodVariety (graphVariety ρ b c) (graphVariety ρ 0 b)) U hp (hs r)

variable [IsAlgClosed k]
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  (h0 : φ r = 0) (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ)
  (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)

include I h0 huniq hd in
/-- **On holonomic modules its slice image is the direct image from the slice.** -/
theorem nonempty_sliceImage_pairSlice_iso_pushforward
    {M : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b))}
    (hM : IsHolonomicDModule M) :
    Nonempty ((sliceImage (pairRetraction ρ b c s φ) (pairParameter ρ b c r)).obj M ≅
      (pushforwardDModule (pairSlice ρ b c φ)).obj M) := by
  obtain ⟨U, hp, hs, hU⟩ := exists_pairSliceIso ρ b c s φ
  have : Smooth (prodVariety (graphVariety ρ b c) (graphVariety ρ 0 b)).obj.hom :=
    inferInstanceAs (Smooth (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b).hom)
  have : Smooth ((prodVariety (graphVariety ρ b c) (graphVariety ρ 0 b)).obj ⨯ baseOver k R).hom :=
    inferInstanceAs (Smooth ((graphAmbient ρ b c ⨯ graphAmbient ρ 0 b) ⨯ baseOver k R).hom)
  have : @IsClosedImmersion (prodVariety (graphVariety ρ b c) (graphVariety ρ 0 b)).obj.left _
      (pairSlice ρ b c φ).left := isClosedImmersion_pairSlice ρ b c φ
  exact nonempty_sliceImage_iso_pushforward_of_iso
    (prodVariety (graphVariety ρ b c) (graphVariety ρ 0 b)) U hp (hs r) I φ h0 huniq hd _ hU hM

variable [(sliceImage (pairRetraction ρ b c s φ) (pairParameter ρ b c r)).Additive]
  [PreservesFiniteLimits (sliceImage (pairRetraction ρ b c s φ) (pairParameter ρ b c r))]
  [PreservesFiniteColimits (sliceImage (pairRetraction ρ b c s φ) (pairParameter ρ b c r))]
  [EnoughInjectives
    (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b)))]

include I h0 huniq hd in
/-- **Its slice image is bijective on classes of holonomic modules.** -/
theorem bijective_mapExactFunctor_sliceImage_pairSlice
    {M N : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b))}
    (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N) (n : ℕ) :
    Function.Bijective fun x : Ext M N n =>
      x.mapExactFunctor (sliceImage (pairRetraction ρ b c s φ) (pairParameter ρ b c r)) := by
  obtain ⟨U, hp, hs, -⟩ := exists_pairSliceIso ρ b c s φ
  have : Smooth (prodVariety (graphVariety ρ b c) (graphVariety ρ 0 b)).obj.hom :=
    inferInstanceAs (Smooth (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b).hom)
  have : Smooth ((prodVariety (graphVariety ρ b c) (graphVariety ρ 0 b)).obj ⨯ baseOver k R).hom :=
    inferInstanceAs (Smooth ((graphAmbient ρ b c ⨯ graphAmbient ρ 0 b) ⨯ baseOver k R).hom)
  let F := sliceImage (X := (prodVariety (graphVariety ρ b c) (graphVariety ρ 0 b)).obj)
    (pairRetraction ρ b c s φ) (pairParameter ρ b c r)
  have : F.Additive :=
    ‹(sliceImage (pairRetraction ρ b c s φ) (pairParameter ρ b c r)).Additive›
  have : PreservesFiniteLimits F :=
    ‹PreservesFiniteLimits (sliceImage (pairRetraction ρ b c s φ) (pairParameter ρ b c r))›
  have : PreservesFiniteColimits F :=
    ‹PreservesFiniteColimits (sliceImage (pairRetraction ρ b c s φ) (pairParameter ρ b c r))›
  have : EnoughInjectives (SheafOfModules.{u}
      (differentialOperatorSheaf (prodVariety (graphVariety ρ b c) (graphVariety ρ 0 b)).obj)) :=
    ‹EnoughInjectives
      (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b)))›
  exact bijective_mapExactFunctor_sliceImage_iso
    (prodVariety (graphVariety ρ b c) (graphVariety ρ 0 b)) U hp (hs r) I φ h0 huniq hd hM hN n

end LanglandsSatake

end
