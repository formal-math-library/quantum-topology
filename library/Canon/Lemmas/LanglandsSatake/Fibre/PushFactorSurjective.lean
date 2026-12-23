/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.GenericTransfer

/-!
# Classes at the generic fibre lift along classes of the slice

In the setting of a generic fibre, `π γ = ι h` with `π` smooth of relative dimension `D`, `h` of
relative dimension `d` and `n + d = D`, a class `κ` of holonomic modules of the slice through which
every class out of `h^* M` factors gives `γ_* κ` through which every class out of `π^* ι_* M`
factors.

## Main results

* `LanglandsSatake.exists_hom_comp_map_eq`: in derived categories.
* `LanglandsSatake.exists_comp_mapExactFunctor_pushforward_eq`
-/

universe w u t₁ t₂ t₃ t₄ w₂ w₄

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison ClassicalLanglands.SixOperations DerivedCategory
  CategoryTheory.Abelian

noncomputable section

namespace LanglandsSatake

/-- Maps out of `F G o` lift along the images of a map when maps out of `H o` lift along it, for
left adjoints `F` and `H` when the images `G R` map onto those of `Z` under the right adjoint of `F`
by natural split epimorphisms. -/
theorem exists_hom_comp_map_eq {A B C D : Type*} [Category A] [Category B] [Category C]
    [Category D] {H : A ⥤ B} {R : B ⥤ A} (adj : H ⊣ R) {G : A ⥤ C} {F : C ⥤ D} {R' : D ⥤ C}
    (adj' : F ⊣ R') {Z : B ⥤ D} {Q : ObjectProperty B} (τ : Q.ι ⋙ R ⋙ G ⟶ Q.ι ⋙ Z ⋙ R')
    (hτ : ∀ X, IsSplitEpi (τ.app X))
    {X X' : B} (hX : Q X) (hX' : Q X') (κ : X ⟶ X') {o : A}
    (hfull : ∀ a : G.obj o ⟶ G.obj (R.obj X'), ∃ u, G.map u = a)
    (hκ : ∀ v : H.obj o ⟶ X', ∃ z, z ≫ κ = v) (χ : F.obj (G.obj o) ⟶ Z.obj X') :
    ∃ φ, φ ≫ Z.map κ = χ := by
  obtain ⟨⟨σ⟩⟩ := hτ ⟨X', hX'⟩
  obtain ⟨u, hu⟩ := hfull (adj'.homEquiv _ _ χ ≫ σ.section_)
  obtain ⟨z, hz⟩ := hκ ((adj.homEquiv _ _).symm u)
  refine ⟨(adj'.homEquiv _ _).symm (G.map (adj.homEquiv _ _ z) ≫ τ.app ⟨X, hX⟩), ?_⟩
  rw [← adj'.homEquiv_naturality_right_symm, Equiv.symm_apply_eq]
  have h := τ.naturality (X := ⟨X, hX⟩) (Y := ⟨X', hX'⟩) (ObjectProperty.homMk κ)
  dsimp at h
  rw [Category.assoc, ← h, ← Functor.map_comp_assoc, ← adj.homEquiv_naturality_right, hz,
    Equiv.apply_symm_apply, hu, Category.assoc, σ.id]
  exact Category.comp_id _

section Exact

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory.{t₁} A]
  {A' : Type*} [Category A'] [Abelian A'] [HasExt.{w₂} A'] [HasDerivedCategory.{t₂} A']
  {B : Type*} [Category B] [Abelian B] [HasDerivedCategory.{t₃} B]
  {B' : Type*} [Category B'] [Abelian B'] [HasExt.{w₄} B'] [HasDerivedCategory.{t₄} B']
  (H : A ⥤ A') [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (F : B ⥤ B') [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (Z : A' ⥤ B') [Z.Additive] [PreservesFiniteLimits Z] [PreservesFiniteColimits Z]
  {R : DerivedCategory A' ⥤ DerivedCategory A} (adj : H.mapDerivedCategory ⊣ R)
  {R' : DerivedCategory B' ⥤ DerivedCategory B} (adj' : F.mapDerivedCategory ⊣ R')
  {Q : ObjectProperty (DerivedCategory A')} {n m l : ℕ}
  (τ : Q.ι ⋙ R ⋙ G.mapDerivedCategory ⟶
    Q.ι ⋙ Z.mapDerivedCategory ⋙ shiftFunctor _ (n : ℤ) ⋙ R')
  (hτ : ∀ X, IsSplitEpi (τ.app X))

include adj adj' τ hτ in
/-- The same for exact functors, on classes. -/
theorem exists_comp_mapExactFunctor_eq {M : A} {X X' : A'}
    (hX : Q ((singleFunctor A' 0).obj X)) (hX' : Q (((singleFunctor A' 0).obj X')⟦(m : ℤ)⟧))
    (hfull : ∀ a : G.mapDerivedCategory.obj ((singleFunctor A 0).obj M) ⟶
        G.mapDerivedCategory.obj (R.obj (((singleFunctor A' 0).obj X')⟦(m : ℤ)⟧)),
      ∃ u, G.mapDerivedCategory.map u = a)
    (κ : Ext.{w₂} X X' m)
    (hκ : ∀ χ : Ext.{w₂} (H.obj M) X' m, ∃ z, (Ext.mk₀ z).comp κ (zero_add m) = χ)
    (hl : n + m = l) (χ : Ext.{w₄} (F.obj (G.obj M)) (Z.obj X') l) :
    ∃ φ : Ext.{w₄} (F.obj (G.obj M)) (Z.obj X) n, φ.comp (κ.mapExactFunctor Z) hl = χ := by
  let ch := (H.mapDerivedCategorySingleFunctor 0).app M
  let p := mapDerivedPairSingleIso G F M
  let c := fun Y => (Z.mapDerivedCategorySingleFunctor 0).app Y
  let s := (shiftFunctorAdd' (DerivedCategory B') (m : ℤ) (n : ℤ) (l : ℤ) (by omega)).app
      ((singleFunctor _ 0).obj (Z.obj X'))
  let b := (Z.mapDerivedCategory.commShiftIso (m : ℤ)).app ((singleFunctor _ 0).obj X') ≪≫
    (shiftFunctor _ (m : ℤ)).mapIso (c X')
  obtain ⟨φ, hφ⟩ := exists_hom_comp_map_eq adj (G := G.mapDerivedCategory) adj'
    (Z := Z.mapDerivedCategory ⋙ shiftFunctor _ (n : ℤ)) τ hτ hX hX' κ.hom hfull
    (fun v => by
      obtain ⟨χ₀, hχ₀⟩ : ∃ χ₀ : Ext.{w₂} (H.obj M) X' m, χ₀.hom = ch.inv ≫ v :=
        Ext.homEquiv.surjective _
      obtain ⟨z, hz⟩ := hκ χ₀
      refine ⟨ch.hom ≫ (singleFunctor _ 0).map z, ?_⟩
      have h := congrArg Ext.hom hz
      rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, hχ₀] at h
      rw [Category.assoc, h, Iso.hom_inv_id_assoc])
    (p.hom ≫ χ.hom ≫ s.hom ≫ b.inv⟦(n : ℤ)⟧' )
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : Ext.{w₄} (F.obj (G.obj M)) (Z.obj X) n,
      φ₀.hom = p.inv ≫ φ ≫ (c X).hom⟦(n : ℤ)⟧' :=
    Ext.homEquiv.surjective _
  refine ⟨φ₀, Ext.ext ?_⟩
  rw [Ext.comp_hom, hφ₀, Ext.mapExactFunctor_hom]
  simp only [ShiftedHom.comp, ShiftedHom.map, Category.assoc, ← Functor.map_comp_assoc]
  have hb : (c X).hom ≫ (c X).inv ≫ Z.mapDerivedCategory.map κ.hom ≫ b.hom =
      Z.mapDerivedCategory.map κ.hom ≫ b.hom :=
    Iso.hom_inv_id_assoc _ _
  change p.inv ≫ φ ≫ ((c X).hom ≫ (c X).inv ≫ Z.mapDerivedCategory.map κ.hom ≫ b.hom)⟦(n : ℤ)⟧' ≫
    s.inv = χ.hom
  rw [hb, Functor.map_comp, Category.assoc]
  have hφ' : φ ≫ (Z.mapDerivedCategory.map κ.hom)⟦(n : ℤ)⟧' =
      p.hom ≫ χ.hom ≫ s.hom ≫ b.inv⟦(n : ℤ)⟧' := hφ
  rw [reassoc_of% hφ']
  simp [← Functor.map_comp_assoc]

end Exact

attribute [local instance] SheafOfModules.hasExt DerivedCategory.kInjectiveDerivedCommShift

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {S T S₀ T₀ : SmoothVariety k} (π : S ⟶ T) (γ : S₀ ⟶ S) (ι : T₀ ⟶ T) (h : S₀ ⟶ T₀)
  (hcomm : γ ≫ π = h ≫ ι) [IsClosedImmersion (toSchemeHom γ)] [IsClosedImmersion (toSchemeHom ι)]
  [Smooth S.obj.hom] [Smooth T.obj.hom] [Smooth S₀.obj.hom] [Smooth T₀.obj.hom]
  {D d n : ℕ} [SmoothOfRelativeDimension D π.hom.left] [SmoothOfRelativeDimension d h.hom.left]
  (hn : n + d = D)
  [PreservesFiniteLimits (pushforwardDModule γ.hom)]
  [PreservesFiniteColimits (pushforwardDModule γ.hom)]
  [PreservesFiniteLimits (pushforwardDModule ι.hom)]
  [PreservesFiniteColimits (pushforwardDModule ι.hom)]
  [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf S.obj))).IsLeftAdjoint]
  [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf S₀.obj))).IsLeftAdjoint]
  [PreservesFiniteLimits (modulePullback π.hom)] [PreservesFiniteColimits (modulePullback π.hom)]
  [PreservesFiniteLimits (modulePullback h.hom)] [PreservesFiniteColimits (modulePullback h.hom)]

omit [PreservesFiniteLimits (modulePullback π.hom)] [PreservesFiniteColimits (modulePullback π.hom)]
  [PreservesFiniteLimits (modulePullback h.hom)] [PreservesFiniteColimits (modulePullback h.hom)] in
set_option maxHeartbeats 400000 in
include I hcomm hn in
/-- **The direct image of the generic fibre, on holonomic complexes.** -/
theorem exists_pushDerived_splitEpi :
    ∃ τ : (holonomicComplexes S₀.obj).ι ⋙ kInjectiveDerived (transferBimodule h.hom).sheafHom ⋙
        (pushforwardDModule ι.hom).mapDerivedCategory ⟶
      (holonomicComplexes S₀.obj).ι ⋙ (pushforwardDModule γ.hom).mapDerivedCategory ⋙
        shiftFunctor _ (n : ℤ) ⋙ kInjectiveDerived (transferBimodule π.hom).sheafHom,
      ∀ X, IsSplitEpi (τ.app X) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf S.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf S₀.obj)
  have : Smooth π.hom.left := SmoothOfRelativeDimension.smooth D _
  have : Smooth h.hom.left := SmoothOfRelativeDimension.smooth d _
  have eγ := (nonempty_pushDerived_iso P γ).some
  have eι := (nonempty_pushDerived_iso P ι).some
  have epπ := (nonempty_minus_derivedSheafHom_iso_directImage π.hom D).some
  have eph := (nonempty_minus_derivedSheafHom_iso_directImage h.hom d).some
  have c₁ := (I.nonempty_pushComp γ π).some
  have c₂ := (I.nonempty_pushComp h ι).some
  let c := c₁ ≪≫ eqToIso (congrArg P.holPush hcomm) ≪≫ c₂.symm
  exact exists_shifted_comp_map (p₂ := P.holPush π) (p₃ := P.holPush h) (p₁ := P.holPush γ)
    (p₄ := P.holPush ι) (n : ℤ) (-(d : ℤ)) (d : ℤ) (D : ℤ) (by omega) (by omega) eγ eι
    (restrictLiftIso (fun _ h => h.1.2) epπ fun M => P.push π _ M.property)
    (restrictLiftIso (fun _ h => h.1.2) eph fun M => P.push h _ M.property)
    c.inv (fun X => IsSplitEpi.mk' ⟨c.hom.app X, c.hom_inv_id_app X⟩)

set_option maxHeartbeats 400000 in
include I hcomm hn in
/-- **Classes lift along `γ_* κ` when those out of `h^* M` lift along `κ`.** -/
theorem exists_comp_mapExactFunctor_pushforward_eq
    {M : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)} (hM : IsHolonomicDModule M)
    {X X' : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj)} (hX : IsHolonomicDModule X)
    (hX' : IsHolonomicDModule X') {m l : ℕ} (κ : Ext X X' m)
    (hκ : ∀ χ : Ext ((modulePullback h.hom).obj M) X' m,
      ∃ z, (Ext.mk₀ z).comp κ (zero_add m) = χ)
    (hl : n + m = l)
    (χ : Ext ((modulePullback π.hom).obj ((pushforwardDModule ι.hom).obj M))
      ((pushforwardDModule γ.hom).obj X') l) :
    ∃ φ : Ext ((modulePullback π.hom).obj ((pushforwardDModule ι.hom).obj M))
        ((pushforwardDModule γ.hom).obj X) n,
      φ.comp (κ.mapExactFunctor (pushforwardDModule γ.hom)) hl = χ := by
  obtain ⟨τ, hτ⟩ := exists_pushDerived_splitEpi I π γ ι h hcomm hn
  have : Smooth h.hom.left := SmoothOfRelativeDimension.smooth d _
  let Rh := kInjectiveDerived (transferBimodule h.hom).sheafHom
  have hY : holonomicComplexes S₀.obj (((singleFunctor _ 0).obj X')⟦(m : ℤ)⟧) :=
    (holonomicComplexes _).le_shift _ _ (holonomicComplexes_single _ hX')
  obtain ⟨adjι, hι⟩ := I.closedAdj ι ‹_›
  have hfι : (P.holPush ι).Full := adjι.fullyFaithfulLOfIsIsoUnit.full
  obtain ⟨eι⟩ := nonempty_pushDerived_iso P ι
  obtain ⟨eph⟩ := nonempty_minus_derivedSheafHom_iso_directImage h.hom d
  have hR : holonomicComplexes T₀.obj (Rh.obj (((singleFunctor _ 0).obj X')⟦(m : ℤ)⟧)) :=
    (holonomicComplexes _).prop_of_iso ((shiftFunctor _ (-(d : ℤ))).mapIso
        ((restrictLiftIso (fun _ h => h.1.2) eph fun M => P.push h _ M.property).app
          ⟨_, hY⟩).symm
        ≪≫ (shiftFunctorCompIsoId _ (d : ℤ) (-(d : ℤ)) (by omega)).app _)
      ((holonomicComplexes _).le_shift _ _ (P.push h _ hY))
  exact exists_comp_mapExactFunctor_eq (modulePullback h.hom) (pushforwardDModule ι.hom)
    (modulePullback π.hom) (pushforwardDModule γ.hom)
    (R := Rh) RelativeBimodule.derivedSheafTensorAdjunction
    RelativeBimodule.derivedSheafTensorAdjunction τ hτ (holonomicComplexes_single _ hX) hY
    (exists_map_eq_of_restrictIso eι (holonomicComplexes_single _ hM) hR) κ hκ hl χ

end LanglandsSatake

end
