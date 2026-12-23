import Canon.LanglandsStatement.SupportedExt
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.Homology.ExtInterchange
import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Canon.Lemmas.LanglandsSatake.DerivedCategory.ExactBifunctor
import Canon.Lemmas.LanglandsSatake.SupportedOutside
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Stalks
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Classes supported away from a closed subset

A class whose map in the derived category factors through a complex vanishing on an open
restricts to zero on every closed subset inside the open: extension by zero from a closed subset is
exact and receives the identity, and it kills such complexes.

## Main definitions

* `LanglandsSatake.FactorsOutside`: a map factors through a complex vanishing on an open.

## Main results

* `LanglandsSatake.comp_restrictToClosed_eq_zero`
-/

noncomputable section

universe w w' t u

open CategoryTheory Limits Abelian TopologicalSpace Opposite ClassicalLanglands LanglandsStatement
  DerivedCategory

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Extension by zero from a locally closed subset is exact. -/
theorem preservesFiniteLimits_and_colimits_extendByZero {Z : Set X} (hZ : IsLocallyClosed Z) :
    PreservesFiniteLimits (extendByZero (R := R) hZ) ∧
      PreservesFiniteColimits (extendByZero (R := R) hZ) :=
  ((extendByZero (R := R) hZ).exact_tfae.out 0 3).1 fun _ h => shortExact_map_extendByZero hZ h

variable (U : Opens X) [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing U R))]

/-- A map of complexes factors through a complex vanishing on `U`. -/
def FactorsOutside {A B : DerivedCategory (SheafOfModules.{u} R)} (f : A ⟶ B) : Prop :=
  ∃ (N : DerivedCategory (SheafOfModules.{u} R)) (u : A ⟶ N) (v : N ⟶ B),
    supportOutside U R N ∧ u ≫ v = f

variable {U}

/-- A complex vanishing on `U` is killed by extension by zero from a closed subset of `U`. -/
theorem isZero_mapDerivedCategory_extendByZero {Z : Set X} (hZ : IsLocallyClosed Z)
    (hZU : Z ⊆ U) [PreservesFiniteLimits (extendByZero (R := R) hZ)]
    [PreservesFiniteColimits (extendByZero (R := R) hZ)]
    {N : DerivedCategory (SheafOfModules.{u} R)} (hN : supportOutside U R N) :
    IsZero ((extendByZero hZ).mapDerivedCategory.obj N) :=
  isZero_of_isZero_homology fun i =>
    (((extendByZero hZ).mapDerivedHomologyIso i).app N).isZero_iff.2
      (SheafOfModules.isZero_of_stalkAb _ fun x => by
        by_cases hx : x ∈ Z
        · exact (stalkExtendByZeroIso hZ _ hx).isZero_iff.2
            (RelativeBimodule.isZero_stalkAb_homology_of_supportOutside
              (f := TopCat.ofHom ⟨(Subtype.val : ((U : Set X)ᶜ : Set X) → X), continuous_subtype_val⟩)
              (by ext; simp) hN i (by simpa using hZU hx))
        · exact isZero_stalkAb_extendByZero hZ _ hx)

/-- A sheaf of modules with zero stalks on `U`, in degree zero, is a complex vanishing on `U`. -/
theorem supportOutside_single_of_isZero_stalkAb {M : SheafOfModules.{u} R}
    (h : ∀ x ∈ U, IsZero ((SheafOfModules.stalkAb R x).obj M)) :
    supportOutside U R ((singleFunctor _ 0).obj M) := by
  suffices h0 : IsZero ((restrictModules U R).obj M) from
    ((singleFunctor _ 0).map_isZero h0).of_iso
      (((restrictModules U R).mapDerivedCategorySingleFunctor 0).app M)
  refine SheafOfModules.isZero_of_stalkAb _ fun x => ?_
  have := AddCommGrpCat.subsingleton_of_isZero (h x.1 x.2)
  have hsub := (SixOperations.SheafRightQuotient.bijective_restrictStalkHom U M x).1.subsingleton
  exact @AddCommGrpCat.isZero_of_subsingleton _ hsub

/-- A map between modules in degree zero factoring through a complex vanishing on `U` is zero on
the stalks there. -/
theorem stalkAb_map_eq_zero_of_factorsOutside {M N : SheafOfModules.{u} R} (g : M ⟶ N)
    (hg : FactorsOutside U ((singleFunctor _ 0).map g)) {x : X} (hx : x ∈ U) :
    (SheafOfModules.stalkAb R x).map g = 0 := by
  obtain ⟨A, u, v, hA, huv⟩ := hg
  let G := homologyFunctor (SheafOfModules.{u} R) 0 ⋙ SheafOfModules.stalkAb R x
  let e := Functor.isoWhiskerRight (singleFunctorCompHomologyFunctorIso _ 0)
    (SheafOfModules.stalkAb R x)
  have hz : IsZero (G.obj A) := RelativeBimodule.isZero_stalkAb_homology_of_supportOutside
    (f := TopCat.ofHom ⟨(Subtype.val : ((U : Set X)ᶜ : Set X) → X), continuous_subtype_val⟩)
    (by ext; simp) hA 0 (by simpa using hx)
  have h0 : G.map ((singleFunctor _ 0).map g) = 0 := by
    rw [← huv, G.map_comp, hz.eq_of_tgt (G.map u) 0, zero_comp]
  have hn := e.hom.naturality g
  rw [← cancel_epi (e.hom.app M)]
  exact hn.symm.trans ((congrArg (· ≫ e.hom.app N) h0).trans (zero_comp.trans comp_zero.symm))

/-- **Classes supported outside an open restrict to zero inside it.** -/
theorem comp_restrictToClosed_eq_zero {Z : Set X} (hZ : IsClosed Z) (hZU : Z ⊆ U)
    {O M : SheafOfModules.{u} R} {m : ℕ} (a : Ext O M m) (ha : FactorsOutside U a.hom) :
    a.comp (Ext.mk₀ (restrictToClosed M hZ)) (add_zero m) = 0 := by
  let F := extendByZero (R := R) hZ.isLocallyClosed
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero (R := R) hZ.isLocallyClosed
  have := SheafOfModules.isGrothendieckAbelian R
  let η : 𝟭 (SheafOfModules.{u} R) ⟶ F :=
    { app := fun M => restrictToClosed M hZ
      naturality := fun _ _ f => restrictToClosed_naturality f hZ }
  have h := ExtExternal.mapExactFunctor_naturality η a
  rw [mapExactFunctor_id_of_enoughInjectives] at h
  refine h.trans ?_
  suffices h0 : a.mapExactFunctor F = 0 by rw [h0, Ext.comp_zero]
  obtain ⟨N, u, v, hN, huv⟩ := ha
  ext
  rw [Ext.mapExactFunctor_hom, Ext.zero_hom, ← huv, ShiftedHom.map, Functor.map_comp,
    (isZero_mapDerivedCategory_extendByZero hZ.isLocallyClosed hZU hN).eq_of_tgt
      (F.mapDerivedCategory.map u) 0]
  simp

/-- A complex vanishing on an open vanishes on a smaller one. -/
theorem supportOutside_mono {U' : Opens X}
    [HasDerivedCategory.{t} (SheafOfModules.{u} (restrictSheafRing U' R))] (h : U' ≤ U)
    {N : DerivedCategory (SheafOfModules.{u} R)} (hN : supportOutside U R N) :
    supportOutside U' R N :=
  isZero_of_isZero_homology fun i =>
    ((((restrictModules U' R).mapDerivedHomologyIso i).app N)).isZero_iff.2
      (SheafOfModules.isZero_of_stalkAb _ fun x => by
        have := AddCommGrpCat.subsingleton_of_isZero
          (RelativeBimodule.isZero_stalkAb_homology_of_supportOutside
            (f := TopCat.ofHom ⟨(Subtype.val : ((U : Set X)ᶜ : Set X) → X), continuous_subtype_val⟩)
            (by ext; simp) hN i (y := x.1) (by simpa using h x.2))
        have hsub := (SixOperations.SheafRightQuotient.bijective_restrictStalkHom U'
          ((homologyFunctor _ i).obj N) x).1.subsingleton
        exact @AddCommGrpCat.isZero_of_subsingleton _ hsub)

section Calculus

variable {A B C : DerivedCategory (SheafOfModules.{u} R)}

theorem FactorsOutside.comp {f : A ⟶ B} (hf : FactorsOutside U f) (g : B ⟶ C) :
    FactorsOutside U (f ≫ g) := by
  obtain ⟨N, u, v, hN, rfl⟩ := hf
  exact ⟨N, u, v ≫ g, hN, (Category.assoc _ _ _).symm⟩

theorem FactorsOutside.precomp (g : A ⟶ B) {f : B ⟶ C} (hf : FactorsOutside U f) :
    FactorsOutside U (g ≫ f) := by
  obtain ⟨N, u, v, hN, rfl⟩ := hf
  exact ⟨N, g ≫ u, v, hN, Category.assoc _ _ _⟩

theorem FactorsOutside.shift {f : A ⟶ B} (hf : FactorsOutside U f) (j : ℤ) :
    FactorsOutside U ((shiftFunctor _ j).map f) := by
  obtain ⟨N, u, v, hN, rfl⟩ := hf
  have := isTriangulated_supportOutside U R
  exact ⟨N⟦j⟧, (shiftFunctor _ j).map u, (shiftFunctor _ j).map v,
    (supportOutside U R).le_shift j _ hN, ((shiftFunctor _ j).map_comp u v).symm⟩

theorem factorsOutside_zero : FactorsOutside U (0 : A ⟶ B) :=
  ⟨_, 0, 0, (((restrictModules U R).mapDerivedCategory).map_isZero (isZero_zero _)), comp_zero⟩

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts in
theorem FactorsOutside.add {f g : A ⟶ B} (hf : FactorsOutside U f) (hg : FactorsOutside U g) :
    FactorsOutside U (f + g) := by
  obtain ⟨N, u, v, hN, rfl⟩ := hf
  obtain ⟨N', u', v', hN', rfl⟩ := hg
  refine ⟨N ⊞ N', biprod.lift u u', biprod.desc v v', ?_, biprod.lift_desc⟩
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← CategoryTheory.Functor.map_id, ← biprod.total, Functor.map_add, Functor.map_comp,
    Functor.map_comp, hN.eq_of_tgt (((restrictModules U R).mapDerivedCategory).map biprod.fst) 0,
    hN'.eq_of_tgt (((restrictModules U R).mapDerivedCategory).map biprod.snd) 0, zero_comp,
    zero_comp, add_zero]

theorem FactorsOutside.neg {f : A ⟶ B} (hf : FactorsOutside U f) : FactorsOutside U (-f) := by
  obtain ⟨N, u, v, hN, rfl⟩ := hf
  exact ⟨N, u, -v, hN, Preadditive.comp_neg _ _⟩

end Calculus

end LanglandsSatake

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The classes whose maps in the derived category factor through complexes vanishing on `U`. -/
def classesOutside (U : Opens X) (O M : SheafOfModules.{u} R) (m : ℕ) :
    AddSubgroup (Ext O M m) where
  carrier := {a | FactorsOutside U a.hom}
  zero_mem' := by
    change FactorsOutside U (0 : Ext O M m).hom
    rw [Ext.zero_hom]
    exact factorsOutside_zero (R := R) (U := U)
  add_mem' {a b} (ha : FactorsOutside U a.hom) (hb : FactorsOutside U b.hom) := by
    change FactorsOutside U (a + b).hom
    rw [Ext.add_hom]
    exact FactorsOutside.add (R := R) (U := U) ha hb
  neg_mem' {a} (ha : FactorsOutside U a.hom) := by
    change FactorsOutside U (-a).hom
    rw [Ext.neg_hom]
    exact FactorsOutside.neg (R := R) (U := U) ha

/-- Classes outside an open are outside every smaller one. -/
theorem classesOutside_mono {U U' : Opens X} (h : U' ≤ U) (O M : SheafOfModules.{u} R) (m : ℕ) :
    classesOutside U O M m ≤ classesOutside U' O M m := by
  rintro a ⟨N, p, q, hN, hpq⟩
  exact ⟨N, p, q, supportOutside_mono h hN, hpq⟩

end LanglandsSatake
