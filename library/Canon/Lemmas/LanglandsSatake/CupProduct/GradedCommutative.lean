/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.Resolution
import Canon.Lemmas.LanglandsSatake.CupProduct.UnitClasses
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.DerivedPullback
import Canon.Lemmas.LanglandsSatake.Fibre.FunctionsAction

/-!
# Classes of the functions act on every D-module

On a smooth scheme over a field of characteristic zero every class `c` in `Ext (O, O)` is the value
at `O` of classes `M ⟶ M` which commute with all classes up to the sign of the degrees: the cup
products with `c`. In particular the cup product on `Ext (O, O)` is graded commutative.

## Main results

* `LanglandsSatake.exists_natural_classes_structureModule`: cup products with a class.
* `LanglandsSatake.structureModule_comp_comm`: graded commutativity.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands
  LanglandsStatement SheafOfModules

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule SheafOfModules.hasExt


variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- The modules whose stalks are flat over the local rings. -/
def flatStalks (X : Over (Spec (CommRingCat.of k))) :
    ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)) := fun M =>
  ∀ x, Module.Flat (X.left.presheaf.stalk x) (StalkModule X M x)

omit [CharZero k] [Smooth X.hom] in
/-- A short exact sequence on stalks. -/
theorem exact_stalkLinearMap {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hS : S.ShortExact) (x : X.left) :
    Function.Injective (stalkLinearMap S.f x) ∧
      Function.Exact (stalkLinearMap S.f x) (stalkLinearMap S.g x) ∧
      Function.Surjective (stalkLinearMap S.g x) :=
  have hx := hS.map_of_exact (stalkAb (differentialOperatorSheaf X) x)
  ⟨(AddCommGrpCat.mono_iff_injective _).1 hx.mono_f,
    (ShortComplex.ab_exact_iff_function_exact _).1 hx.exact,
    (AddCommGrpCat.epi_iff_surjective _).1 hx.epi_g⟩

/-- A short exact sequence that ends in a module with flat stalks stays exact under tensor
products. -/
theorem shortExact_map_tensorFunctor_of_flat (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)
    (hflat : flatStalks X S.X₃) : (S.map ((tensorFunctor X).obj M)).ShortExact := by
  refine (shortExact_iff_stalkAb _).2 fun x => ?_
  have := hflat x
  obtain ⟨hinj, hex, hsurj⟩ := exact_stalkLinearMap hS x
  exact shortExact_of_addEquiv (tensorStalkEquiv M S.X₁ x) (tensorStalkEquiv M S.X₂ x)
    (tensorStalkEquiv M S.X₃ x) (f := ((stalkLinearMap S.f x).lTensor _).toAddMonoidHom)
    (g := ((stalkLinearMap S.g x).lTensor _).toAddMonoidHom)
    (tensorStalkEquiv_map_right M S.f x) (tensorStalkEquiv_map_right M S.g x)
    (LinearMap.lTensor_injective_of_exact_of_flat _ hsurj _ hinj hex _)
    (lTensor_exact _ hex hsurj) (LinearMap.lTensor_surjective _ hsurj)

omit [CharZero k] [Smooth X.hom] in
/-- In a short exact sequence whose last two modules have flat stalks so has the first. -/
theorem flatStalks_of_shortExact
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)
    (h₂ : flatStalks X S.X₂) (h₃ : flatStalks X S.X₃) : flatStalks X S.X₁ := fun x => by
  have := h₂ x
  have := h₃ x
  obtain ⟨hinj, hex, hsurj⟩ := exact_stalkLinearMap hS x
  have := Module.Flat.ker_of_surjective _ hsurj
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofInjective _ hinj ≪≫ₗ
    LinearEquiv.ofEq _ _ (LinearMap.exact_iff.1 hex).symm)

/-- Every module is a quotient of one with flat stalks. -/
theorem exists_epi_flatStalks (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ∃ (Q : SheafOfModules.{u} (differentialOperatorSheaf X)) (π : Q ⟶ M),
      Epi π ∧ flatStalks X Q := by
  obtain ⟨Q, π, hπ, hQ⟩ := exists_epi_projective_stalks M
  exact ⟨Q, π, hπ, fun x => have := hQ x; flat_stalk_of_projective Q x⟩

omit [CharZero k] [Smooth X.hom] in
/-- The stalks of the functions are flat. -/
theorem flatStalks_structureModule : flatStalks X (structureModule X) := fun x =>
  Module.Flat.of_linearEquiv (stalkStructureEquiv X x).symm

/-- **Every class of the functions acts on every D-module**: it is the value at `O` of classes
`M ⟶ M` which commute with all classes up to the sign of the degrees. -/
theorem exists_natural_classes_structureModule {q : ℕ}
    (c : Ext (structureModule X) (structureModule X) q) :
    ∃ τ : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), Ext M M q,
      τ (structureModule X) = c ∧ ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
        {n m : ℕ} (x : Ext M N n) (h : n + q = m),
        x.comp (τ N) h = ((-1 : ℤ) ^ (q * n)) • (τ M).comp x ((add_comm q n).trans h) :=
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  exists_natural_classes_unit (tensorFunctor X) (P := flatStalks X)
    (fun N hN => exact_tensorFunctor_flip N hN)
    (fun hS h₃ M => shortExact_map_tensorFunctor_of_flat M hS h₃)
    (fun hS h₂ h₃ => flatStalks_of_shortExact hS h₂ h₃) exists_epi_flatStalks
    tensorFunctorUnit tensorFunctorLeftUnit.hom tensorFunctorLeftUnit_app_structureModule
    flatStalks_structureModule c

/-- **The cup product is graded commutative.** -/
theorem structureModule_comp_comm {p q n : ℕ} (a : Ext (structureModule X) (structureModule X) p)
    (b : Ext (structureModule X) (structureModule X) q) (h : p + q = n) :
    a.comp b h = ((-1 : ℤ) ^ (p * q)) • b.comp a ((add_comm q p).trans h) := by
  obtain ⟨τ, rfl, hτ⟩ := exists_natural_classes_structureModule b
  rw [hτ a h, mul_comm]

end LanglandsSatake

end
