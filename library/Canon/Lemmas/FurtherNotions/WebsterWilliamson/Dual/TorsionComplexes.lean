import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.GroupTensor
import Canon.StatementNotions.WebsterWilliamson.Charts.Site

/-!
# Torsion complexes on a quotient stack

The tensor product with a presheaf of groups without `ℓ`-torsion is exact. A complex of sheaves of
`ℓ`-adic modules is killed by `ℓ ^ m` on the charts of level `m`, if the tensor product with the map
from the multiples of `ℓ ^ m` to the integers is zero on it.

## Main definitions

* `WebsterWilliamson.IsTorsionFree ℓ M`: the presheaves of groups without `ℓ`-torsion.
* `WebsterWilliamson.levelIdeal F S ℓ`: the multiples of `ℓ ^ m` on the charts of level `m`.
* `WebsterWilliamson.IsLevelTorsion ℓ N`: the torsion complexes.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts

/-- The natural number `ℓ` is not a zero divisor on the sections. -/
class IsTorsionFree (ℓ : ℕ) {C : Type 1} [Category.{0} C] (M : Cᵒᵖ ⥤ ModuleCat.{0} ℤ) : Prop where
  injective_nsmul (X : Cᵒᵖ) : Function.Injective fun x : M.obj X ↦ ℓ • x

section Group

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  (J : GrothendieckTopology C) (ℓ : ℕ) [Fact ℓ.Prime] (M : Cᵒᵖ ⥤ ModuleCat.{0} ℤ)

instance (s : D ⥤ C) [h : IsTorsionFree ℓ M] : IsTorsionFree ℓ (s.op ⋙ M) :=
  ⟨fun X ↦ h.injective_nsmul (.op (s.obj X.unop))⟩

instance : IsTorsionFree ℓ ((Functor.const Cᵒᵖ).obj (ModuleCat.of ℤ ℤ)) :=
  ⟨fun _ ↦ smul_right_injective ℤ (Fact.out : ℓ.Prime).ne_zero⟩

instance : ((groupTensor J ℓ).obj M).Additive :=
  inferInstanceAs ((sheafTensor J ℤ_[ℓ]).obj _).Additive

instance : PreservesFiniteColimits ((groupTensor J ℓ).obj M) :=
  inferInstanceAs (PreservesFiniteColimits ((sheafTensor J ℤ_[ℓ]).obj _))

instance [h : IsTorsionFree ℓ M] : PreservesFiniteLimits ((groupTensor J ℓ).obj M) := by
  have (X : Cᵒᵖ) : Module.Flat ℤ_[ℓ] ((M ⋙
    ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[ℓ])).obj X) :=
    flat_extendScalars ℓ (h.injective_nsmul X)
  exact inferInstanceAs (PreservesFiniteLimits ((sheafTensor J ℤ_[ℓ]).obj (M ⋙
    ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[ℓ]))))

variable [HasDerivedCategory (Sheaf J (ModuleCat.{0} ℤ_[ℓ]))]

/-- A map to the integers kills a complex, if the tensor product with it is zero. -/
def IsKilled {I : Cᵒᵖ ⥤ ModuleCat.{0} ℤ} [IsTorsionFree ℓ I]
    (σ : I ⟶ (Functor.const _).obj (.of ℤ ℤ))
    (N : DerivedCategory.Plus (Sheaf J (ModuleCat.{0} ℤ_[ℓ]))) : Prop :=
  (NatTrans.mapDerivedPlus ((groupTensor J ℓ).map σ)).app N = 0

end Group

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S : QuotientStack k} (ℓ : ℕ) [Fact ℓ.Prime]

variable (S F) in
/-- The multiples of `ℓ ^ m` on charts of level `m`. -/
def levelIdeal : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} ℤ where
  obj p := .of ℤ (Ideal.span {(ℓ : ℤ) ^ p.unop.level})
  map f := ModuleCat.ofHom (Submodule.inclusion
    (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ f.unop.level_le)))

variable (S F) in
/-- The multiples of `ℓ ^ m` as integers. -/
def levelIdealι : levelIdeal F S ℓ ⟶ (Functor.const _).obj (.of ℤ ℤ) where
  app _ := ModuleCat.ofHom (Submodule.subtype _)

instance : IsTorsionFree ℓ (levelIdeal F S ℓ) :=
  ⟨fun _ _ _ h ↦ Subtype.ext (smul_right_injective ℤ (Fact.out : ℓ.Prime).ne_zero
    (congrArg Subtype.val h))⟩

/-- A complex of sheaves of `ℓ`-adic modules that `ℓ ^ m` kills on charts of level `m`. -/
abbrev IsLevelTorsion (N : WeilComplex S F ℓ) : Prop :=
  IsKilled (etaleTopology S F) ℓ (levelIdealι F S ℓ) N

end WebsterWilliamson
