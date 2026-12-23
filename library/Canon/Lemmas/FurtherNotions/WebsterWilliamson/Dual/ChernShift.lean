import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChernAction
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DoubleClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DoubleShiftComm
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SingleMaps

/-!
# Chern classes of shifted complexes

The Chern class of a shifted torsion complex is the shifted Chern class.

## Main results

* `WebsterWilliamson.QuotientStack.Character.chernAction_shift`: the Chern class of a shifted
  complex.
-/

open CategoryTheory DerivedCategory Limits FurtherNotions.WebsterWilliamson
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {F₁ F₂ F₃ G₁ G₂ G₃ W : A ⥤ A}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [G₁.Additive] [G₂.Additive] [G₃.Additive] [W.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₃]
  [PreservesFiniteColimits F₃] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [PreservesFiniteLimits G₃] [PreservesFiniteColimits G₃] [PreservesFiniteLimits W]
  [PreservesFiniteColimits W] (D : DoubleSequence F₁ F₂ F₃ G₁ G₂ G₃)

theorem doubleClass_shift (u : F₃ ≅ 𝟭 A) (τ : G₁ ⟶ W) (n : ℤ) (N : Plus A)
    [IsIso ((NatTrans.mapDerivedPlus D.γ).app N)]
    [IsIso ((NatTrans.mapDerivedPlus D.γ).app (N⟦n⟧))] :
    doubleClass D u τ (N⟦n⟧) ≫ (doubleShiftComm W n N).hom = (doubleClass D u τ N)⟦n⟧' := by
  have : NatTrans.CommShift (NatIso.mapDerivedPlus u ≪≫ Functor.mapDerivedPlusId A).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift
      (NatTrans.mapDerivedPlus u.hom ≫ (Functor.mapDerivedPlusId A).hom) ℤ)
  have h₁ := NatTrans.shift_app_comm
    (NatIso.mapDerivedPlus u ≪≫ Functor.mapDerivedPlusId A).inv n N
  have h₂ := doubleConnecting_shift D N n
  have h₃ := congrArg (shiftFunctor (Plus A) (2 : ℤ)).map
    (NatTrans.shift_app_comm (NatTrans.mapDerivedPlus τ) n N)
  have h₄ := shiftComm_hom_comp ((NatTrans.mapDerivedPlus τ).app N) (2 : ℤ) n
  rw [Functor.commShiftIso_id_hom_app] at h₁
  rw [Functor.map_comp, Functor.map_comp] at h₃
  have key {T : Plus A ⥤ Plus A} {K K₁ K₂ K₃ V₁ V₂ V₃ V₄ V₅ : Plus A} {j : T.obj K ⟶ V₁}
      {j' : K ⟶ K₁} {p : V₁ ⟶ T.obj K₁} {d : V₁ ⟶ V₂} {d' : K₁ ⟶ K₂} {g : V₂ ⟶ V₃} {q : V₃ ⟶ V₄}
      {r : V₂ ⟶ V₅} {w : V₅ ⟶ V₄} {c : K₂ ⟶ K₃} {s : T.obj K₂ ⟶ V₃} (s' : T.obj K₃ ≅ V₄)
      (h₁ : 𝟙 (T.obj K) ≫ T.map j' = j ≫ p) (h₂ : d ≫ g = p ≫ T.map d' ≫ s)
      (h₃ : g ≫ q = r ≫ w) (h₄ : s ≫ q = T.map c ≫ s'.hom) :
      (j ≫ d ≫ r) ≫ w ≫ s'.inv = T.map (j' ≫ d' ≫ c) := by
    rw [Category.id_comp] at h₁
    rw [Category.assoc, Category.assoc, ← reassoc_of% h₃, reassoc_of% h₂, reassoc_of% h₄,
      ← reassoc_of% h₁, s'.hom_inv_id, Category.comp_id, T.map_comp, T.map_comp]
  exact key (T := shiftFunctor (Plus A) n) (shiftComm _ (2 : ℤ) n) h₁ h₂ h₃ h₄

end

open QuotientStack Charts LineChart

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S : QuotientStack k} (χ : Character S) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] [IsAlgClosed F]
  (J : UnitsResolution.{0, 0} k)

/-- The Chern class of a shifted complex. -/
theorem QuotientStack.Character.chernAction_shift {N : WeilComplex S F ℓ} (hN : IsLevelTorsion ℓ N)
    (n : ℤ) (hn : IsLevelTorsion ℓ (N⟦n⟧)) :
    χ.chernAction ℓ J hn ≫ (doubleShiftComm (unitTwist S F (twistUnit k ℓ 1)) n N).hom =
      (χ.chernAction ℓ J hN)⟦n⟧' := by
  have h₁ : IsIso ((NatTrans.mapDerivedPlus (chernSequence F χ ℓ J).γ).app N) :=
    isIso_torsionRoots J χ hN
  have h₂ : IsIso ((NatTrans.mapDerivedPlus (chernSequence F χ ℓ J).γ).app (N⟦n⟧)) :=
    isIso_torsionRoots J χ hn
  exact doubleClass_shift (chernSequence F χ ℓ J) _ _ n N

end WebsterWilliamson
