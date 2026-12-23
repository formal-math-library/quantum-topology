/-
The delooping of the representations of a finite group with the signed flip.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.HigherFusion.FusionTwo.Supergroup
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingSwap
import Mathlib.Analysis.Complex.Basic

/-!
# The delooping of super representations

The endomorphisms of the unit of the delooping of `Rep(G, ε)` form `Rep(G, ε)`, the interchange
being the signed flip.

## Main results

* `HigherFusion.DeloopingRep.exists_repEquivalence`: that equivalence.
-/

open CategoryTheory Bicategory MonoidalCategory

namespace HigherFusion.DeloopingRep

variable (S : FiniteSupergroup.{0})

/-- `ε` is central. -/
theorem fact_parity_mem : Fact (S.parity ∈ Subgroup.center S.carrier) := ⟨S.parity_mem_center⟩

/-- `ε` squares to `1`. -/
theorem fact_parity_sq : Fact (S.parity ^ 2 = 1) := ⟨(pow_two _).trans S.parity_mul_self⟩

attribute [local instance] fact_parity_mem fact_parity_sq MonoidalSingleObj.preadditiveHom
  MonoidalSingleObj.linearHom

/-- The endomorphisms of the unit of the delooping of `Rep(G, ε)` form `Rep(G, ε)`. -/
theorem exists_repEquivalence :
    letI MB := interchangeDelooping (FDRep.Super ℂ S.carrier S.parity)
    ∃ θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit,
      letI : Preadditive (EndMonoidal MB.tensorUnit.unit) :=
        inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
      letI : Linear ℂ (EndMonoidal MB.tensorUnit.unit) :=
        inferInstanceAs (Linear ℂ (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
      ∃ (e : EndMonoidal MB.tensorUnit.unit ≌ FDRep ℂ S.carrier) (_ : e.functor.Monoidal),
        e.functor.Linear ℂ ∧ ∀ X Y : EndMonoidal MB.tensorUnit.unit,
          Functor.LaxMonoidal.μ e.functor X Y ≫
              e.functor.map (MB.tensorUnit.endSwap θ X Y).hom =
            FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj X) (e.functor.obj Y) ≫
              Functor.LaxMonoidal.μ e.functor Y X := by
  have ha : ∀ X Y Z : FDRep ℂ S.carrier, 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _ := by simp
  have hl : ∀ X : FDRep ℂ S.carrier, (λ_ X).hom = 𝟙 (𝟙_ _) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom := by simp
  have hr : ∀ X : FDRep ℂ S.carrier, (ρ_ X).hom = X ◁ 𝟙 (𝟙_ _) ≫ 𝟙 _ ≫ (ρ_ X).hom := by simp
  refine ⟨deloopTheta (B := FDRep.Super ℂ S.carrier S.parity),
    DeloopingPoints.baseEquiv (B := FDRep.Super ℂ S.carrier S.parity), ?_⟩
  refine ⟨Functor.CoreMonoidal.toMonoidal ?core, { map_smul := fun _ _ => rfl }, ?_⟩
  case core =>
    exact
      { εIso := Iso.refl _
        μIso := fun _ _ => Iso.refl _
        μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
        μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
        associativity := fun X Y Z => ha X Y Z
        left_unitality := fun X => hl X
        right_unitality := fun X => hr X }
  intro X Y
  erw [endSwap_deloop]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end HigherFusion.DeloopingRep
