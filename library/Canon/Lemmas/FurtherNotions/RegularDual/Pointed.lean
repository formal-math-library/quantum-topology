import Canon.HigherFusion.FusionTwo.ModuleUnitor
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.FurtherTheory.FusionTwo.EvaluationTensor
import Canon.Lemmas.FurtherTheory.FusionTwo.MonoidalEquivalenceTrans
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Twist
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Recognition
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DualFusion
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.Biequivalence
import Canon.Lemmas.HigherFusion.FusionTwo.RegularModule
import Canon.Lemmas.FurtherNotions.RegularDual.CyclicTwo
import Canon.Lemmas.FurtherNotions.RegularDual.SimpleGroup

/-!
# The regular dual of graded 2-vector spaces

The module endofunctors of the regular module of a 2-category of twisted graded 2-vector spaces are
again graded 2-vector spaces over the same group, with some twist: evaluation at the unit is an
equivalence that preserves tensor products up to equivalence. Over the group with two elements all
twists are equivalent, so there the regular dual is the 2-category itself.

## Main results

* `FurtherNotions.exists_freeRetraction_regular`: the regular module is free.
* `FurtherNotions.exists_regularDual_equivalence`: the regular dual.
* `FurtherNotions.areMonoidallyEquivalent_regularDual_of_two`: the regular dual over the group with two
  elements.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory

noncomputable section

namespace FurtherNotions

open HigherFusion HigherFusion.ModuleTwoCategory HigherFusion.Reduction

/-- The regular module is a retract of itself, with equivalences as comparisons. -/
theorem exists_freeRetraction_regular (k : Type w) [Field k] {C : Type u₁}
    [Bicategory.{w₁, v₁} C] [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
    (MC : MonoidalBicategory C) : Nonempty (FreeRetraction k (regular MC)) := by
  let r : (ModuleTwoFunctor.id (regular MC)).comp (ModuleTwoFunctor.id (regular MC)) ⟶
      ModuleTwoFunctor.id (regular MC) := ModuleTwoFunctor.leftUnitTransformation _
  obtain ⟨s, -, ⟨ε⟩⟩ : Bicategory.IsEquivalence r :=
    ModuleTwoFunctor.isEquivalence_of_app _ fun c => isEquivalence_id c
  exact ⟨⟨ModuleTwoFunctor.id _, ModuleTwoFunctor.id _, isLinear_id k, isLinear_id k, s, r, ε.inv,
    ε.hom, ε.inv_hom_id⟩⟩

open HigherFusion.GradedTwoVect

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type} [Group G] [Finite G]
  {ω : (Fin 4 → G) → kˣ} (hω : IsNormalizedCocycle ω)

/-- **The regular dual of graded 2-vector spaces consists of graded 2-vector spaces over the same
group.** -/
theorem exists_regularDual_equivalence :
    haveI := (monoidal_isLinear ω hω).toLocallyLinear
    haveI := isLinear_regular k (monoidal_isLinear ω hω)
    ∃ (ω' : (Fin 4 → G) → kˣ) (hω' : IsNormalizedCocycle ω'),
      AreMonoidallyEquivalent k (monoidal ω' hω')
        (LinearModuleEnd.monoidal k (regular (monoidal ω hω))) := by
  have hl := monoidal_isLinear ω hω
  have := hl.toLocallyLinear
  have := isLinear_regular k hl
  have hC := isFiniteSemisimpleTwoCategory k G
  obtain ⟨R⟩ := exists_freeRetraction_regular k (monoidal ω hω)
  have hM := R.isLinear_monoidal hC.isFiniteSemisimple
  have := hM.toLocallyLinear
  let E := LinearModuleEnd.evaluation k (regular (monoidal ω hω))
    (monoidal ω hω).tensorUnit.unit
  have hE : E.IsEquivalence := LinearModuleEnd.evaluation_isEquivalence k
  have := hE.isBiequivalence.2
  have : ∀ a b, (E.mapFunctor a b).Additive := fun a b => ⟨rfl⟩
  have : ∀ a b, (E.mapFunctor a b).Linear k := fun a b => ⟨fun _ _ => rfl⟩
  obtain ⟨X, hS⟩ := exists_isSimpleGroup_of_graded
    (MD := LinearModuleEnd.monoidal k (regular (monoidal ω hω))) hω E
    (LinearModuleEnd.exists_evalUnit_equivalent k)
    (fun F G => equivalent_symm ⟨FurtherTheory.evalMul G.1 _,
      (G.1.isEquivalence_χApp _ _).comp (isEquivalence_map G.1.toPseudofunctor
        (Bicategory.isEquivalence_app (monoidal ω hω).tensorUnit.rightUnitor _))⟩)
    (equivalent_refl _)
  have := fun a b : LinearModuleEnd k (regular (monoidal ω hω)) =>
    (R.isFiniteSemisimple_linearEnd_hom hC.isFiniteSemisimple a b).1.toHasFiniteBiproducts
  obtain ⟨L⟩ := hS.nonempty_coherentLifts hM
  obtain ⟨φ, s, h⟩ := L.exists_unitNormalised
  exact ⟨_, _, (L.twist φ s).homomorphism (fun a b => (h a b).1) (fun a b => (h a b).2.1)
    (fun a b => (h a b).2.2), hS.isLinearBiequivalence_objFunctor⟩

/-- **Graded 2-vector spaces over the group with two elements are their own regular dual.** -/
theorem areMonoidallyEquivalent_regularDual_of_two {ω : (Fin 4 → Multiplicative (ZMod 2)) → kˣ}
    (hω : IsNormalizedCocycle ω) :
    haveI := (monoidal_isLinear ω hω).toLocallyLinear
    haveI := isLinear_regular k (monoidal_isLinear ω hω)
    AreMonoidallyEquivalent k (monoidal ω hω)
      (LinearModuleEnd.monoidal k (regular (monoidal ω hω))) := by
  have := (monoidal_isLinear ω hω).toLocallyLinear
  have := isLinear_regular k (monoidal_isLinear ω hω)
  obtain ⟨ω', hω', h⟩ := exists_regularDual_equivalence hω
  obtain ⟨ψ, hψ, hc⟩ := exists_coboundary_of_two hω hω'
  refine FurtherTheory.areMonoidallyEquivalent_trans ⟨twistHomomorphism ψ hω hω' hψ hc,
    ⟨fun _ _ => ⟨rfl⟩, fun _ _ => ⟨fun _ _ => rfl⟩⟩, Pseudofunctor.IsBiequivalence.isEquivalence _
      ⟨fun c => ⟨c, ⟨Bicategory.Equivalence.id c⟩⟩, fun a b => ?_⟩⟩ h
  exact inferInstanceAs (𝟭 (a ⟶ b)).IsEquivalence

end FurtherNotions
