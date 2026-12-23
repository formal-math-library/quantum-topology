/-
The category of bimodules with crossings of a commutative algebra is ribbon equivalent to that of
local modules.
-/
import Canon.Lemmas.FurtherNotions.CommutativeDatum.TwistForm
import Canon.TensorCat.RibbonEquivalence

/-!
# The ribbon category of a commutative datum

For the orbifold datum of a commutative algebra `A` the ribbon category of bimodules with
crossings is that of local modules over `A`.

## Main results

* `FurtherNotions.CommutativeDatum.isRibbonEquivalent`: the ribbon equivalence.
-/

universe w v u

noncomputable section

namespace FurtherNotions.CommutativeDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT TensorCat
  SpecialOrbifoldDatum Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] [IsCommMonObj A] {θ : 𝟭 C ≅ 𝟭 C} {k : Type w}
  [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {hk : ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1} {hθ : IsRibbon θ}
  {hs : IsSymmetricAlgebra A θ ε[A]} {hA : Δ[A] ≫ μ[A] = 𝟙 A}
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [MonoidalCategory (datum A hk hθ hs hA).CrossingObject]
  [BraidedCategory (datum A hk hθ hs hA).CrossingObject]
  [RightRigidCategory (datum A hk hθ hs hA).CrossingObject]
  {θ' : 𝟭 (datum A hk hθ hs hA).CrossingObject ≅ 𝟭 (datum A hk hθ hs hA).CrossingObject}
  {L : (CrossingObject.forget (datum A hk hθ hs hA)).LaxMonoidal}

instance : (localFunctor hk hθ hs hA).Additive where

instance : (localFunctor hk hθ hs hA).Linear k where

/-- **The bimodules with crossings of a commutative algebra are its local modules**, as ribbon
categories. -/
theorem isRibbonEquivalent [RightRigidCategory (LocalMod A)]
    (hL : (datum A hk hθ hs hA).IsCanonicalStructure θ' L) (hθ' : IsRibbon θ')
    (hθA : θ.hom.app A = 𝟙 A) (h : IsRibbon (LocalMod.twistIso (A := A) hθ.1 hθA)) :
    IsRibbonEquivalent k θ' (LocalMod.twistIso (A := A) hθ.1 hθA) := by
  let := laxMonoidal L
  refine ⟨hθ', h, localFunctor hk hθ hs hA, (isLaxLift hL).braided fun X Y => ?_,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩, inferInstance,
    fun X => LocalMod.hom_ext (twist_app hL X hθA)⟩
  exact (hL.braiding X Y).trans (bubbleBraiding_tensorProj hL X Y)

end FurtherNotions.CommutativeDatum
