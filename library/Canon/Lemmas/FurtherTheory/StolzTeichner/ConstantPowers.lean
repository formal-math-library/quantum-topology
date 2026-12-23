import Canon.FurtherTheory.StolzTeichner.FermionicTwist
import Canon.Lemmas.FurtherTheory.StolzTeichner.TwistProduct

/-!
# Powers of the constant twist

The constant twist is a unit for the tensor product of twists.

## Main results

* `FurtherTheory.FermionicPowers.isProduct_constantTwist`: the constant twist is a unit.
* `FurtherTheory.FermionicPowers.isPower_constantTwist`: its powers are constant.
-/

open TopologicalSpace Set
open scoped Manifold

noncomputable section

universe u

namespace FurtherTheory.FermionicPowers

open ModuleSheaf

theorem isConstant_constantTwist : IsConstant (constantTwist.{u} 𝓘(ℝ, Unit) Unit) :=
  ⟨fun {S} _ _ _ => (1 : S.functions ⊤),
    fun {S} _ _ _ => ⟨(map_one (S.functions ⊤).parity).trans (one_smul ℤ (1 : S.functions ⊤)).symm,
      isFreeOn_functionsSheaf S⟩,
    fun {_ _ f} _ _ _ _ _ _ _ => map_one (f.pullback ⊤).toAlgHom,
    fun {S} _ _ _ _ _ _ _ => one_mul (1 : S.functions ⊤),
    fun {S} _ _ _ _ _ _ _ _ _ _ => one_mul (1 : S.functions ⊤)⟩

/-- The constant twist is a unit for the tensor product. -/
theorem isProduct_constantTwist (T : Twist.{u} 𝓘(ℝ, Unit) Unit) :
    IsProduct (constantTwist 𝓘(ℝ, Unit) Unit) T T :=
  let m := constantProduct T
  ⟨m.mul, m.isTensor_mul, m.map_mul, m.glue_mul, m.mul_one, m.union_mul⟩

theorem isPower_constantTwist :
    ∀ n : ℕ, IsPower (constantTwist.{u} 𝓘(ℝ, Unit) Unit) n (constantTwist _ _)
  | 0 => isConstant_constantTwist
  | n + 1 => ⟨constantTwist _ _, isPower_constantTwist n, isProduct_constantTwist _⟩

end FurtherTheory.FermionicPowers

end
