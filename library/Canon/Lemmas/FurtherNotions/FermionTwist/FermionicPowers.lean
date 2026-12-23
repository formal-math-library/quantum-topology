import Canon.Lemmas.FurtherNotions.FermionTwist.Equivalence.Bijective
import Canon.Lemmas.FurtherNotions.FermionTwist.Equivalence.FieldTheory
import Canon.Lemmas.FurtherNotions.FermionTwist.Equivalence.Laws
import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Homs
import Canon.Lemmas.FurtherNotions.FermionTwist.Powers.Product

/-!
# The powers of the fermionic twist

A fermionic twist that is given on fibres and invertible has powers of all degrees.

## Main definitions

* `FurtherNotions.FlatTwist.fermionicPowers hT F`: the powers of the invertible fermionic twist `T`.
-/

open TopologicalSpace
open scoped Manifold

noncomputable section

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism FermionicPowers

/-- If the twist consists of all linear maps between the algebras, then these are an equivalence. -/
theorem Action.isEquivalence {P T : FlatTwist.{0}} (r : Action P T)
    (h : ∀ {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) s,
      Function.Bijective ((r.act B).app s)) : IsEquivalence r.fieldTheory :=
  fun B U => ⟨(r.act B.toLineBordism).injective_bilinear (h _) U,
    (r.act B.toLineBordism).exists_bilinear_eq (h _)⟩

variable {T : FlatTwist.{0}}

/-- The action of the inverse twist and the twist on the algebras. -/
def action (hT : T.IsInvertible) : Action ((inverse hT).tensor T) T where
  act := T.act
  one_act Y _ := act_one Y
  glue_act g _ := act_glue g
  map_act h := act_map h
  act_union w _ x _ _ b _ _ := act_union w x b

/-- The powers of an invertible fermionic twist. -/
def fermionicPowers (hT : T.IsInvertible) (F : Fermion T.overPoint) : FermionicPowers.{0} where
  twist
    | 0 => constantTwist _ _
    | (n + 1 : ℕ) => ((inverse hT).power n).overPoint
    | .negSucc n => (T.power n).overPoint
  isFermionic := ⟨F⟩
  isPower_neg
    | 0 => isConstant_constantTwist
    | n + 1 => isPower_power T n
  isPower
    | 0 => isConstant_constantTwist
    | n + 1 => isPower_power (inverse hT) n
  exists_isEquivalence := ⟨_, isProduct_tensor (inverse hT) T, (action hT).fieldTheory,
    (action hT).isEquivalence hT.bijective_act⟩

end FurtherNotions.FlatTwist

end
