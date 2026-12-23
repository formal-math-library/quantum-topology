/-
All adjoints of finite projective bimodules between separable algebras.
-/
import Canon.CategoryTheory.Bicategory.Adjunctible
import Canon.CobordismGeneral.Algebras.Proofs.SeparableBimodule

/-!
# All adjoints of bimodules between separable algebras

Over a commutative ring `k`, the bimodules between separable algebras for which the two algebras
and the bimodule are finite and projective over `k` form a class closed under left and right
adjoints, so that each of them has all adjoints in the Morita bicategory.

## Main results

* `FurtherTheorems.FrobeniusTheories.hasAllAdjoints_of_isSeparableAlgebra`
-/

universe u

open CategoryTheory Bicategory Morita

namespace FurtherTheorems.FrobeniusTheories

/-- A bimodule between separable algebras has all adjoints in the Morita bicategory when it and the
two algebras are finite and projective over the ground ring. -/
theorem hasAllAdjoints_of_isSeparableAlgebra {k : Type u} [CommRing k] {A B : Alg2.{u} k}
    [Module.Finite k A.carrier] [Module.Projective k A.carrier] [Module.Finite k B.carrier]
    [Module.Projective k B.carrier] (hA : Frobenius.IsSeparableAlgebra k A.carrier)
    (hB : Frobenius.IsSeparableAlgebra k B.carrier) (M : A ⟶ B) [Module.Finite k M.carrier]
    [Module.Projective k M.carrier] : HasAllAdjoints M := by
  let S : Alg2.{u} k → Prop := fun X => Frobenius.IsSeparableAlgebra k X.carrier ∧
    Module.Finite k X.carrier ∧ Module.Projective k X.carrier
  refine ⟨fun X Y N => S X ∧ S Y ∧ Module.Finite k N.carrier ∧ Module.Projective k N.carrier, ?_,
    ⟨hA, inferInstance, inferInstance⟩, ⟨hB, inferInstance, inferInstance⟩, inferInstance,
    inferInstance⟩
  rintro X Y N ⟨hX, hY, _, _⟩
  have ⟨hX', _, _⟩ := hX
  have ⟨hY', _, _⟩ := hY
  obtain ⟨⟨L, hL, l⟩, R, hR, r⟩ :=
    CobordismGeneral.Algebras.exists_adjoints_of_isSeparableAlgebra hX' hY' N
  exact ⟨⟨L, ⟨hY, hX, hL⟩, l⟩, R, ⟨hY, hX, hR⟩, r⟩

end FurtherTheorems.FrobeniusTheories
