/-
The Chern classes of `U(2)` as elementary symmetric functions.
-/
import Canon.Lemmas.FurtherTheory.FibreIntegration.UnitaryRingIso
import Canon.Lemmas.Khovanov.Equivariant.PointRing
import Canon.Lemmas.Khovanov.Equivariant.ProjectiveLine

/-!
# The Chern classes of `U(2)` are elementary symmetric functions

On `ℂP^1` the plane `ℂ²` is the sum of a line and its orthogonal line.  Their equivariant first
Chern classes `Y` and `X` are exchanged by the involution `L ↦ Lᗮ`, and the Chern classes of the
defining representation are the classes of `BU(2)` that pull back to `X + Y` and `X Y`.

## Main results

* `KhovanovB.injective_map_borelProjection`: the cohomology of `BU(2)` injects.
* `KhovanovB.isUnitaryChernClasses_iff_elementarySymmetric`.
-/

open AlgebraicTopology MulAction
open scoped LinearAlgebra.Projectivization

namespace KhovanovB

/-- The cohomology of `BU(2)` injects into that of `EU(2) ×_{U(2)} ℂP^1`. -/
theorem injective_map_borelProjection (n : ℕ) :
    Function.Injective
      (singularCohomologyB.map ℤ ℤ n (borelProjection (G := Matrix.unitaryGroup (Fin 2) ℂ)
        (ℙ ℂ (Fin 2 → ℂ)))) := by
  intro x y h
  let ι := DirectSum.of fun k =>
    singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k
  have hι : ∀ z, equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) (ι n z) = DirectSum.of (fun k =>
      singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k) n
        (singularCohomologyB.map ℤ ℤ n (borelProjection (ℙ ℂ (Fin 2 → ℂ))) z) := fun z =>
    singularCohomologyRingMap_of ..
  refine DirectSum.of_injective n (congrArg Prod.fst
    ((FurtherTheory.bijective_pullback_add_mul (bijective_evenEval_chern bijective_aeval_detEuler)
      bijective_evenEval_projectiveLine map_borelProjection_chernTwo_eq_cup).1
        (a₁ := (ι n x, 0)) (a₂ := (ι n y, 0)) ?_))
  simp only [hι, h]

/-- **The Chern classes of `U(2)` are the elementary symmetric functions of two lines.**  Classes
`c₁` and `c₂` of `BU(2)` are the Chern classes of the defining representation exactly when they
pull back to `X + Y` and `X Y` on `EU(2) ×_{U(2)} ℂP^1`, where `X` is the first Chern class of the
quotient of `ℂ²` by the tautological line and `Y` is its image under the involution that exchanges
orthogonal lines. -/
theorem isUnitaryChernClasses_iff_elementarySymmetric
    {q : singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
    (hq : IsQuotientChernClass q)
    (c₁ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 2)
    (c₂ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 4) :
    IsUnitaryChernClasses c₁ c₂ ↔
      singularCohomologyB.map ℤ ℤ 2 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) c₁ =
          q + singularCohomologyB.map ℤ ℤ 2 borelFlip q ∧
        singularCohomologyB.map ℤ ℤ 4 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) c₂ =
          cupProductB (LinearMap.mul ℤ ℤ) (singularCohomologyB.map ℤ ℤ 2 borelFlip q) q := by
  obtain rfl := (isQuotientChernClass_iff q).1 hq
  rw [isUnitaryChernClasses_iff, map_borelFlip_quotientEuler, add_sub_cancel,
    ← map_borelProjection_chernTwo_eq_cup, (injective_map_borelProjection 2).eq_iff,
    (injective_map_borelProjection 4).eq_iff]

end KhovanovB
