import Canon.DrinfeldCategory.Braiding
import Canon.DrinfeldCategory.Constraint
import Canon.Hadic.ModuleCategory
import Canon.Hadic.TensorSquare
import Canon.Lemmas.FormalHom.Intertwiner

/-!
# The actions of `U(g)[[ℏ]]` and of its tensor square on topologically free modules

An algebra map from `A` to the series over `B` extends to the series over `A`.  In this way the
enveloping algebra of a Lie algebra `g` with its series acts on the topologically free modules of
`g`.  The completed tensor square of `U(g)[[ℏ]]` acts on a tensor product of two of them through the
series over the tensor square of `U(g)`.

## Main definitions and results

* `Published2.DrinfeldCategory.extendSeries θ`: the extension of an algebra map.
* `Published2.DrinfeldCategory.tensorLift_completedTensorMap`: the two actions agree.
-/

universe u

open PowerSeries
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace Published2.DrinfeldCategory

section Extend

variable {k : Type*} [CommRing k] {A A' B B' : Type*} [Ring A] [Algebra k A] [Ring A']
  [Algebra k A'] [Ring B] [Algebra k B] [Ring B'] [Algebra k B']

/-- The extension of an algebra map `θ` from `A` to the series over `B` to the series over `A`: the
series `∑ aₙ ℏⁿ` goes to `∑ θ(aₙ) ℏⁿ`. -/
noncomputable def extendSeries (θ : A →ₐ[k] PowerSeries B) :
    Hadic.FormalSeries A →ₐ[k⟦X⟧] Hadic.FormalSeries B where
  toRingHom := PowerSeries.extend θ.toRingHom
  commutes' := PowerSeries.extend_map_algebraMap θ

theorem extendSeries_map (θ : A' →ₐ[k] PowerSeries B) (φ : A →ₐ[k] A') (x : Hadic.FormalSeries A) :
    extendSeries θ (Hadic.FormalSeries.map φ x) = extendSeries (θ.comp φ) x :=
  PowerSeries.extend_map _ _ _

theorem map_extendSeries (ψ : B →ₐ[k] B') (θ : A →ₐ[k] PowerSeries B) (x : Hadic.FormalSeries A) :
    Hadic.FormalSeries.map ψ (extendSeries θ x) =
      extendSeries ((PowerSeries.mapAlgHom ψ).comp θ) x :=
  PowerSeries.map_extend _ _ _

end Extend

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  (X Y : TopologicallyFreeLieModule k g)

open TopologicallyFreeLieModule

private theorem extendSeries_act₂_map (i : Fin 2)
    (a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    extendSeries (act₂ X Y) (Hadic.FormalSeries.map (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) i) a) =
      extendSeries (actLeg₂ X Y i) a := by
  rw [extendSeries_map]
  congr 1
  refine congrArg extendSeries (AlgHom.ext fun u => ?_)
  rw [AlgHom.comp_apply, act₂, PiTensorProduct.liftCommute_single]

/-- The action of the completed tensor square of `U(g)[[ℏ]]` on a tensor product of two modules,
factor by factor, is the action of the series over the tensor square of `U(g)`. -/
theorem tensorLift_completedTensorMap
    (z : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    Hadic.FormalSeries.tensorLift (Module.End.rTensorAlgHom k X.V Y.V)
        (Module.End.lTensorAlgHom k Y.V X.V) Hadic.commute_rTensor_lTensor
        (Hadic.completedTensorMap k (extendSeries X.act) (extendSeries Y.act) z) =
      extendSeries (act₂ X Y)
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) z) := by
  refine DFunLike.congr_fun (Hadic.completedTensor_linearMap_ext k
    (g₁ := ((Hadic.FormalSeries.tensorLift (Module.End.rTensorAlgHom k X.V Y.V)
        (Module.End.lTensorAlgHom k Y.V X.V) Hadic.commute_rTensor_lTensor).comp
          (Hadic.completedTensorMap k (extendSeries X.act) (extendSeries Y.act))).toLinearMap)
    (g₂ := ((extendSeries (act₂ X Y)).comp (Hadic.FormalSeries.tensorSquare k
      (UniversalEnvelopingAlgebra k g))).toLinearMap) fun a b => ?_) z
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    Hadic.completedTensorMap_tmul, Hadic.FormalSeries.tensorLift_tmul,
    Hadic.FormalSeries.tensorSquare, Hadic.FormalSeries.tensorLift_tmul, map_mul,
    extendSeries_act₂_map, extendSeries_act₂_map, map_extendSeries, map_extendSeries]
  rfl

/-- The enveloping algebra acts on a tensor product of two modules through its coproduct. -/
theorem act_tensorObj :
    (tensorObj X Y).act = (act₂ X Y).comp (UniversalEnvelopingAlgebra.comul k g) := by
  refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_)
  change (tensorObj X Y).act (UniversalEnvelopingAlgebra.ι k x) =
    act₂ X Y (UniversalEnvelopingAlgebra.lift k _ (UniversalEnvelopingAlgebra.ι k x))
  rw [act_ι, UniversalEnvelopingAlgebra.lift_ι_apply]
  exact LieHom.congr_fun (tensorObj_ρ X Y) x

/-- The enveloping algebra acts on the unit object through its counit. -/
theorem act_unit : (unit k g).act =
    (Algebra.ofId k (PowerSeries (Module.End k k))).comp
      (UniversalEnvelopingAlgebra.counit k g) := by
  refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_)
  change (unit k g).act (UniversalEnvelopingAlgebra.ι k x) =
    Algebra.ofId k _ (UniversalEnvelopingAlgebra.lift k _ (UniversalEnvelopingAlgebra.ι k x))
  rw [act_ι, UniversalEnvelopingAlgebra.lift_ι_apply, unit_ρ_apply]
  exact (map_zero _).symm

/-- A series over the enveloping algebra acts on the unit object by its counit. -/
theorem extendSeries_act_unit (x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    extendSeries (unit k g).act x = algebraMap k⟦X⟧ (Hadic.FormalSeries (Module.End k k))
      (PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom x) := by
  refine (congrArg (fun θ : _ →ₐ[k] PowerSeries (Module.End k k) => extendSeries θ x)
    act_unit).trans ((extendSeries_map _ _ x).symm.trans ?_)
  rw [← (extendSeries (Algebra.ofId k (PowerSeries (Module.End k k)))).commutes
    (PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom x)]
  congr 1

/-- For a coproduct `Δ` that is the usual one twisted by `F`, the action of `F⁻¹` on a tensor
product of two modules carries the action through `Δ` to the usual one. -/
theorem intertwines_inv
    {Δ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))}
    {F : (Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    (hΔ : ∀ x, Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
      F * Hadic.FormalSeries.map (UniversalEnvelopingAlgebra.comul k g) x * F⁻¹.1)
    (x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    Hadic.Intertwines (FormalHom.ofSeries (Hadic.FormalSeries.toPowerSeries
        (extendSeries (act₂ X Y) F⁻¹.1)))
      (Hadic.FormalSeries.tensorLift (Module.End.rTensorAlgHom k X.V Y.V)
        (Module.End.lTensorAlgHom k Y.V X.V) Hadic.commute_rTensor_lTensor
        (Hadic.completedTensorMap k (extendSeries X.act) (extendSeries Y.act) (Δ x)))
      (extendSeries (tensorObj X Y).act x) := by
  refine Hadic.intertwines_ofSeries ?_
  have h : extendSeries (tensorObj X Y).act x =
      extendSeries (act₂ X Y) (Hadic.FormalSeries.map (UniversalEnvelopingAlgebra.comul k g) x) :=
    (congrArg (fun θ : _ →ₐ[k] PowerSeries (Module.End k (X.V ⊗[k] Y.V)) => extendSeries θ x)
      (act_tensorObj X Y)).trans (extendSeries_map _ _ x).symm
  rw [tensorLift_completedTensorMap, hΔ, ← map_mul, ← mul_assoc, ← mul_assoc, Units.inv_mul,
    one_mul, map_mul]
  exact congrArg (· * extendSeries (act₂ X Y) F⁻¹.1) h.symm

end Published2.DrinfeldCategory
