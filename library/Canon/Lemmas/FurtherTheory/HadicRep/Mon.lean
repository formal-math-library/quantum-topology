/-
Monoid objects in the category of representations of the h-adic quantum group.
-/
import Mathlib.CategoryTheory.Monoidal.Mon
import Canon.FurtherTheory.HadicRepAlgebra
import Canon.Lemmas.FurtherTheory.HadicRep.Basic

/-!
# Monoid objects in the category of representations of the h-adic quantum group

Algebras with an action of the h-adic quantum group and monoid objects in the monoidal category of
its representations determine each other.

## Main definitions

* `FurtherTheory.HadicRepAlgebra.ofMon`: the algebra of a monoid object.
* `FurtherTheory.HadicRepAlgebra.toMon`: the monoid object of an algebra.
-/

open PowerSeries CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup

noncomputable section

namespace FurtherTheory

universe u₁ u₂

variable {𝔥 : Type u₁} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type u₂} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

namespace HadicRep

variable (M : HadicRep Λ B α) [MonObj M]

/-- The ring on the module of a monoid object. -/
@[instance_reducible]
def monRing : Ring M.M :=
  { (inferInstance : AddCommGroup M.M) with
    one := η[M].hom (1 : ℂ⟦X⟧)
    mul := fun v w => μ[M].hom (v ⊗ₜ[ℂ⟦X⟧] w : M.M ⊗[ℂ⟦X⟧] M.M)
    one_mul := fun v => (LinearMap.congr_fun (congrArg Hom.hom (MonObj.one_mul M))
      ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] v : ℂ⟦X⟧ ⊗[ℂ⟦X⟧] M.M)).trans (one_smul ℂ⟦X⟧ v)
    mul_one := fun v => (LinearMap.congr_fun (congrArg Hom.hom (MonObj.mul_one M))
      (v ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧) : M.M ⊗[ℂ⟦X⟧] ℂ⟦X⟧)).trans (one_smul ℂ⟦X⟧ v)
    mul_assoc := fun v w z => LinearMap.congr_fun (congrArg Hom.hom (MonObj.mul_assoc M))
      (v ⊗ₜ[ℂ⟦X⟧] w ⊗ₜ[ℂ⟦X⟧] z : (M.M ⊗[ℂ⟦X⟧] M.M) ⊗[ℂ⟦X⟧] M.M)
    left_distrib := fun v w z => by
      change μ[M].hom (v ⊗ₜ[ℂ⟦X⟧] (w + z) : M.M ⊗[ℂ⟦X⟧] M.M) = _
      rw [TensorProduct.tmul_add]
      exact map_add μ[M].hom _ _
    right_distrib := fun v w z => by
      change μ[M].hom ((v + w) ⊗ₜ[ℂ⟦X⟧] z : M.M ⊗[ℂ⟦X⟧] M.M) = _
      rw [TensorProduct.add_tmul]
      exact map_add μ[M].hom _ _
    zero_mul := fun v => by
      change μ[M].hom ((0 : M.M) ⊗ₜ[ℂ⟦X⟧] v : M.M ⊗[ℂ⟦X⟧] M.M) = _
      rw [TensorProduct.zero_tmul]
      exact map_zero μ[M].hom
    mul_zero := fun v => by
      change μ[M].hom (v ⊗ₜ[ℂ⟦X⟧] (0 : M.M) : M.M ⊗[ℂ⟦X⟧] M.M) = _
      rw [TensorProduct.tmul_zero]
      exact map_zero μ[M].hom }

/-- The algebra on the module of a monoid object. -/
@[instance_reducible]
def monAlgebra : @Algebra ℂ⟦X⟧ M.M _ (monRing M).toSemiring :=
  letI := monRing M
  Algebra.ofModule
    (fun r v w => by
      change μ[M].hom ((r • v) ⊗ₜ[ℂ⟦X⟧] w : M.M ⊗[ℂ⟦X⟧] M.M) = _
      rw [← TensorProduct.smul_tmul']
      exact map_smul μ[M].hom _ _)
    (fun r v w => by
      change μ[M].hom (v ⊗ₜ[ℂ⟦X⟧] (r • w) : M.M ⊗[ℂ⟦X⟧] M.M) = _
      rw [TensorProduct.tmul_smul]
      exact map_smul μ[M].hom _ _)

end HadicRep

namespace HadicRepAlgebra

/-- A monoid object in the category of representations, as an algebra with an action. -/
def ofMon (M : Mon (HadicRep Λ B α)) : HadicRepAlgebra Λ B α where
  A := M.X.M
  ring := M.X.monRing
  algebra := M.X.monAlgebra
  op := M.X.op
  iSup_range := M.X.isHadicRep
  op_one g := (LinearMap.congr_fun (η[M.X].comm g) (1 : ℂ⟦X⟧)).symm.trans (map_zero η[M.X].hom)
  isEquivariant_mul W W' f f' hf hf' := by
    let := M.X.monRing
    let := M.X.monAlgebra
    have e : LinearMap.mul' ℂ⟦X⟧ M.X.M ∘ₗ TensorProduct.map f f' =
        μ[M.X].hom ∘ₗ TensorProduct.map f f' :=
      TensorProduct.ext' fun _ _ => rfl
    exact (congrArg (IsEquivariant M.X.op (W.tensorObj W')) e).mpr
      (HadicRep.Hom.isEquivariant_comp μ[M.X] (HadicRep.isEquivariant_map hf hf'))

theorem ofMon_one (M : Mon (HadicRep Λ B α)) : (1 : ofMon M) = η[M.X].hom (1 : ℂ⟦X⟧) :=
  rfl

theorem ofMon_mul (M : Mon (HadicRep Λ B α)) (a b : ofMon M) :
    a * b = μ[M.X].hom (a ⊗ₜ[ℂ⟦X⟧] b : M.X.M ⊗[ℂ⟦X⟧] M.X.M) :=
  rfl

theorem mul'_ofMon (M : Mon (HadicRep Λ B α)) :
    LinearMap.mul' ℂ⟦X⟧ (ofMon M) = μ[M.X].hom :=
  TensorProduct.ext' fun _ _ => rfl

theorem algebraMap_ofMon (M : Mon (HadicRep Λ B α)) (r : ℂ⟦X⟧) :
    algebraMap ℂ⟦X⟧ (ofMon M) r = η[M.X].hom r :=
  (Algebra.algebraMap_eq_smul_one r).trans
    ((map_smul η[M.X].hom r (1 : ℂ⟦X⟧)).symm.trans (congrArg η[M.X].hom (mul_one r)))

/-- An algebra with an action, as a monoid object in the category of representations. -/
def toMon (X : HadicRepAlgebra.{u₁, u₂, 0} Λ B α) : Mon (HadicRep Λ B α) where
  X := ⟨X, X.op, X.iSup_range⟩
  mon :=
    { one := ⟨Algebra.linearMap ℂ⟦X⟧ X, fun g => LinearMap.ext_ring (by
        change Algebra.linearMap ℂ⟦X⟧ X 0 = X.op g (algebraMap ℂ⟦X⟧ X 1)
        rw [map_zero, map_one, X.op_one])⟩
      mul := ⟨LinearMap.mul' ℂ⟦X⟧ X, fun g => by
        refine IsHadicRep.hom_ext₂ X.iSup_range X.iSup_range fun W W' f f' hf hf' w w' => ?_
        have h := LinearMap.congr_fun (X.isEquivariant_mul W W' f f' hf hf' g) (w ⊗ₜ w')
        have h' := LinearMap.congr_fun (HadicRep.isEquivariant_map
          (M := ⟨X, X.op, X.iSup_range⟩) (N := ⟨X, X.op, X.iSup_range⟩) hf hf' g) (w ⊗ₜ w')
        exact (congrArg (LinearMap.mul' ℂ⟦X⟧ X) h').symm.trans h⟩
      one_mul := HadicRep.Hom.ext (TensorProduct.ext' fun (r : ℂ⟦X⟧) (a : X) =>
        (Algebra.smul_def r a).symm)
      mul_one := HadicRep.Hom.ext (TensorProduct.ext' fun (a : X) (r : ℂ⟦X⟧) =>
        ((Algebra.smul_def r a).trans (Algebra.commutes r a)).symm)
      mul_assoc := HadicRep.Hom.ext
        (TensorProduct.ext_threefold fun (a b c : X) => mul_assoc a b c) }

end HadicRepAlgebra

end FurtherTheory
