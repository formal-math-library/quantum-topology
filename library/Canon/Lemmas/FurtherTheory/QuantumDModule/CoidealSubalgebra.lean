/-
Coideal subalgebras of a Hopf algebra as module and comodule algebras.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Canon.Lemmas.Hopf.AdLocallyFinite
import Mathlib.RingTheory.Flat.Basic

/-!
# Coideal subalgebras

A subalgebra `U'` of a Hopf algebra `U` over a field with `Δ(U') ⊆ U ⊗ U'` is a comodule algebra
for the coproduct (`comoduleAlgebra`), and one that is stable under the adjoint action is a
module algebra (`moduleAlgebra`). The locally finite part is both
(`isCoidealSubalgebra_adLocallyFinite`, `adjointAction_mem_adLocallyFinite`).
-/

open TensorProduct Coalgebra

universe u v

namespace FurtherTheory.CoidealSubalgebra

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {U' : Subalgebra k U}

variable (U') in
/-- The inclusion of `U ⊗ U'` into `U ⊗ U` is injective. -/
theorem map_val_injective :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id k U) U'.val) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := U) U'.val.toLinearMap
    Subtype.val_injective

/-- The coproduct of a left coideal subalgebra `U'` as an algebra map `U' → U ⊗ U'`. -/
noncomputable def coact (h : U'.IsCoidealSubalgebra) : U' →ₐ[k] U ⊗[k] U' :=
  (AlgEquiv.ofInjective _ (map_val_injective U')).symm.toAlgHom.comp
    (((Bialgebra.comulAlgHom k U).comp U'.val).codRestrict
      (Algebra.TensorProduct.map (AlgHom.id k U) U'.val).range fun y => h y y.2)

/-- The coaction is the coproduct. -/
theorem map_coact (h : U'.IsCoidealSubalgebra) (y : U') :
    Algebra.TensorProduct.map (AlgHom.id k U) U'.val (coact h y) = comul (y : U) :=
  congrArg Subtype.val ((AlgEquiv.ofInjective _ (map_val_injective U')).apply_symm_apply _)

/-- The coaction of a left coideal subalgebra is coassociative. -/
theorem coact_coassoc (h : U'.IsCoidealSubalgebra) :
    TensorProduct.assoc k U U U' ∘ₗ (comul (R := k) (A := U)).rTensor U' ∘ₗ
      (coact h).toLinearMap = (coact h).toLinearMap.lTensor U ∘ₗ (coact h).toLinearMap := by
  let j := Algebra.TensorProduct.map (AlgHom.id k U) U'.val
  have h₁ : ∀ t : U ⊗[k] U', j.toLinearMap.lTensor U
      (TensorProduct.assoc k U U U' ((comul (R := k) (A := U)).rTensor U' t)) =
        TensorProduct.assoc k U U U ((comul (R := k) (A := U)).rTensor U (j t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a y =>
      change j.toLinearMap.lTensor U (TensorProduct.assoc k U U U' (comul a ⊗ₜ y)) =
        TensorProduct.assoc k U U U (comul a ⊗ₜ (y : U))
      induction comul (R := k) a using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => rfl
      | add s t hs ht => simp only [add_tmul, map_add, hs, ht]
  have h₂ : ∀ t : U ⊗[k] U', j.toLinearMap.lTensor U ((coact h).toLinearMap.lTensor U t) =
      (comul (R := k) (A := U)).lTensor U (j t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a y => exact congrArg (a ⊗ₜ[k] ·) (map_coact h y)
  refine LinearMap.ext fun y => Module.Flat.lTensor_preserves_injective_linearMap (M := U)
    j.toLinearMap (map_val_injective U') ?_
  refine (h₁ (coact h y)).trans (Eq.trans ?_ (h₂ (coact h y)).symm)
  rw [map_coact, coassoc_apply]

/-- The coaction of a left coideal subalgebra is counital. -/
theorem counit_coact (h : U'.IsCoidealSubalgebra) :
    TensorProduct.lid k U' ∘ₗ (counit (R := k) (A := U)).rTensor U' ∘ₗ (coact h).toLinearMap =
      LinearMap.id := by
  have h₁ : ∀ t : U ⊗[k] U',
      (TensorProduct.lid k U' ((counit (R := k) (A := U)).rTensor U' t) : U) =
        TensorProduct.lid k U ((counit (R := k) (A := U)).rTensor U
          (Algebra.TensorProduct.map (AlgHom.id k U) U'.val t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, Subalgebra.coe_add, hs, ht]
    | tmul a y => rfl
  refine LinearMap.ext fun y => Subtype.ext ((h₁ (coact h y)).trans ?_)
  rw [map_coact, rTensor_counit_comul]
  exact one_smul k _

/-- A left coideal subalgebra is a comodule algebra for the coproduct. -/
noncomputable def comoduleAlgebra (h : U'.IsCoidealSubalgebra) :
    Bialgebra.ComoduleAlgebra k U U' :=
  ⟨coact h, coact_coassoc h, counit_coact h⟩

/-- A subalgebra that is stable under the adjoint action is a module algebra. -/
noncomputable def moduleAlgebra
    (h : ∀ (x : U) (y : U'), HopfAlgebra.adjointAction (k := k) x (y : U) ∈ U') :
    Bialgebra.ModuleAlgebra k U U' :=
  let f : U →ₗ[k] Module.End k U' := LinearMap.mk₂ k (fun x y => ⟨_, h x y⟩)
    (fun x x' y => Subtype.ext (by simp)) (fun c x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (by simp)) (fun c x y => Subtype.ext (by simp))
  have hf : ∀ x y, (f x y : U) = Hopf.adjoint k x (y : U) := fun x y =>
    HopfAlgebra.adjointAction_eq_hopfAdjoint x (y : U)
  { act := AlgHom.ofLinearMap f
      (LinearMap.ext fun y => Subtype.ext ((hf 1 y).trans (Hopf.adjoint_one_left (y : U))))
      fun x x' => LinearMap.ext fun y => Subtype.ext (by
        rw [hf, Hopf.adjoint_mul_left, Module.End.mul_apply, hf, hf])
    act_mul := fun x y z => Subtype.ext (by
      change (f x (y * z) : U) = _
      rw [hf, Subalgebra.coe_mul, Hopf.adjoint_mul_right, ← (ℛ k x).eq]
      simp [TensorProduct.sum_tmul, hf])
    act_one := fun x => Subtype.ext
      ((hf x 1).trans ((Hopf.adjoint_one_right x).trans (Algebra.algebraMap_eq_smul_one _))) }

variable (k U) in
/-- The locally finite part of `U` is a subalgebra. -/
noncomputable def adLocallyFinite : Subalgebra k U :=
  (HopfAlgebra.adLocallyFinitePart k U).toSubalgebra HopfAlgebra.one_mem_adLocallyFinitePart
    fun _ _ hx hy => HopfAlgebra.mul_mem_adLocallyFinitePart hx hy

/-- The locally finite part is a left coideal. -/
theorem isCoidealSubalgebra_adLocallyFinite : (adLocallyFinite k U).IsCoidealSubalgebra :=
  fun _ hy => HopfAlgebra.comul_mem_range_adLocallyFinitePart hy

/-- The locally finite part is stable under the adjoint action. -/
theorem adjointAction_mem_adLocallyFinite (x : U) (y : adLocallyFinite k U) :
    HopfAlgebra.adjointAction (k := k) x (y : U) ∈ adLocallyFinite k U := by
  obtain ⟨W, hW, hy, h⟩ := y.2
  exact ⟨W, hW, h x _ hy, h⟩

variable (k U) in
/-- The locally finite part of `U` is a subalgebra, a comodule algebra for the coproduct and a
module algebra for the adjoint action. -/
theorem exists_adLocallyFinite : ∃ (U' : Subalgebra k U) (δ : Bialgebra.ComoduleAlgebra k U U')
    (ad : Bialgebra.ModuleAlgebra k U U'),
      Subalgebra.toSubmodule U' = HopfAlgebra.adLocallyFinitePart k U ∧
      (∀ y : U', U'.val.toLinearMap.lTensor U (δ.coact y) = comul (y : U)) ∧
      ∀ (x : U) (y : U'), (ad.act x y : U) = HopfAlgebra.adjointAction (k := k) x (y : U) :=
  ⟨adLocallyFinite k U, comoduleAlgebra isCoidealSubalgebra_adLocallyFinite,
    moduleAlgebra adjointAction_mem_adLocallyFinite, rfl,
    map_coact isCoidealSubalgebra_adLocallyFinite, fun _ _ => rfl⟩

end FurtherTheory.CoidealSubalgebra
