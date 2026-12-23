import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.WeightModule
import Canon.Other.Proofs.QuantumGroup.WeightModule

/-!
# Weight modules of quantum groups

Weight spaces, modules of type 1 and highest weight modules are defined for the quantum group
`QuantumGroup.Uq` of any lattice datum, and again for the quantum group `Canon.QuantumGroup` of the
root lattice of a Cartan datum. The two structures of Cartan data are in bijection by
`Published.Links.CartanDatum.cartanDatumEquiv`. The two quantum groups of a root lattice are
isomorphic, so they have the same modules. This file shows that they also have the same weight
spaces, modules of type 1 and highest weight modules.

A weight of `Canon.QuantumGroup` is given by its values `μ i` on the simple coroots. A weight of
`QuantumGroup.Uq` is any additive map on the root lattice. The weight `μ` is the additive map
`QuantumGroup.CartanDatum.weight C μ`, whose value on the `i`-th simple root is `d_i μ_i`, and by
`exists_weight_eq_iff` the maps of this form are those whose value on each simple root `α_i` is
divisible by `d_i`.

## Main results

* `Published.Links.WeightModule.weightSpace_eq`: the weight spaces agree.
* `Published.Links.WeightModule.isTypeOne_iff`: the modules of type 1 agree.
* `Published.Links.WeightModule.isHighestWeightVector_iff`,
  `Published.Links.WeightModule.isHighestWeightModule_iff`: the highest weight vectors and the
  highest weight modules agree.
-/

noncomputable section

open QuantumGroup (Uq)
open QuantumGroup.RootDatum (rootLattice)

namespace Published.Links.WeightModule

variable {I : Type*} (C : QuantumGroup.CartanDatum I)

/-- The additive maps on the root lattice that come from a weight `μ` are those whose value on each
simple root `α_i` is divisible by `d_i`. -/
theorem exists_weight_eq_iff (wt : (I →₀ ℤ) →+ ℤ) :
    (∃ μ, C.weight μ = wt) ↔ ∀ i, (C.d i : ℤ) ∣ wt ((rootLattice C).root i) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨μ, rfl⟩ i
    exact ⟨μ i, QuantumGroup.LatticeDatum.weight_rootLattice_root C μ i⟩
  · obtain ⟨μ, hμ⟩ := C.exists_weight_eq (wt := wt) fun i => by simpa using h i
    exact ⟨μ, hμ.symm⟩

variable {k : Type*} [Field k] (q : kˣ) (V : Type*) [AddCommGroup V]

/-- The isomorphism of the quantum groups `QuantumGroup.Uq` and `Canon.QuantumGroup` of a root
lattice turns the modules over the one into the modules over the other. -/
def moduleEquiv : Module (Uq k q (rootLattice C)) V ≃
    Module (Canon.QuantumGroup C.toOther.rootLattice q) V where
  toFun _ := Module.compHom V (Uq.otherEquiv C q).symm.toRingEquiv.toRingHom
  invFun _ := Module.compHom V (Uq.otherEquiv C q).toRingEquiv.toRingHom
  left_inv _ := Module.ext' _ _ fun x v =>
    congrArg (· • v) ((Uq.otherEquiv C q).symm_apply_apply x)
  right_inv _ := Module.ext' _ _ fun x v =>
    congrArg (· • v) ((Uq.otherEquiv C q).apply_symm_apply x)

variable [Module (Uq k q (rootLattice C)) V]

/-- A module over `QuantumGroup.Uq` as a module over `Canon.QuantumGroup`. -/
local instance otherModule : Module (Canon.QuantumGroup C.toOther.rootLattice q) V :=
  moduleEquiv C q V inferInstance

variable {V}

/-- Corresponding elements of the two quantum groups act in the same way. -/
theorem otherEquiv_smul (x : Uq k q (rootLattice C)) (v : V) : Uq.otherEquiv C q x • v = x • v :=
  congrArg (· • v) ((Uq.otherEquiv C q).symm_apply_apply x)

variable [Module k V]

/-- The action of the one quantum group is compatible with the scalars exactly when that of the
other is. -/
theorem isScalarTower_iff : IsScalarTower k (Canon.QuantumGroup C.toOther.rootLattice q) V ↔
    IsScalarTower k (Uq k q (rootLattice C)) V := by
  refine ⟨fun _ => ⟨fun c x v => ?_⟩, fun _ => ⟨fun c x v => ?_⟩⟩
  · rw [← otherEquiv_smul, map_smul, smul_assoc, otherEquiv_smul]
  · obtain ⟨x, rfl⟩ := (Uq.otherEquiv C q).surjective x
    rw [← map_smul, otherEquiv_smul, otherEquiv_smul, smul_assoc]

variable [IsScalarTower k (Uq k q (rootLattice C)) V]

local instance : IsScalarTower k (Canon.QuantumGroup C.toOther.rootLattice q) V :=
  (isScalarTower_iff C q).2 inferInstance

variable (V) in
/-- **The weight spaces agree.** The weight space `Canon.QuantumGroup.weightSpace` of `μ` is the
weight space `QuantumGroup.weightSpace` of the additive map that sends each simple root `α_i` to
`d_i μ_i`. -/
theorem weightSpace_eq (μ : I → ℤ) :
    Canon.QuantumGroup.weightSpace C.toOther q V μ =
      QuantumGroup.weightSpace q (rootLattice C) V (C.weight μ) := by
  ext v
  rw [Canon.QuantumGroup.mem_weightSpace, QuantumGroup.mem_weightSpace_rootLattice_iff]
  refine forall_congr' fun i => ?_
  rw [C.weight_single, one_mul, zpow_mul, zpow_natCast, ← otherEquiv_smul, Uq.otherEquiv_K]
  rfl

variable (V) in
/-- **The modules of type 1 agree.** A module is of type 1 in the sense of
`Canon.QuantumGroup.IsTypeOne` exactly when it is in the sense of `QuantumGroup.IsTypeOne`. -/
theorem isTypeOne_iff :
    Canon.QuantumGroup.IsTypeOne C.toOther q V ↔ QuantumGroup.IsTypeOne q (rootLattice C) V := by
  rw [QuantumGroup.isTypeOne_iff_iSup, Canon.QuantumGroup.IsTypeOne]
  simp only [weightSpace_eq, ← exists_weight_eq_iff, iSup_exists]
  rw [iSup_comm]
  simp

/-- **The highest weight vectors agree.** A vector is one of weight `μ` in the sense of
`Canon.QuantumGroup.IsHighestWeightVector` exactly when it is in the sense of
`QuantumGroup.IsHighestWeightVector`. -/
theorem isHighestWeightVector_iff (μ : I → ℤ) (v : V) :
    Canon.QuantumGroup.IsHighestWeightVector C.toOther q V μ v ↔
      QuantumGroup.IsHighestWeightVector q (rootLattice C) V (C.weight μ) v := by
  simp only [Canon.QuantumGroup.IsHighestWeightVector, QuantumGroup.IsHighestWeightVector,
    weightSpace_eq, ← Uq.otherEquiv_E, otherEquiv_smul]

variable (V) in
/-- **The highest weight modules agree.** A module is one of highest weight `μ` in the sense of
`Canon.QuantumGroup.IsHighestWeightModule` exactly when it is in the sense of
`QuantumGroup.IsHighestWeightModule`. -/
theorem isHighestWeightModule_iff (μ : I → ℤ) :
    Canon.QuantumGroup.IsHighestWeightModule C.toOther q V μ ↔
      QuantumGroup.IsHighestWeightModule q (rootLattice C) V (C.weight μ) := by
  refine exists_congr fun v => and_congr (isHighestWeightVector_iff C q μ v) ?_
  simp only [Submodule.eq_top_iff', Submodule.mem_span_singleton]
  refine forall_congr' fun w => ?_
  rw [(Uq.otherEquiv C q).surjective.exists]
  simp only [otherEquiv_smul]

end Published.Links.WeightModule
