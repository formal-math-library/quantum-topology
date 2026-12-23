/-
The representation on rational cohomology of a group acting by homeomorphisms.
-/
import Canon.Lemmas.Duality.Oriented.CupPairingInvariance
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.SelfPairing
import Mathlib.RepresentationTheory.Basic

/-!
# A group action on rational cohomology

A group acting on `M` by homeomorphisms acts on `H^k(M; ℚ)`, an element by the pull-back along
its inverse.  If the action keeps an orientation of a compact `M`, it keeps the intersection
form; and it carries the classes with compact support in a set to those of the translated set.

## Main definitions

* `AlgebraicTopology.cohomologyRep`.

## Main results

* `AlgebraicTopology.Oriented.selfPairing_cohomologyRep`.
* `AlgebraicTopology.map_cohomologyRep_classesIn`.
-/

open Set Pointwise

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable (G : Type) [Group G] (M : Type) [TopologicalSpace M] [MulAction G M]
  [ContinuousConstSMul G M]

/-- The representation of `G` on `H^k(M; ℚ)`: pull-back along the inverse. -/
def cohomologyRep (k : ℕ) : Representation ℚ G (singularCohomologyB ℚ M ℚ k) where
  toFun g := singularCohomologyB.map ℚ ℚ k ((Homeomorph.smul g⁻¹ : M ≃ₜ M) : C(M, M))
  map_one' := by
    rw [show ((Homeomorph.smul (1 : G)⁻¹ : M ≃ₜ M) : C(M, M)) = ContinuousMap.id M from
      ContinuousMap.ext fun x => by simp, singularCohomologyB.map_id]
    rfl
  map_mul' g h := by
    rw [show ((Homeomorph.smul (g * h)⁻¹ : M ≃ₜ M) : C(M, M)) =
        ((Homeomorph.smul h⁻¹ : M ≃ₜ M) : C(M, M)).comp (Homeomorph.smul g⁻¹ : M ≃ₜ M) from
      ContinuousMap.ext fun x => by simp [mul_smul], singularCohomologyB.map_comp]
    rfl

variable {G M} {k : ℕ}

/-- The value on the class of a cocycle. -/
theorem cohomologyRep_cocycleClass (g : G) {φ : singularCochain M ℚ k}
    (hφ : φ ∈ singularCocyclesB ℚ M ℚ k) :
    cohomologyRep G M k g (cocycleClass hφ) = cocycleClass
      (singularCocycleMap ℚ ℚ k ((Homeomorph.smul g⁻¹ : M ≃ₜ M) : C(M, M)) ⟨φ, hφ⟩).2 :=
  rfl

/-- An element carries the classes with compact support in a set to those in its translate. -/
theorem cohomologyRep_mem_classesIn (g : G) {U : Set M} {x : singularCohomologyB ℚ M ℚ k}
    (hx : x ∈ classesIn U k) : cohomologyRep G M k g x ∈ classesIn (g • U) k := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hx
  have h := singularCochainMap_mem_compactSupportCocycles (Homeomorph.smul g⁻¹ : M ≃ₜ M) hφ
  have heq : ((Homeomorph.smul g⁻¹ : M ≃ₜ M) : M → M) ⁻¹' U = g • U := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem]
    rfl
  rw [heq] at h
  exact mk_mem_classesIn h

/-- The classes of a translate are the images of the classes. -/
theorem map_cohomologyRep_classesIn (g : G) (U : Set M) :
    (classesIn U k).map (cohomologyRep G M k g) = classesIn (g • U) k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx =>
    cohomologyRep_mem_classesIn g hx) fun x hx => ?_
  have h := cohomologyRep_mem_classesIn g⁻¹ hx
  rw [inv_smul_smul] at h
  exact ⟨_, h, by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply]⟩

namespace Oriented

open _root_.AlgebraicTopology.Oriented

variable [T2Space M] [CompactSpace M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- An orientation preserving action keeps the intersection form. -/
theorem selfPairing_cohomologyRep (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O)
    (hk : k + k = n) (g : G) (x y : singularCohomologyB ℚ M ℚ k) :
    selfPairing hO hk (cohomologyRep G M k g x) (cohomologyRep G M k g y) =
      selfPairing hO hk x y := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
  rw [cohomologyRep_cocycleClass, cohomologyRep_cocycleClass, selfPairing_mk, selfPairing_mk]
  refine cupPairing_singularCochainMap hO hO (Homeomorph.smul g⁻¹ : M ≃ₜ M) ?_ isOpen_univ hk
    (by rw [cocyclesOn_univ]; exact hφ) (mem_compactSupportCocycles_univ hψ)
  convert hg g using 1
  exact ContinuousMap.ext fun x => by simp

end Oriented

end FurtherProofs.RationalSurgery.AlgebraicTopology
