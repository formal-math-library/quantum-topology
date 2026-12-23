/-
Highest weights in the proofs are the official ones.
-/
import Canon.Lemmas.LinearAlgebraicGroup.ExteriorWeights
import Canon.Published3.LinearAlgebraicGroup.HighestWeight

/-!
# Highest weights

The proofs on the modules of a reductive group use the weights of the maximal vectors of integrable
modules on which the Lie algebra of the torus acts diagonally.  The weight vectors of an integrable
module span an integrable submodule, so these are the official highest weights.

## Main result

* `Published3.Links.HighestWeights.isHighestWeight_iff`
-/

attribute [local instance] LieRing.ofAssociativeRing

open LinearAlgebraicGroup
open scoped Topology

universe u v w

noncomputable section

namespace Published3.Links.HighestWeights

section Copy

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {V : Type v} [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V]

/-- A space of coordinates for `V` in a given universe. -/
private abbrev Copy (V : Type v) [AddCommGroup V] [Module ℂ V] : Type w :=
  ULift.{w} (Fin (Module.finrank ℂ V) → ℂ)

/-- The coordinates. -/
private def copyEquiv (V : Type v) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] :
    V ≃ₗ[ℂ] Copy.{v, w} V :=
  (Module.finBasis ℂ V).equivFun ≪≫ₗ ULift.moduleEquiv.symm

/-- The action in coordinates. -/
private def copyHom (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) : L →ₗ⁅ℂ⁆ Module.End ℂ (Copy.{v, w} V) :=
  (copyEquiv V).lieConj.toLieHom.comp σ

private theorem copyHom_apply (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (A : L) (v : V) :
    copyHom.{v, w} σ A (copyEquiv V v) = copyEquiv V (σ A v) := by
  simp [copyHom, LinearEquiv.conj_apply]

private theorem copyEquiv_symm_copyHom (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (A : L) (z : Copy.{v, w} V) :
    (copyEquiv V).symm (copyHom σ A z) = σ A ((copyEquiv V).symm z) := by
  obtain ⟨v, rfl⟩ := (copyEquiv V).surjective z
  rw [copyHom_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end Copy

variable {n : Type u} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

/-- The weight vectors of a torus span a stable subspace. -/
theorem isStable_iSup_torusEigen {V : Type*} [AddCommGroup V] [Module ℂ V] (hT : IsTorus T)
    (σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) : IsStable σ (⨆ m, torusEigen T σ m) := by
  obtain ⟨hT, -, P, hP⟩ := hT
  intro A v hv
  have hA : A ∈ ⨆ β, torusEigen T (adAction G) β :=
    (isTorusDiag_adAction (G := G) hP hT).symm ▸ trivial
  induction hA using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | mem β A hA =>
    induction hv using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mem m v hv => exact Submodule.mem_iSup_of_mem _ (apply_mem_torusEigen hA hv)

/-- **Highest weights.**  For a torus of a connected group the highest weights of the proofs are the
official ones. -/
theorem isHighestWeight_iff (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    (hc : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsTorus T)
    (x : lieSubalgebra G T) (l : Module.Dual ℂ (lieSubalgebra G T)) :
    _root_.LinearAlgebraicGroup.IsHighestWeight x l ↔
      Published3.LinearAlgebraicGroup.IsHighestWeight G T x l := by
  constructor
  · rintro ⟨V, _, _, _, σ, v, hv, hσ, -, hl, he⟩
    refine ⟨Copy V, inferInstance, inferInstance, inferInstance, copyHom σ, copyEquiv V v,
      hσ.of_injective hG hc (copyEquiv V).symm.toLinearMap (copyEquiv V).symm.injective
        (copyEquiv_symm_copyHom σ), by simpa using hv, fun h => ?_, fun α e _ hx hα => ?_⟩
    · rw [copyHom_apply, mem_torusEigen.1 hl, map_smul]
    · rw [copyHom_apply, he e α (mem_torusEigen.2 hα) hx, map_zero]
  · rintro ⟨V, _, _, _, σ, v, hσ, hv, hl, he⟩
    have hW := isStable_iSup_torusEigen hT σ
    set W := ⨆ m, torusEigen T σ m
    have hvW : v ∈ W := Submodule.mem_iSup_of_mem l (mem_torusEigen.2 hl)
    refine ⟨Copy W, inferInstance, inferInstance, inferInstance, copyHom hW.restrict,
      copyEquiv W ⟨v, hvW⟩, by simpa using hv,
      IsIntegrable.of_injective hG hc hσ (W.subtype ∘ₗ (copyEquiv W).symm.toLinearMap)
        (Subtype.val_injective.comp (copyEquiv W).symm.injective) fun A z =>
          congrArg Subtype.val (copyEquiv_symm_copyHom hW.restrict A z), ?_,
      mem_torusEigen.2 fun h => ?_, fun A β hA hβ => ?_⟩
    · have hle : W ≤ ((⨆ m, torusEigen T (copyHom hW.restrict) m).comap
          (copyEquiv W).toLinearMap).map W.subtype := iSup_le fun m u hu =>
        ⟨⟨u, Submodule.mem_iSup_of_mem m hu⟩, Submodule.mem_iSup_of_mem m
          (mem_torusEigen.2 fun h => by
            refine (copyHom_apply _ _ _).trans ?_
            rw [← map_smul]
            exact congrArg _ (Subtype.ext (mem_torusEigen.1 hu h))), rfl⟩
      refine eq_top_iff.2 fun z _ => ?_
      obtain ⟨w, rfl⟩ := (copyEquiv W).surjective z
      obtain ⟨w', hw', h⟩ := hle w.2
      rwa [← Subtype.ext h]
    · rw [copyHom_apply, ← map_smul]
      exact congrArg _ (Subtype.ext (hl h))
    · rw [copyHom_apply, LinearEquiv.map_eq_zero_iff]
      refine Subtype.ext ?_
      rcases eq_or_ne A 0 with rfl | hA0
      · simp
      · refine he β A ⟨?_, A, trivial, hA0, mem_torusEigen.1 hA⟩ hβ (mem_torusEigen.1 hA)
        rintro rfl
        simp at hβ

end Published3.Links.HighestWeights
