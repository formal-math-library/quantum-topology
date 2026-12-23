import Canon.Hopf.QuantumTrace
import Canon.Lemmas.ChainFactorization.CharacterVariety.InvariantMultiplication
import Canon.Lemmas.ChainFactorization.CharacterVariety.MomentInvariance
import Canon.Lemmas.QuantumGroup.LusztigRep.PivotalElement
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The boundary matrix and the invariants of the moduli algebra

The entries of the boundary matrix commute with the elements of the moduli algebra on which the
quantum group acts trivially.  The quantum traces `tr (K_(-2ρ) M)` of the boundary matrices `M`
are such elements, so they are central among them.

## Main results

* `FurtherNotions.ModuliAlgebra.commute_entriesOf_momentMatrix`
* `FurtherNotions.ModuliAlgebra.act_entriesOf_momentMatrix_trace`
-/

open TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace FurtherNotions.ModuliAlgebra

open scoped Coalgebra in
/-- The trace with the inverse of a pivotal element is invariant. -/
theorem trace_mulLeft_comp_conjMap {k H V : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] {ρ : H →ₐ[k] Module.End k V} {w : H}
    (hw : Hopf.IsPivotalElem k w) (h : H) :
    (LinearMap.trace k V ∘ₗ LinearMap.mulLeft k (ρ (HopfAlgebra.antipode k w))) ∘ₗ conjMap ρ h =
      Coalgebra.counit (R := k) h •
        (LinearMap.trace k V ∘ₗ LinearMap.mulLeft k (ρ (HopfAlgebra.antipode k w))) := by
  let r := ℛ k h
  have hs : ∀ i, r.right i * (HopfAlgebra.antipode k w * HopfAlgebra.antipode k (r.left i)) =
      HopfAlgebra.antipode k w *
        HopfAlgebra.antipode k (r.left i * HopfAlgebra.antipode k (r.right i)) := fun i => by
    rw [HopfAlgebra.antipode_mul_antidistrib, hw.antipode_antipode, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, hw.isGroupLikeElem.antipode_mul_cancel, one_mul]
  have key : ∑ i ∈ r.index, r.right i * (HopfAlgebra.antipode k w *
      HopfAlgebra.antipode k (r.left i)) =
        Coalgebra.counit (R := k) h • HopfAlgebra.antipode k w := by
    rw [Finset.sum_congr rfl fun i _ => hs i, ← Finset.mul_sum, ← map_sum,
      HopfAlgebra.sum_mul_antipode_eq_smul]
    simp
  refine LinearMap.ext fun e => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
    conjMap_apply ρ _ _ _ r.eq, map_sum]
  rw [← map_smul, ← smul_mul_assoc, ← map_smul, ← key, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, LinearMap.trace_mul_comm]
  simp only [map_mul, mul_assoc]

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) {g : ℕ}
  (V : FreeLusztigRep G ℂ q)

/-- **The entries of the boundary matrix commute with the invariants** of the moduli algebra. -/
theorem commute_entriesOf_momentMatrix {a : moduliAlgebra D g}
    (ha : ∀ h, (moduliAlgebra.action D g).act h a = Coalgebra.counit (R := ℂ) h • a)
    (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
    Commute (entriesOf (momentMatrix D g V) ξ) a := by
  obtain ⟨t, rfl⟩ : ∃ t, moduliAlgebra.mk D g t = a := RingQuot.mkAlgHom_surjective _ _ a
  have hR := isRMatrixFamily_rFamily D
  have ha' : ∀ h, (moduliAlgebra.action D g).act h (moduliAlgebra.mk D g t) -
      Coalgebra.counit (R := ℂ) h • moduliAlgebra.mk D g t ∈ (⊥ : Ideal (moduliAlgebra D g)) :=
    fun h => Ideal.mem_bot.2 (sub_eq_zero.2 (ha h))
  have : Module.Finite ℂ V.obj.V := V.property.1
  have key : ∀ {φ : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g},
      (∀ ξ, entriesOf (φ - (1 : Module.End ℂ V.obj.V) ⊗ₜ moduliAlgebra.mk D g t) ξ ∈
        (⊥ : Ideal (moduliAlgebra D g))) → φ = 1 ⊗ₜ moduliAlgebra.mk D g t := fun h =>
    sub_eq_zero.1 (eq_of_entriesOf fun ξ => by simpa using Ideal.mem_bot.1 (h ξ))
  have hφ := key (entriesOf_sub_mem_of_braided hR (fun Z => exists_legOperator_rMatrixInv D V Z)
    (braidLift_mem_braidedPairs V hR t) ha')
  have hψ : braidLift (D := D) V (crossing (rFamily D) false) t = 1 ⊗ₜ moduliAlgebra.mk D g t :=
    key (entriesOf_sub_mem_of_braided hR.flip_inv (fun Z => by
      obtain ⟨Ω, hΩ⟩ := (exists_legOperator_rMatrix D V Z).2
      exact ⟨Ω, fun i => by rw [inv_inv]; exact hΩ i⟩) (braidLift_mem_braidedPairs V hR.flip_inv t)
        ha')
  have h := momentMatrix_mul_braidLift D V t
  rw [hφ, hψ] at h
  rw [commute_iff_eq, ← (entriesOf_scalar_mul _ _ ξ).1, ← (entriesOf_scalar_mul _ _ ξ).2, h]

/-- **The quantum traces of the boundary matrix are invariant.** -/
theorem act_entriesOf_momentMatrix_trace (h : RestrictedUq G.latticeDatum ℂ q) :
    (moduliAlgebra.action D g).act h (entriesOf (momentMatrix D g V) (LinearMap.trace ℂ V.obj.V ∘ₗ
        LinearMap.mulLeft ℂ (V.obj.ρ (.K G.latticeDatum ℂ q (-G.twoRhoCoweight))))) =
      Coalgebra.counit (R := ℂ) h • entriesOf (momentMatrix D g V) (LinearMap.trace ℂ V.obj.V ∘ₗ
        LinearMap.mulLeft ℂ (V.obj.ρ (.K G.latticeDatum ℂ q (-G.twoRhoCoweight)))) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Free ℂ V.obj.V := V.property.2
  have hw := RestrictedUq.isPivotalElem_K (R := G.latticeDatum) ℂ q G.twoRhoCoweight
    G.twoRhoCoweight_root
  rw [(isInvariantMatrix_momentMatrix D g V).act_entriesOf_eq, ← RestrictedUq.antipode_K,
    trace_mulLeft_comp_conjMap hw, map_smul]

end FurtherNotions.ModuliAlgebra

end
