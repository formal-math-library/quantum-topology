/-
Operators of order at most two on the sections of the prequantum line bundle are local.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum

/-!
# Operators of order at most two are local

A section that vanishes near a point is its own product with the third power of a function that
vanishes there.

## Main definitions

* `QuantumRep.SUn.IsLocalOperator S D`: the operator `D` on the functions in `S` is local.

## Main results

* `FurtherTheory.Faithful.isLocalOperator_of_hasOrderAtMostTwo`
* `QuantumRep.SUn.QuantumModuli.IsOperatorForm.isLocal`: the values of an operator form are local.
-/

open Filter FlatConnection QuantumRep.SUn Set
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

/-- The operator `D` is local on the functions in `S`: it sends such a function to one that
vanishes at every point near which the function vanishes. -/
def QuantumRep.SUn.IsLocalOperator {P : Type*} [TopologicalSpace P] (S : Set (P → ℂ))
    (D : (P → ℂ) → P → ℂ) : Prop :=
  ∀ s ∈ S, ∀ p : P, (∀ᶠ q in 𝓝 p, s q = 0) → D s p = 0

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}

/-- **Operators of order at most two are local.** -/
theorem isLocalOperator_of_hasOrderAtMostTwo {D : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hD : HasOrderAtMostTwo Q.projIrr Q.IsSmoothFunction (Q.smoothSections k) D) :
    IsLocalOperator (Q.smoothSections k) D := fun s hs p hp => by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hp
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 (moduliDim g n))
    (Q.projIrr p)).mem_iff.1 (exists_projIrr_eq_mem_nhds Q hUo hpU)
  have ha : Q.IsSmoothFunction fun m => 1 - ρ m := contMDiff_const.sub ρ.contMDiff
  have h0 : 1 - ρ (Q.projIrr p) = 0 := sub_eq_zero.2 ρ.eq_one.symm
  have h := hD s hs _ _ _ ha ha ha p h0 h0 h0
  refine (congrFun (congrArg D (funext fun q => ?_)) p).trans h
  by_cases hq : Q.projIrr q ∈ tsupport ρ
  · obtain ⟨q', hq', e⟩ := hρ hq
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff q.1 q'.1).1 (congrArg Subtype.val e.symm)
    rw [← hs.2 c q q' hc, hU q' hq', zero_mul, mul_zero]
  · simp [image_eq_zero_of_notMem_tsupport hq]

end FurtherTheory.Faithful

/-- The values of an operator form are local. -/
theorem QuantumRep.SUn.QuantumModuli.IsOperatorForm.isLocal {g n : ℕ} {d : ZMod n}
    {Q : QuantumModuli g n d} {k : ℕ+} {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}
    (hu : Q.IsOperatorForm k u) (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    IsLocalOperator (Q.smoothSections k) fun s => u (c t) (markingVelocity c t) s :=
  FurtherTheory.Faithful.isLocalOperator_of_hasOrderAtMostTwo (hu.order_le_two c hc t)

end
