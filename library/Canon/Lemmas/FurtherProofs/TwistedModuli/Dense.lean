/-
Families that generate a dense subgroup modulo the centre are adjoint-irreducible.
-/
import Canon.Lemmas.MasbaumReid.UnitaryConjugationSpan
import Canon.Lemmas.QuantumRep.SUnCentraliser
import Canon.Lemmas.FurtherProofs.TwistedModuli.AdjointIrreducible

/-!
# Dense families of special unitary matrices

A family of special unitary matrices that lies in no proper closed subgroup containing the centre
is adjoint-irreducible: its conjugations leave no subspace of the trace-free matrices invariant.

## Main results

* `TwistedModuli.isAdjointIrreducible_of_dense`
-/

open Matrix QuantumRep.SUn MasbaumReid

namespace TwistedModuli

variable {r : ℕ}

/-- Unitary conjugations leave no subspace of the trace-free matrices invariant. -/
theorem isAdjointIrreducible_unitaryGroup (hr : 2 ≤ r) :
    IsAdjointIrreducible fun U : unitaryGroup (Fin r) ℂ => U.1 := by
  intro W hW hW0
  have h1 : ∀ f ∈ conjSpan r, ∀ A ∈ W, f A ∈ W := fun f hf A hA => by
    induction hf using Submodule.span_induction with
    | zero => exact W.zero_mem
    | add f f' _ _ h h' => exact W.add_mem h h'
    | smul c f _ h => exact W.smul_mem c h
    | mem f hf =>
      obtain ⟨U, rfl⟩ := hf
      exact hW U A hA
  have h2 {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.trace = 0) : tracelessPart r A = A := by
    simp [tracelessPart, hA]
  refine or_iff_not_imp_left.2 fun h B hB => ?_
  obtain ⟨A, hA, hA0⟩ := W.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨k, l, hkl⟩ : ∃ k l, A k l ≠ 0 := by
    by_contra! h3
    exact hA0 (Matrix.ext h3)
  have h3 (i j : Fin r) : tracelessPart r (Matrix.single i j 1) ∈ W := by
    have h4 := h1 _ (smulRight_mem_span_conj hr k l i j) A hA
    simp only [LinearMap.smulRight_apply, LinearMap.comp_apply, h2 (hW0 A hA),
      entryLinearMap_apply] at h4
    exact (W.smul_mem_iff hkl).1 h4
  rw [← h2 hB, matrix_eq_sum_single B, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_sum]
  refine sum_mem fun j _ => ?_
  rw [← mul_one (B i j), ← smul_eq_mul, ← smul_single, map_smul]
  exact W.smul_mem _ (h3 i j)

/-- The special unitary matrices that conjugate a space of matrices onto itself. -/
def conjStabilizer (W : Submodule ℂ (Matrix (Fin r) (Fin r) ℂ)) :
    Subgroup (specialUnitaryGroup (Fin r) ℂ) where
  carrier := {u | ∀ A ∈ W, u.1 * A * star u.1 ∈ W ∧ star u.1 * A * u.1 ∈ W}
  one_mem' A hA := by simpa using hA
  mul_mem' {u v} hu hv A hA := by
    have h1 := (hu _ (hv A hA).1).1
    have h2 := (hv _ (hu A hA).2).2
    simp only [← mul_assoc] at h1 h2
    simpa only [Submonoid.coe_mul, StarMul.star_mul, ← mul_assoc] using ⟨h1, h2⟩
  inv_mem' {u} hu A hA := by
    change star u.1 * A * star (star u.1) ∈ W ∧ star (star u.1) * A * star u.1 ∈ W
    rw [star_star]
    exact (hu A hA).symm

theorem isClosed_conjStabilizer (W : Submodule ℂ (Matrix (Fin r) (Fin r) ℂ)) :
    IsClosed (conjStabilizer W : Set (specialUnitaryGroup (Fin r) ℂ)) := by
  have hW : IsClosed (W : Set (Matrix (Fin r) (Fin r) ℂ)) := W.closed_of_finiteDimensional
  have h : (conjStabilizer W : Set (specialUnitaryGroup (Fin r) ℂ)) =
      ⋂ A ∈ W, {u | u.1 * A * star u.1 ∈ W} ∩ {u | star u.1 * A * u.1 ∈ W} := by
    ext u
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  refine isClosed_biInter fun A _ => (hW.preimage ?_).inter (hW.preimage ?_)
  · exact (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star
  · exact (continuous_subtype_val.star.mul continuous_const).mul continuous_subtype_val

/-- **A family that lies in no proper closed subgroup with the centre is adjoint-irreducible.** -/
theorem isAdjointIrreducible_of_dense {X : Type*} (hr : 2 ≤ r)
    {σ : X → specialUnitaryGroup (Fin r) ℂ}
    (h : ∀ H : Subgroup (specialUnitaryGroup (Fin r) ℂ),
      IsClosed (H : Set (specialUnitaryGroup (Fin r) ℂ)) → Subgroup.center _ ≤ H →
        (∀ x, σ x ∈ H) → H = ⊤) :
    IsAdjointIrreducible fun x => (σ x).1 := by
  intro W hW hW0
  have hr0 : 0 < r := by omega
  have h1 := h (conjStabilizer W) (isClosed_conjStabilizer W) (fun u hu A hA => ?_)
    fun x A hA => ⟨hW x A hA, ?_⟩
  · refine isAdjointIrreducible_unitaryGroup hr W (fun U A hA => ?_) hW0
    obtain ⟨c, hc, hc'⟩ := exists_smul_mem_specialUnitaryGroup hr0 U.2
    have h2 := ((h1 ▸ Subgroup.mem_top _ : (⟨_, hc'⟩ : specialUnitaryGroup (Fin r) ℂ) ∈
      conjStabilizer W) A hA).1
    rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul] at h2
    exact (W.smul_mem_iff (mul_ne_zero hc (star_ne_zero.2 hc))).1 h2
  · have h2 : u.1 = u.1 ⟨0, hr0⟩ ⟨0, hr0⟩ • 1 := eq_smul_one_of_commute_unitary hr0 fun U hU => by
      obtain ⟨c, hc, hc'⟩ := exists_smul_mem_specialUnitaryGroup hr0 hU
      have h3 := congrArg Subtype.val (Subgroup.mem_center_iff.1 hu ⟨_, hc'⟩)
      rw [Submonoid.coe_mul, Submonoid.coe_mul, smul_mul_assoc, mul_smul_comm] at h3
      exact smul_right_injective _ hc h3
    have h3 : u.1 * A = A * u.1 := by
      rw [h2, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    have h4 : star u.1 * A * u.1 = A := by
      rw [mul_assoc, ← h3, ← mul_assoc, mem_unitaryGroup_iff'.1 u.2.1, one_mul]
    rw [h3, mul_assoc, mem_unitaryGroup_iff.1 u.2.1, mul_one, h4]
    exact ⟨hA, hA⟩
  · have h2 (B : Matrix (Fin r) (Fin r) ℂ) :
        star (σ x).1 * ((σ x).1 * B * star (σ x).1) * (σ x).1 = B := by
      have hu := mem_unitaryGroup_iff'.1 (σ x).2.1
      rw [← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
    let f : W →ₗ[ℂ] W :=
      { toFun := fun B => ⟨(σ x).1 * B.1 * star (σ x).1, hW x B B.2⟩
        map_add' := fun B C => Subtype.ext (by simp [mul_add, add_mul])
        map_smul' := fun c B => Subtype.ext (by simp) }
    have hf : Function.Injective f := fun B C hBC => Subtype.ext <| by
      have h3 : (σ x).1 * B.1 * star (σ x).1 = (σ x).1 * C.1 * star (σ x).1 :=
        congrArg Subtype.val hBC
      rw [← h2 B, h3, h2]
    obtain ⟨B, hB⟩ := LinearMap.injective_iff_surjective.1 hf ⟨A, hA⟩
    have h3 : (σ x).1 * B.1 * star (σ x).1 = A := congrArg Subtype.val hB
    rw [← h3, h2]
    exact B.2

end TwistedModuli
