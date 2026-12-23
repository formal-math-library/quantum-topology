import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.WittenVolume.SU2Mass
import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Slice

/-!
# Irreducible tuples in `SU(2)` and representations with central centraliser

A tuple of matrices in `SU(2)` is irreducible, in the sense of
`Canon.CharacterVariety.IsIrreducibleTuple`, when only zero in the Lie algebra `su(2)` commutes with
its members.  A representation of a group belongs to the official `Goldman.centralLocus` when only
the centre of the target commutes with its values.  A tuple that lists the values of a
representation on generators is irreducible exactly when the representation is in that locus.

## Main results

* `Published2.Links.CharacterVariety.isIrreducibleTuple_comp_iff`: for any group with generators.
* `Published2.Links.CharacterVariety.isIrreducibleTuple_iff`: for any tuple, as a representation of
  a free group.
-/

open Canon.CharacterVariety Matrix

namespace Published2.Links.CharacterVariety

variable {ι : Type*}

/-- **Irreducible tuples and the central locus.**  Let `a` be generators of the group `π`.  The
values on `a` of a representation of `π` in `SU(2)` form an irreducible tuple exactly when the
centraliser of the representation is the centre of `SU(2)`. -/
theorem isIrreducibleTuple_comp_iff {π : Type*} [Group π] {a : ι → π}
    (ha : Subgroup.closure (Set.range a) = ⊤) (φ : π →* specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducibleTuple (fun p => φ (a p)) ↔
      φ ∈ Goldman.centralLocus π (specialUnitaryGroup (Fin 2) ℂ) := by
  constructor
  · intro h k hk
    have hc : ∀ γ, k * φ γ = φ γ * k := fun γ =>
      mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun hk γ)
    have hr := suTwo_eq_re_add k
    have h0 := h _ (isSUTwoMatrix_ofCoords (toCoords (k : Matrix (Fin 2) (Fin 2) ℂ))) fun p => by
      rw [eq_sub_of_add_eq' hr.symm, sub_mul, mul_sub, smul_one_mul, mul_smul_one]
      exact congrArg (· - _) (congrArg Subtype.val (hc (a p)))
    rw [h0, add_zero] at hr
    refine Subgroup.mem_center_iff.2 fun l => Subtype.ext ?_
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hr, smul_one_mul, mul_smul_one]
  · intro h X hX hc
    obtain ⟨ε, hε, hs⟩ : ∃ ε : ℝ, 0 < ε ∧ ∑ i, (ε • toCoords X) i ^ 2 ≤ 1 := by
      have hS : 0 ≤ ∑ i, toCoords X i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      refine ⟨(1 + ∑ i, toCoords X i ^ 2)⁻¹, by positivity, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [inv_pow, inv_mul_le_one₀ (by positivity)]
      nlinarith
    have hk : (nearOne (ε • toCoords X) : Matrix (Fin 2) (Fin 2) ℂ) =
        nearOneRe (ε • toCoords X) • 1 + ε • X := by
      rw [coe_nearOne hs, nearOneMatrix, ofCoords_smul, hX.ofCoords_toCoords]
    have hcen := h (nearOne (ε • toCoords X)) (MonoidHom.eq_of_eqOn_dense ha ?_)
    · have h1 := toCoords_nearOneMatrix (ε • toCoords X)
      rw [← coe_nearOne hs] at h1
      have h2 : toCoords (nearOne (ε • toCoords X) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
        rcases SU2Rep.mem_center_su2_iff.1 hcen with h | h <;> rw [h] <;> ext i <;> fin_cases i <;>
          simp [toCoords]
      exact hX.eq_zero ((smul_eq_zero.1 (h1.symm.trans h2)).resolve_left hε.ne')
    · rintro _ ⟨p, rfl⟩
      refine mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)
      rw [Submonoid.coe_mul, Submonoid.coe_mul, hk, add_mul, mul_add, smul_one_mul, mul_smul_one,
        smul_mul_assoc, mul_smul_comm, hc]

/-- **Irreducible tuples as representations of free groups.**  A tuple in `SU(2)` is irreducible
exactly when the representation of the free group with these values on the generators has the centre
of `SU(2)` as its centraliser. -/
theorem isIrreducibleTuple_iff (A : ι → specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducibleTuple A ↔
      FreeGroup.lift A ∈ Goldman.centralLocus (FreeGroup ι) (specialUnitaryGroup (Fin 2) ℂ) := by
  rw [← isIrreducibleTuple_comp_iff (FreeGroup.closure_range_of ι)]
  simp

end Published2.Links.CharacterVariety
