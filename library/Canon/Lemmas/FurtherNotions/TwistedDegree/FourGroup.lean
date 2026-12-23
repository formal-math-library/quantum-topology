/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PauliMatrices
import Canon.Lemmas.FurtherNotions.RepresentationClass.Ring

/-!
# The representation ring of the four-group

The four-group `{±1} × {±1}` has four sign characters.  Their multiplicities in a virtual
representation are integers, so the representation ring is free on them.

## Main results

* `FurtherNotions.TwistedDegree.nonempty_addEquiv_representationRing`: the ring is free of rank four.
-/

open KTheory KTheory.CompactOperatorBundle Matrix

noncomputable section

namespace FurtherNotions.TwistedDegree

/-- The four sign characters of the four-group. -/
def signCharacter (s : Fin 2 × Fin 2) : ℤˣ × ℤˣ →* ℂ where
  toFun g := ((g.1 : ℤ) : ℂ) ^ (s.1 : ℕ) * ((g.2 : ℤ) : ℂ) ^ (s.2 : ℕ)
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Int.cast_mul, mul_pow]
    ring

/-- The sign characters are orthogonal. -/
theorem sum_signCharacter_mul (s t : Fin 2 × Fin 2) :
    ∑ g, signCharacter s g * signCharacter t g = if s = t then 4 else 0 := by
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := rfl
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  rw [Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [signCharacter, hu]

/-- The elements of the four-group are told apart by the sign characters. -/
theorem sum_signCharacter_mul' (g h : ℤˣ × ℤˣ) :
    ∑ s, signCharacter s g * signCharacter s h = if g = h then 4 else 0 := by
  obtain ⟨a, b⟩ := g
  obtain ⟨c, d⟩ := h
  rw [Fintype.sum_prod_type]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> rcases Int.units_eq_one_or d with rfl | rfl <;>
    norm_num [signCharacter, Fin.sum_univ_two]

/-- The multiplicity of a sign character in a virtual representation is an integer. -/
theorem exists_sum_signCharacter_eq (s : Fin 2 × Fin 2)
    (x : equivariantK0 (1 : ℤˣ × ℤˣ →* (ℂ →ₐ[ℂ] ℂ))) :
    ∃ n : ℤ, ∑ g, signCharacter s g * equivariantK0.character g x = 4 * n := by
  have key (P : EquivariantIdempotent (1 : ℤˣ × ℤˣ →* (ℂ →ₐ[ℂ] ℂ))) : ∃ n : ℤ,
      ∑ g, signCharacter s g * equivariantK0.character g (equivariantK0.of P) = 4 * n := by
    let π := (4⁻¹ : ℂ) • ∑ g, signCharacter s g • P.rep g
    have hsum (g : ℤˣ × ℤˣ) : (signCharacter s g • P.rep g) * ∑ h, signCharacter s h • P.rep h =
        ∑ h, signCharacter s h • P.rep h := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
      rw [smul_mul_smul_comm, ← map_mul, ← map_mul]
      rfl
    have hπ : IsIdempotentElem π := by
      rw [IsIdempotentElem, smul_mul_smul_comm, Finset.sum_mul,
        Finset.sum_congr rfl fun g _ => hsum g, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul]
      refine congrArg (· • _) ?_
      norm_num [Fintype.card_prod]
    have hc : Commute π P.matrix := Commute.smul_left (Commute.sum_left _ _ _ fun g _ =>
      Commute.smul_left (intertwines_trivial_iff.1 P.equivariant g) _) _
    have hlin : IsIdempotentElem (Matrix.toLin' (π * P.matrix)) :=
      (hπ.mul_of_commute hc P.isIdempotentElem).map (Matrix.toLinAlgEquiv' (R := ℂ))
    have h := (LinearMap.IsIdempotentElem.isProj_range _ hlin).trace
    refine ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' (π * P.matrix))), ?_⟩
    rw [Int.cast_natCast, ← h, Matrix.trace_toLin'_eq]
    simp only [π, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
      equivariantK0.character_of, smul_eq_mul]
    ring
  obtain ⟨P, Q, rfl⟩ := exists_eq_of_sub_of x
  obtain ⟨m, hm⟩ := key P
  obtain ⟨n, hn⟩ := key Q
  refine ⟨m - n, ?_⟩
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib, hm, hn]
  push_cast
  ring

/-- The representation ring of the four-group is free on the sign characters. -/
theorem nonempty_addEquiv_representationRing :
    Nonempty ((Fin 2 × Fin 2 → ℤ) ≃+ equivariantK0 (1 : ℤˣ × ℤˣ →* (ℂ →ₐ[ℂ] ℂ))) := by
  let c (s : Fin 2 × Fin 2) : equivariantK0 (1 : ℤˣ × ℤˣ →* (ℂ →ₐ[ℂ] ℂ)) :=
    equivariantK0.of (EquivariantIdempotent.ofRep 1 (characterRep (signCharacter s))
      (continuous_characterRep continuous_of_discreteTopology))
  have hc (s : Fin 2 × Fin 2) (g : ℤˣ × ℤˣ) :
      equivariantK0.character g (c s) = signCharacter s g := by
    rw [equivariantK0.character_of_ofRep, characterRep_apply]
    simp
  let Ψ : (Fin 2 × Fin 2 → ℤ) →+ equivariantK0 (1 : ℤˣ × ℤˣ →* (ℂ →ₐ[ℂ] ℂ)) :=
    { toFun := fun n => ∑ s, n s • c s
      map_zero' := by simp
      map_add' := fun n m => by simp [add_smul, Finset.sum_add_distrib] }
  have hΨ (n : Fin 2 × Fin 2 → ℤ) (g : ℤˣ × ℤˣ) :
      equivariantK0.character g (Ψ n) = ∑ s, n s * signCharacter s g := by
    refine (map_sum (equivariantK0.character g) (fun s => n s • c s) Finset.univ).trans
      (Finset.sum_congr rfl fun s _ => ?_)
    rw [map_zsmul, hc, zsmul_eq_mul]
  have hsum (n : Fin 2 × Fin 2 → ℤ) (t : Fin 2 × Fin 2) :
      ∑ g, signCharacter t g * equivariantK0.character g (Ψ n) = 4 * n t := by
    simp only [hΨ, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h (s : Fin 2 × Fin 2) : ∑ g, signCharacter t g * (n s * signCharacter s g) =
        n s * (if t = s then 4 else 0) := by
      rw [← sum_signCharacter_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  refine ⟨AddEquiv.ofBijective Ψ ⟨(injective_iff_map_eq_zero Ψ).2 fun n hn => funext fun t => ?_,
    fun x => ?_⟩⟩
  · have h := hsum n t
    rw [hn] at h
    simpa using h
  · choose n hn using fun s => exists_sum_signCharacter_eq s x
    refine ⟨n, equivariantK0.eq_of_character_eq fun g => ?_⟩
    refine mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num) ?_
    have h (s : Fin 2 × Fin 2) : 4 * (n s * signCharacter s g) =
        ∑ h, equivariantK0.character h x * (signCharacter s h * signCharacter s g) := by
      rw [← mul_assoc, ← hn, Finset.sum_mul]
      exact Finset.sum_congr rfl fun h _ => by ring
    rw [hΨ, Finset.mul_sum, Finset.sum_congr rfl fun s _ => h s, Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_signCharacter_mul', mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring

end FurtherNotions.TwistedDegree

end
