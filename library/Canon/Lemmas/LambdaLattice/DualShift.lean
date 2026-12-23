import Canon.LambdaLattice.Dual
import Canon.Lemmas.LambdaLattice.Shift
import Canon.Lemmas.LambdaLattice.ToCommutingSquares

/-!
# The dual of the dual of a tracial λ-lattice

A tracial λ-lattice is carried by its 2-shift onto itself two steps up, so it is the dual of its
dual: `CommutingSquareLattice.IsDual.symm_of_tracial`.
-/

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The 2-shift carries the trace-preserving expectation onto `A i j` to that onto
`A (i + 2) (j + 2)`. -/
theorem shift_cond (i j : ℕ) (x : 𝔄) :
    L.shift (L.cond i j x) = L.cond (i + 2) (j + 2) (L.shift x) := by
  refine (L.cond_eq_of_tr_mul_eq (shift_mem (L.cond_mem i j x)) fun z hz => ?_).symm
  obtain ⟨w, hw, rfl⟩ := exists_shift_eq hz
  rw [← shift_mul, ← shift_mul, tr_shift, tr_shift]
  exact L.tr_cond_mul i j x w hw

end LambdaLattice

namespace CommutingSquareLattice.IsDual

open LambdaLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- **The dual of the dual.** A tracial λ-lattice is the dual of each of its duals. -/
theorem symm_of_tracial {L : LambdaLattice 𝔄} {L' : CommutingSquareLattice 𝔅}
    (h : L.toCommutingSquareLattice.IsDual L') : L'.IsDual L.toCommutingSquareLattice := by
  obtain ⟨ψ, hψ, hmem, hsurj, he, hR, hE⟩ := h
  have hex : ∀ x, ∃ y, ψ y = L.shift x := fun x => by
    obtain ⟨n, hn⟩ := L.exists_mem_alg x
    exact hsurj 1 (n + 1) _ (shift_mem hn)
  choose f hf using hex
  let θ : 𝔄 →⋆ₐ[ℂ] 𝔅 :=
    { toFun := f
      map_one' := hψ (by rw [hf, map_one, shift_one])
      map_mul' := fun x y => hψ (by rw [map_mul, hf, hf, hf, shift_mul])
      map_zero' := hψ (by rw [hf, map_zero, shift_zero])
      map_add' := fun x y => hψ (by rw [map_add, hf, hf, hf, shift_add])
      commutes' := fun c => hψ (by rw [hf, shift_algebraMap, AlgHomClass.commutes])
      map_star' := fun x => hψ (by rw [map_star, hf, hf, shift_star]) }
  have hθ : ∀ x, ψ (θ x) = L.shift x := hf
  refine ⟨θ, fun x y hxy => shift_injective (L := L) (by rw [← hθ, ← hθ, hxy]), fun i j x => ?_,
    fun i j y hy => ?_, fun j hj => hψ ?_, fun i j x y hxy => hψ ?_, fun i j x y hxy => hψ ?_⟩
  · rw [hmem, hθ]
    exact shift_mem_iff.symm
  · obtain ⟨x, -, hx⟩ := exists_shift_eq ((hmem (i + 1) (j + 1) y).1 hy)
    exact ⟨x, hψ (by rw [hθ, hx])⟩
  · rw [hθ, he (j + 1) (by omega)]
    exact shift_e hj
  · rw [hθ, hR (i + 1) (j + 1) y ⟨L.shift x, shift_mem x.2⟩ (by rw [← hxy, hθ])]
    exact shift_cond (L := L) i j x
  · rw [hθ, hE (i + 1) (j + 1) y ⟨L.shift x, shift_mem x.2⟩ (by rw [← hxy, hθ])]
    exact shift_cond (L := L) (i + 1) j x

end CommutingSquareLattice.IsDual
