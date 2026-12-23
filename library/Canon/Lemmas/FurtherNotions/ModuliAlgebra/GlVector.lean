/-
The vector representation of GL_N as an object of Rep_q(GL_N).
-/
import Canon.QuantumGroup.LusztigRep
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FullVector
import Canon.Lemmas.QuantumGroup.ReductiveModels

/-!
# The vector representation of `GL_N` in `Rep_q(GL_N)`

* `FurtherNotions.ModuliAlgebra.glVector N q`: the object `ℂ ^ N`, its basis vectors of the weights
  `ε_a`.
-/

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable (N : ℕ) (q : ℂˣ)

/-- The weights of the vectors of `ℂ ^ N`: the `a`-th basis vector has the weight `ε_a`. -/
abbrev vectorDegree (x : Fin N → ℤ) : Submodule ℂ (Fin N → ℂ) :=
  coordDegree ℂ (fun a : Fin N => (Pi.single a 1 : Fin N → ℤ)) x

variable {N}

/-- A diagonal matrix whose entries depend on the weights multiplies a vector of weight `x`. -/
theorem diagonal_mulVec (c : (Fin N → ℤ) → ℂ) {x : Fin N → ℤ} {v : Fin N → ℂ}
    (hv : v ∈ vectorDegree N x) :
    (Matrix.diagonal fun a => c (Pi.single a 1)).mulVec v = c x • v := by
  funext a
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : (Pi.single a 1 : Fin N → ℤ) = x
  · rw [h]
  · rw [hv a h, mul_zero, mul_zero]

/-- A matrix unit changes the weights. -/
theorem single_mulVec_mem {a b : Fin N} {x y : Fin N → ℤ} {v : Fin N → ℂ}
    (hv : v ∈ vectorDegree N x) (h : y = x + (Pi.single a 1 - Pi.single b 1)) :
    (Matrix.single a b (1 : ℂ)).mulVec v ∈ vectorDegree N y := by
  intro c hc
  rw [Matrix.single_mulVec_eq, one_mul, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs with hca
  · rw [hv b fun hb => hc (by rw [h, ← hb, hca]; abel), zero_mul]
  · rw [mul_zero]

variable (N)

/-- The vector representation as an action on `ℂ ^ N`. -/
abbrev vectorAction : RestrictedUq (gl N).latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ (Fin N → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin N → ℂ)).toAlgHom.comp
    (vectorRep N q)

/-- The action on a vector is multiplication by the matrix of the vector representation. -/
theorem vectorAction_apply (a : RestrictedUq (gl N).latticeDatum ℂ q) (v : Fin N → ℂ) :
    vectorAction N q a v = (vectorRep N q a).mulVec v :=
  rfl

/-- The vector representation of `GL_N`, without its finiteness. -/
abbrev glVectorObj : LusztigRep (gl N) ℂ q where
  V := Fin N → ℂ
  ρ := vectorAction N q
  weight := vectorDegree N
  iSupIndep_weight := iSupIndep_coordDegree ℂ _
  iSup_weight := iSup_coordDegree ℂ _
  K_apply μ x v hv := by
    rw [vectorAction_apply, vectorRep_K]
    exact diagonal_mulVec (fun x => ((q ^ μ x : ℂˣ) : ℂ)) hv
  kBinomial_apply i c t x v hv := by
    rw [vectorAction_apply, vectorRep_kBinomial]
    exact diagonal_mulVec
      (fun x => qBinomialInt (q ^ (gl N).cartan.d i) ((gl N).coroot i x + c) t) hv
  E_mem i r x v hv := by
    rw [vectorAction_apply, vectorRep_E]
    match r with
    | 0 => simpa [eMat] using hv
    | 1 => exact single_mulVec_mem hv (by rw [one_smul]; rfl)
    | r + 2 => simp [eMat]
  F_mem i r x v hv := by
    rw [vectorAction_apply, vectorRep_F]
    match r with
    | 0 => simpa [fMat] using hv
    | 1 => exact single_mulVec_mem hv (by rw [one_smul, sub_eq_add_neg, ← neg_sub]; rfl)
    | r + 2 => simp [fMat]
  finite_E i v := (Set.finite_le_nat 1).subset fun r hr => by
    by_contra h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (not_le.mp h))
    exact hr (by rw [vectorAction_apply, vectorRep_E]; exact Matrix.zero_mulVec v)
  finite_F i v := (Set.finite_le_nat 1).subset fun r hr => by
    by_contra h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (not_le.mp h))
    exact hr (by rw [vectorAction_apply, vectorRep_F]; exact Matrix.zero_mulVec v)

/-- **The vector representation of `GL_N`** in `Rep_q(GL_N)`: the space `ℂ ^ N`, where `E_p` sends
`e_(p + 1)` to `e_p`, `F_p` sends `e_p` to `e_(p + 1)` and `e_a` has the weight `ε_a`. -/
abbrev glVector : FreeLusztigRep (gl N) ℂ q :=
  ⟨glVectorObj N q, inferInstanceAs (Module.Finite ℂ (Fin N → ℂ)),
    inferInstanceAs (Module.Free ℂ (Fin N → ℂ))⟩

end FurtherNotions.ModuliAlgebra

end
