import Canon.Lemmas.KashiwaraVergne.AssociatorTder

/-!
# The operators of a series with the inversion relation

For a series `Φ(A, B)` with constant term `1` and `Φ(B, A) Φ(A, B) = 1`, the operators
`Φ^{i,j,k} = Φ(t^{i,j}, t^{j,k})` on series in `n` variables are invertible, with
`(Φ^{i,j,k})⁻¹ = Φ^{k,j,i}`. No pentagon or hexagon equation is used.

* `KV.assocAut_mul_assocAut_of_subst_mul`: `Φ^{i,j,k} Φ^{k,j,i} = 1 = Φ^{k,j,i} Φ^{i,j,k}`;
* `KV.inverse_assocAut_of_subst_mul`: `Ring.inverse (Φ^{i,j,k}) = Φ^{k,j,i}`;
* `KV.IsDrinfeldAssociator.hasExpansion_opEval`: the value of a Drinfeld associator at two
  tangential derivations `a`, `b` is `1 - [a, b] / 24` up to operators that raise degrees by
  three;
* `KV.eq_zero_of_assocAut_mul_tanExp_mul_eq_one`: the inversion relation excludes a factor
  `e^{μ c}` of the central element `c = t^{1,2} + t^{1,3} + t^{2,3}`.
-/

namespace KV

open Ass

variable {K : Type*} [Field K]

/-- For a series `Φ` with constant term `1` and `Φ(B, A) Φ(A, B) = 1`, the operator `Φ^{k,j,i}`
is a two-sided inverse of `Φ^{i,j,k}`. -/
theorem assocAut_mul_assocAut_of_subst_mul {Φ : Ass K (Fin 2)} (h0 : coeff [] Φ = 1)
    (h1 : subst ![gen 1, gen 0] Φ * Φ = 1) {n : ℕ} (i j k : Fin n) :
    assocAut Φ i j k * assocAut Φ k j i = 1 ∧ assocAut Φ k j i * assocAut Φ i j k = 1 := by
  have hb : (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) =
      fun x => gen ((![1, 0] : Fin 2 → Fin 2) x) := by
    funext x
    fin_cases x <;> rfl
  have hN := raisesDegree_pair (infBraid K n i j) (infBraid K n j k)
  have e : assocAut Φ k j i = assocAut (subst ![gen 1, gen 0] Φ) i j k := by
    unfold assocAut
    rw [hb, opEval_subst_gen, infBraid_comm n k j, infBraid_comm n j i]
    congr 1
    funext x
    fin_cases x <;> rfl
  have h2 := Ass.mul_eq_one_comm_of_coeff_nil h0 h1
  rw [e]
  unfold assocAut
  rw [← opEval_mul hN, ← opEval_mul hN, h1, h2, opEval_one]
  exact ⟨rfl, rfl⟩

/-- For a series `Φ` with constant term `1` and `Φ(B, A) Φ(A, B) = 1`, the inverse of the
operator `Φ^{i,j,k}` is `Φ^{k,j,i}`. -/
theorem inverse_assocAut_of_subst_mul {Φ : Ass K (Fin 2)} (h0 : coeff [] Φ = 1)
    (h1 : subst ![gen 1, gen 0] Φ * Φ = 1) {n : ℕ} (i j k : Fin n) :
    Ring.inverse (assocAut Φ i j k) = assocAut Φ k j i := by
  obtain ⟨h2, h3⟩ := assocAut_mul_assocAut_of_subst_mul h0 h1 i j k
  have hu : IsUnit (assocAut Φ i j k) := ⟨⟨_, _, h2, h3⟩, rfl⟩
  calc Ring.inverse (assocAut Φ i j k)
      = Ring.inverse (assocAut Φ i j k) * (assocAut Φ i j k * assocAut Φ k j i) := by
        rw [h2, mul_one]
    _ = assocAut Φ k j i := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- The value of a Drinfeld associator at two tangential derivations `a` and `b` is
`1 - [a, b] / 24` up to an operator that raises degrees by three. -/
theorem IsDrinfeldAssociator.hasExpansion_opEval [CharZero K] {Φ : Ass K (Fin 2)}
    (h : IsDrinfeldAssociator Φ) {n : ℕ} (a b : Fin n → Ass K (Fin n)) :
    HasExpansion (opEval Φ ![tupleDer a, tupleDer b]) 0
      (-(1 / 24 : K) • (tupleDer a * tupleDer b - tupleDer b * tupleDer a)) := by
  have hA := h.coeff_letter 0
  have hB := h.coeff_letter 1
  have hAB := h.coeff_AB
  have hg := h.1
  have hAA : coeff [0, 0] Φ = 0 := by
    have h1 := hg.coeff_sq 0
    rw [hA, mul_zero] at h1
    linear_combination -(1 / 2 : K) * h1
  have hBB : coeff [1, 1] Φ = 0 := by
    have h1 := hg.coeff_sq 1
    rw [hB, mul_zero] at h1
    linear_combination -(1 / 2 : K) * h1
  have hBA : coeff [1, 0] Φ = -coeff [0, 1] Φ := by
    have h1 := hg.coeff_add_coeff 0 1
    rw [hA, zero_mul] at h1
    linear_combination h1
  have key := hasExpansion_opEval_of_coeff (raisesDegree_pair a b) hg.1 hA hB hAA hBB hBA
  rwa [hAB] at key

/-- The inversion relation excludes a central factor. The element `g = Φ(t^{1,2}, t^{2,3}) e^{μ c}`
of `T_3`, with `c = t^{1,2} + t^{1,3} + t^{2,3}` the central element of the Lie algebra of
infinitesimal braids on three strands and `Φ` a series with constant term `1`, has
`g^{3,2,1} = Φ(t^{3,2}, t^{2,1}) e^{μ c}`; if `g^{1,2,3} g^{3,2,1} = 1` on series in three
variables, then `μ = 0`. In the terms of first order the equation reads
`(α + β) (t^{1,2} + t^{2,3}) + 2 μ c = 0` for the coefficients `α` of `A` and `β` of `B` in `Φ`,
and `t^{1,3}` occurs in `c` only. -/
theorem eq_zero_of_assocAut_mul_tanExp_mul_eq_one [CharZero K] {Φ : Ass K (Fin 2)}
    (h0 : coeff [] Φ = 1) {μ : K}
    (h : assocAut Φ 0 1 2 *
        tanExp (μ • (infBraid K 3 0 1 + infBraid K 3 0 2 + infBraid K 3 1 2)) *
      (assocAut Φ 2 1 0 *
        tanExp (μ • (infBraid K 3 0 1 + infBraid K 3 0 2 + infBraid K 3 1 2))) = 1) :
    μ = 0 := by
  have hΦ := fun i j k : Fin 3 => hasExpansion_opEval
    (raisesDegree_pair (infBraid K 3 i j) (infBraid K 3 j k)) h0
  have hE := hasExpansion_tanExp (μ • (infBraid K 3 0 1 + infBraid K 3 0 2 + infBraid K 3 1 2))
  have hL := ((hΦ 0 1 2).mul hE).mul ((hΦ 2 1 0).mul hE)
  have hR : HasExpansion (1 : Module.End K (Ass K (Fin 3))) 0 0 :=
    ⟨raisesDegreeBy_zero 1, raisesDegreeBy_zero 2, by
      have e : (1 : Module.End K (Ass K (Fin 3))) - (1 + 0 + 0) = 0 :=
        LinearMap.ext fun f => by simp
      rw [e]
      exact raisesDegreeBy_zero 3⟩
  have key := hL.coeff_eq_of_sub_eq_zero hR (sub_eq_zero.mpr h) 0 (w := [0, 2]) (by simp)
  simp [tupleDer_smul, tupleDer_add, tupleDer_gen, infBraid, smul_sub, smul_add,
    coeff_mul_gen, coeff_gen] at key
  exact key

end KV
