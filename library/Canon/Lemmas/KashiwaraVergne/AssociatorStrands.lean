import Canon.Lemmas.KashiwaraVergne.AssociatorTder
import Canon.Lemmas.KashiwaraVergne.TanExpFiltration

/-!
# The elements `Φ^{i,j,k}` of the group of tangential automorphisms

A group-like series in two variables is the exponential `Φ = exp φ(A, B)` of a Lie series, and
Alekseev and Torossian write `Φ(t^{1,2}, t^{2,3})` for the exponential of the tangential derivation
`φ(t^{1,2}, t^{2,3})`, an element of the group `T_3`; `Φ^{i,j,k}` is its image
`exp φ(t^{i,j}, t^{j,k})` for the strands `i`, `j`, `k` among `n`. The operator
`KV.assocAut Φ i j k` is this tangential automorphism: `KV.assocAut_eq_tanExp` and, with the maps
of tangential derivations that put three strands at the places `i`, `j`, `k`,
`KV.assocAut_eq_tanExp_ins`.
-/

open GradedCompletion

namespace KV

open Ass

variable {K : Type*} [Field K] [CharZero K] {Φ : Ass K (Fin 2)} {n : ℕ}

/-- **The element `Φ(t^{i,j}, t^{j,k})` of the group of tangential automorphisms.** For a group-like
series `Φ = exp φ(A, B)` and strands `i ≠ j ≠ k` among `n`, the operator `Φ^{i,j,k}` is the
exponential of the tangential derivation `φ(t^{i,j}, t^{j,k})`, the value of the Lie series `φ` in
the Lie algebra of tangential derivations. -/
theorem assocAut_eq_tanExp (hΦ : IsGroupLike Φ) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) :
    assocAut Φ i j k =
      tanExp (lieEval (GradedCompletion.log Φ) ![infBraid K n i j, infBraid K n j k]) := by
  obtain ⟨h0, hlie⟩ := (isGroupLike_iff_log_mem_lie Φ).1 ((isGroupLike_iff_comul Φ).1 hΦ)
  exact (tanExp_lieEval_log h0 hlie (tder_le_tupleDegGE_one _ (infBraid_mem_tder hij))
    (tder_le_tupleDegGE_one _ (infBraid_mem_tder hjk))).symm

/-- **`Φ^{i,j,k}` is the image of `Φ^{1,2,3}`.** If the element `Φ(t^{1,2}, t^{2,3})` of a
group-like series `Φ` is the exponential of the tangential derivation `φ` in three variables, then
`Φ(t^{i,j}, t^{j,k})` is the exponential of the image of `φ` under the map that puts the strands
`1`, `2`, `3` at the places `i`, `j`, `k` among `n`. -/
theorem assocAut_eq_tanExp_ins (hΦ : IsGroupLike Φ) {φ : Fin 3 → Ass K (Fin 3)} (hφ : φ ∈ tder K 3)
    (h : tanExp φ = assocAut Φ 0 1 2) {s : Fin 3 → Fin n} {p : Fin n → Option (Fin 3)}
    (hp : ∀ i l, p i = some l ↔ s l = i) :
    assocAut Φ (s 0) (s 1) (s 2) = tanExp (ins p φ) := by
  have hs : Function.Injective s := fun a b hab =>
    Option.some_injective _ (((hp _ _).2 hab.symm).symm.trans ((hp _ _).2 rfl)).symm
  have e : ∀ a b, ins p (infBraid K 3 a b) = infBraid K n (s a) (s b) := fun a b => by
    rw [ins_infBraid]
    funext i
    have hsum : ∀ l, strandSum K p l = gen (s l) := fun l => by
      simp only [strandSum, hp, eq_comm (a := s l), Finset.filter_eq', Finset.mem_univ, if_true,
        Finset.sum_singleton]
    simp only [hp, hsum, infBraid, eq_comm (b := i)]
  obtain ⟨h0, hlie⟩ := (isGroupLike_iff_log_mem_lie Φ).1 ((isGroupLike_iff_comul Φ).1 hΦ)
  have hφ' : φ = lieEval (GradedCompletion.log Φ) ![infBraid K 3 0 1, infBraid K 3 1 2] := by
    refine tanExp_injOn_tder hφ (lieEval_mem_tder _ fun y => ?_) ?_
    · match y with
      | 0 => exact infBraid_mem_tder (by decide)
      | 1 => exact infBraid_mem_tder (by decide)
    · rw [h, assocAut_eq_tanExp hΦ (by decide) (by decide)]
  rw [assocAut_eq_tanExp hΦ (hs.ne (by decide)) (hs.ne (by decide)), hφ', ins_lieEval_pair, e, e]

end KV
