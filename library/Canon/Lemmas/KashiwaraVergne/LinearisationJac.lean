import Canon.Lemmas.KashiwaraVergne.DufloCocycle
import Canon.Lemmas.KashiwaraVergne.JacNatural
import Canon.Lemmas.KashiwaraVergne.TupleDegree

/-!
# The linearised second Kashiwara–Vergne equation

The second equation of the Kashiwara–Vergne problem, in the form used in the proof of the
theorem of Alekseev and Torossian: the cocycle `j` of a solution is closed for the differential
`KV.chDeltaTwo` with the Campbell–Hausdorff series.

## Main results

* `KV.mk_deltaTwo_divRep_homTuple_sub`: if the cocycle of `exp w` is closed and `w - u` starts
  in degree `n + 1`, then the divergence of the part of degree `n + 1` of `w - u` cancels, under
  the differential `KV.deltaTwo`, the part of degree `n + 1` of the defect of `exp u`.
* `KV.mk_chDeltaTwo_jacRep_eq_zero_of_forall`: the closedness of the cocycle is a closed
  condition for the filtration by the degree.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K]

/-! ### Degrees of `divRep` and of the two differentials -/

/-- The series `divRep a` of a tuple starting in degree `d` starts in degree `d`. -/
private theorem divRep_mem_degreeGE {n d : ℕ} {a : Fin n → Ass K (Fin n)}
    (ha : a ∈ tupleDegGE K n d) : divRep a ∈ degreeGE (gradedPart K (Fin n)) d := by
  rw [divRep_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [mem_degreeGE_iff_coeff]
  intro w hw
  rw [coeff_gen_mul]
  split_ifs with hk
  · rw [coeff_partialDeriv]
    refine mem_degreeGE_iff_coeff.mp (mem_tupleDegGE_iff.mp ha k) _ ?_
    cases w with
    | nil => simp at hk
    | cons x w => simpa using hw
  · rfl

/-- The series `divRep a` of a tuple that is homogeneous of degree `d` is homogeneous of
degree `d`. -/
private theorem divRep_mem_homPart {n d : ℕ} {a : Fin n → Ass K (Fin n)}
    (ha : a ∈ tupleHom K n d) : divRep a ∈ homPart K (Fin n) d := by
  rw [divRep_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [mem_homPart_iff_coeff]
  intro w hw
  rw [coeff_gen_mul]
  split_ifs with hk
  · rw [coeff_partialDeriv]
    refine mem_homPart_iff_coeff.mp (mem_tupleHom_iff.mp ha k) _ ?_
    cases w with
    | nil => simp at hk
    | cons x w => simpa using hw
  · rfl

variable [CharZero K]

/-- The map `chDeltaTwo` keeps starting degrees. -/
private theorem chDeltaTwo_mem_degreeGE {f : Ass K (Fin 2)} {d : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin 2)) d) :
    chDeltaTwo f ∈ degreeGE (gradedPart K (Fin 3)) d := by
  rw [chDeltaTwo_apply]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (subst_mem_degreeGE _ hf)
    (subst_mem_degreeGE _ hf)) (subst_mem_degreeGE _ hf)) (subst_mem_degreeGE _ hf)

/-! ### The linearised equation and the closedness -/

variable {w u : Fin 2 → Ass K (Fin 2)} {n : ℕ}

/-- The linearised second Kashiwara–Vergne equation. -/
theorem mk_deltaTwo_divRep_homTuple_sub (hw : w ∈ tder K 2) (hu : u ∈ tder K 2)
    (h : w - u ∈ tupleDegGE K 2 (n + 1)) (hj : tr.mk (chDeltaTwo (jacRep w)) = 0) :
    tr.mk (deltaTwo (divRep (homTuple (n + 1) (w - u))) +
      homComp (n + 1) (chDeltaTwo (jacRep u))) = 0 := by
  obtain ⟨R, hR, hRe⟩ := exists_jac_sub_eq hw hu (Nat.succ_pos n) h
  have hv : divRep (homTuple (n + 1) (w - u)) ∈ homPart K (Fin 2) (n + 1) :=
    divRep_mem_homPart (homTuple_mem_tupleHom _ _)
  have hR' : R + divRep (w - u - homTuple (n + 1) (w - u)) ∈
      degreeGE (gradedPart K (Fin 2)) (n + 2) :=
    Submodule.add_mem _ hR (divRep_mem_degreeGE (sub_homTuple_mem_tupleDegGE h))
  have h0 : tr.mk (jacRep w - (jacRep u + divRep (homTuple (n + 1) (w - u)) +
      (R + divRep (w - u - homTuple (n + 1) (w - u))))) = 0 := by
    rw [jac_eq_mk_jacRep, jac_eq_mk_jacRep, div_eq_mk_divRep] at hRe
    have e : jacRep w - (jacRep u + divRep (homTuple (n + 1) (w - u)) +
        (R + divRep (w - u - homTuple (n + 1) (w - u)))) =
        jacRep w - jacRep u - (divRep (w - u) + R) := by
      rw [map_sub divRep (w - u)]
      abel
    rw [e, map_sub, map_sub, map_add, hRe, sub_self]
  have h1 := mk_chDeltaTwo_eq_zero h0
  rw [map_sub, map_sub, hj, zero_sub, neg_eq_zero] at h1
  have h2 := tr.mk_homComp_eq_zero h1 (n + 1)
  have h3 : homComp (n + 1) (chDeltaTwo (R + divRep (w - u - homTuple (n + 1) (w - u)))) = 0 :=
    (homComp_mem_degreeGE_iff (Ass.degreeGE_antitone (Nat.le_succ _)
      (chDeltaTwo_mem_degreeGE hR'))).mpr (chDeltaTwo_mem_degreeGE hR')
  have h4 : homComp (n + 1) (chDeltaTwo (divRep (homTuple (n + 1) (w - u)))) =
      deltaTwo (divRep (homTuple (n + 1) (w - u))) := by
    have h5 := chDeltaTwo_sub_deltaTwo_mem_degreeGE (homPart_le_degreeGE _ hv)
    have h6 : homComp (n + 1) (chDeltaTwo (divRep (homTuple (n + 1) (w - u))) -
        deltaTwo (divRep (homTuple (n + 1) (w - u)))) = 0 :=
      (homComp_mem_degreeGE_iff (Ass.degreeGE_antitone (Nat.le_succ _) h5)).mpr h5
    rw [map_sub, sub_eq_zero, homComp_of_mem_homPart (deltaTwo_mem_homPart hv)] at h6
    exact h6
  rw [map_add chDeltaTwo, map_add chDeltaTwo, map_add (homComp (n + 1)),
    map_add (homComp (n + 1)), h3, h4, add_zero] at h2
  rw [add_comm]
  exact h2

/-- The closedness of the cocycle `j` is a closed condition. -/
theorem mk_chDeltaTwo_jacRep_eq_zero_of_forall (hu : u ∈ tder K 2)
    (h : ∀ N : ℕ, ∃ w ∈ tder K 2, u - w ∈ tupleDegGE K 2 (N + 1) ∧
      tr.mk (chDeltaTwo (jacRep w)) = 0) :
    tr.mk (chDeltaTwo (jacRep u)) = 0 := by
  refine tr.mk_eq_zero_of_forall_exists_mem_degreeGE fun N => ?_
  obtain ⟨w, hw, hd, hj⟩ := h N
  obtain ⟨R, hR, hRe⟩ := exists_jac_sub_eq hu hw (Nat.succ_pos N) hd
  have hS : divRep (u - w) + R ∈ degreeGE (gradedPart K (Fin 2)) N :=
    Ass.degreeGE_antitone (Nat.le_succ N) (Submodule.add_mem _ (divRep_mem_degreeGE hd)
      (Ass.degreeGE_antitone (Nat.le_succ _) hR))
  refine ⟨chDeltaTwo (divRep (u - w) + R), chDeltaTwo_mem_degreeGE hS, ?_⟩
  have h0 : tr.mk (jacRep u - jacRep w - (divRep (u - w) + R)) = 0 := by
    rw [jac_eq_mk_jacRep, jac_eq_mk_jacRep, div_eq_mk_divRep] at hRe
    rw [map_sub, map_sub, map_add, hRe, sub_self]
  have h1 := mk_chDeltaTwo_eq_zero h0
  rw [map_sub, map_sub, map_sub, map_sub, hj, sub_zero, sub_eq_zero] at h1
  exact h1

end KV
