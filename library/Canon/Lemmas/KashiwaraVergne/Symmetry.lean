import Canon.Lemmas.KashiwaraVergne.Commutation
import Canon.Lemmas.KashiwaraVergne.PentagonTuple
import Canon.Lemmas.KashiwaraVergne.PentagonUnique
import Canon.Lemmas.KashiwaraVergne.TauTuple
import Canon.Lemmas.KashiwaraVergne.YangBaxter

/-!
# The symmetry of solutions of the Kashiwara–Vergne problem

Propositions 8.5 and 9.2 of Alekseev and Torossian. For a tangential automorphism `F = exp u`
with `F (x + y) = ch(x, y)`, the involution `τ(F) = R F^{2,1} e^{-t/2}` turns the pentagon
solution `Φ_F` into the inverse of `Φ_F^{3,2,1}`; so `τ(F) = F` as soon as `Φ_F` satisfies the
inversion relation `Φ_F^{3,2,1} Φ_F = 1`.

## Main results

* `KV.pentagonSolution_tauTuple_mul`: `Φ_{τ(F)} Φ_F^{3,2,1} = 1`.
* `KV.tau_tanExp_eq`: `τ(F) = F` when `Φ_F^{3,2,1} Φ_F = 1`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K]

/-! ### The computation in a group -/

/-- The computation in the proof of Proposition 8.5 of Alekseev–Torossian, in a group: the
factors `e`, `F`, `R` of `Φ_{τ(F)}` cancel against `Φ_F^{3,2,1}`. -/
private theorem symmetry_aux {G : Type*} [Group G]
    {e1 e2 e3 e4 ec A B C D r12_3 r12 r23 r1_23 r13 P : G}
    (h1 : e1 * e2 = ec) (h2 : e3 * e4 = ec⁻¹) (h3 : Commute e2 r12_3) (h4 : Commute e2 A)
    (h5 : Commute e3 r1_23) (h6 : Commute e3 D) (h7 : Commute r12_3 B) (h8 : r12_3 = r13 * r23)
    (h9 : C * r1_23 * C⁻¹ = r13 * r12) (h10 : r12 * r13 * r23 = r23 * r13 * r12)
    (h11 : P = D⁻¹ * C⁻¹ * B * A) (h12 : Commute ec P) :
    (e1 * A⁻¹ * r12_3⁻¹) * (e2 * B⁻¹ * r12⁻¹) * (r23 * C * e3) * (r1_23 * D * e4) * P = 1 := by
  have k1 : (A⁻¹ * r12_3⁻¹) * e2 = e2 * (A⁻¹ * r12_3⁻¹) :=
    ((h4.inv_right.mul_right h3.inv_right).eq).symm
  have k2 : e3 * (r1_23 * D) = (r1_23 * D) * e3 := (h5.mul_right h6).eq
  have k3 : r12_3⁻¹ * B⁻¹ = B⁻¹ * r12_3⁻¹ := (h7.inv_inv).eq
  have k4 : C * r1_23 = r13 * r12 * C := by rw [← h9]; group
  have k5 : (r13 * r23)⁻¹ * r12⁻¹ * (r23 * r13 * r12) = 1 := by rw [← h10]; group
  have k6 : ec * P⁻¹ = P⁻¹ * ec := (h12.inv_right).eq
  calc (e1 * A⁻¹ * r12_3⁻¹) * (e2 * B⁻¹ * r12⁻¹) * (r23 * C * e3) * (r1_23 * D * e4) * P
      = e1 * ((A⁻¹ * r12_3⁻¹) * e2) * (B⁻¹ * r12⁻¹ * r23 * C) * (e3 * (r1_23 * D)) * e4 * P := by
        group
    _ = e1 * (e2 * (A⁻¹ * r12_3⁻¹)) * (B⁻¹ * r12⁻¹ * r23 * C) * ((r1_23 * D) * e3) * e4 * P := by
        rw [k1, k2]
    _ = (e1 * e2) * A⁻¹ * (r12_3⁻¹ * B⁻¹) * r12⁻¹ * r23 * (C * r1_23) * D * (e3 * e4) * P := by
        group
    _ = ec * A⁻¹ * (B⁻¹ * r12_3⁻¹) * r12⁻¹ * r23 * (r13 * r12 * C) * D * ec⁻¹ * P := by
        rw [h1, h2, k3, k4]
    _ = ec * A⁻¹ * B⁻¹ * ((r13 * r23)⁻¹ * r12⁻¹ * (r23 * r13 * r12)) * C * D * ec⁻¹ * P := by
        rw [h8]; group
    _ = (ec * P⁻¹) * ec⁻¹ * P := by
        rw [k5, h11]; group
    _ = 1 := by
        rw [k6]; group

/-! ### The tuples `t^{12,3}`, `t^{1,2}`, `t^{2,3}`, `t^{1,23}` -/

/-- Substituting the sums of new variables in a generator. -/
private theorem subst_strandSum_gen {m n : ℕ} (s : Fin n → Option (Fin m)) (l : Fin m) :
    subst (strandSum K s) (gen l) = ∑ i, if s i = some l then gen i else 0 := by
  rw [subst_gen_of_coeff_nil (coeff_nil_strandSum s l), strandSum, Finset.sum_filter]

/-- The members of the tuple `ins s a`. -/
private theorem ins_apply_elim {m n : ℕ} (s : Fin n → Option (Fin m))
    (a : Fin m → Ass K (Fin m)) (i : Fin n) :
    ins s a i = (s i).elim 0 fun j => subst (strandSum K s) (a j) :=
  rfl

/-- `t^{12,3} = t^{1,3} + t^{2,3}`. -/
private theorem ins_tTuple_coproduct_left :
    ins ![some 0, some 0, some 1] (tTuple K) = infBraid K 3 0 2 + infBraid K 3 1 2 := by
  funext i
  fin_cases i <;>
    simp [ins_apply_elim, tTuple, subst_strandSum_gen, Fin.sum_univ_three, infBraid]

/-- `t^{1,23} = t^{1,2} + t^{1,3}`. -/
private theorem ins_tTuple_coproduct_right :
    ins ![some 0, some 1, some 1] (tTuple K) = infBraid K 3 0 1 + infBraid K 3 0 2 := by
  funext i
  fin_cases i <;>
    simp [ins_apply_elim, tTuple, subst_strandSum_gen, Fin.sum_univ_three, infBraid]

/-- The tuple `t^{1,2}` in three variables. -/
private theorem ins_tTuple_left :
    ins ![some 0, some 1, none] (tTuple K) = infBraid K 3 0 1 := by
  funext i
  fin_cases i <;>
    simp [ins_apply_elim, tTuple, subst_strandSum_gen, Fin.sum_univ_three, infBraid]

/-- The tuple `t^{2,3}` in three variables. -/
private theorem ins_tTuple_right :
    ins ![none, some 0, some 1] (tTuple K) = infBraid K 3 1 2 := by
  funext i
  fin_cases i <;>
    simp [ins_apply_elim, tTuple, subst_strandSum_gen, Fin.sum_univ_three, infBraid]

/-- The tangential derivation of `t = (y, x)` kills `x + y`. -/
private theorem tupleDer_tTuple_sum : tupleDer (tTuple K) (∑ l, gen l) = 0 := by
  rw [Fin.sum_univ_two, map_add, tupleDer_gen, tupleDer_gen]
  simp [tTuple]

/-! ### Tangential automorphisms as units -/

variable [CharZero K]

/-- The tangential automorphism `exp a`, as a unit of the ring of operators, with inverse
`exp (-a)`. -/
private noncomputable def tanExpUnit {n : ℕ} (a : Fin n → Ass K (Fin n)) :
    (Module.End K (Ass K (Fin n)))ˣ :=
  ⟨tanExp a, tanExp (-a), tanExp_mul_tanExp_neg a, tanExp_neg_mul_tanExp a⟩

/-- The exponentials of commuting tangential derivations commute. -/
private theorem commute_tanExpUnit {n : ℕ} {a b : Fin n → Ass K (Fin n)}
    (h : Commute (tupleDer a) (tupleDer b)) : Commute (tanExpUnit a) (tanExpUnit b) :=
  Units.ext (commute_tanExp_of_commute h).eq

/-- The exponential of a sum of commuting tangential derivations is the product of the
exponentials. -/
private theorem tanExpUnit_add {n : ℕ} {a b : Fin n → Ass K (Fin n)}
    (h : Commute (tupleDer a) (tupleDer b)) : tanExpUnit (a + b) = tanExpUnit a * tanExpUnit b :=
  Units.ext (tanExp_add_of_commute a b h)

/-- `e^{c t^{1,2}}` commutes with `exp (h^{12,3})`. -/
private theorem commute_tanExpUnit_t_left (c : K) (h : Fin 2 → Ass K (Fin 2)) :
    Commute (tanExpUnit (c • ins ![some 0, some 1, none] (tTuple K)))
      (tanExpUnit (ins ![some 0, some 0, some 1] h)) := by
  refine commute_tanExpUnit ?_
  rw [tupleDer_smul]
  refine Commute.smul_left (commute_tupleDer_ins_of_special ![some 0, some 0, some 1]
    ![some 0, some 1, none] 0 (fun i => ?_) tupleDer_tTuple_sum h) c
  fin_cases i <;> simp

/-- `e^{c t^{2,3}}` commutes with `exp (h^{1,23})`. -/
private theorem commute_tanExpUnit_t_right (c : K) (h : Fin 2 → Ass K (Fin 2)) :
    Commute (tanExpUnit (c • ins ![none, some 0, some 1] (tTuple K)))
      (tanExpUnit (ins ![some 0, some 1, some 1] h)) := by
  refine commute_tanExpUnit ?_
  rw [tupleDer_smul]
  refine Commute.smul_left (commute_tupleDer_ins_of_special ![some 0, some 1, some 1]
    ![none, some 0, some 1] 1 (fun i => ?_) tupleDer_tTuple_sum h) c
  fin_cases i <;> simp

/-! ### Propositions 8.5 and 9.2 -/

/-- **Proposition 8.5 of Alekseev–Torossian**: `Φ_{τ(F)} = (Φ_F^{3,2,1})⁻¹` for `F = exp u` with
`F (x + y) = ch(x, y)`, where `Φ_F = exp ψ` with `ψ` special. -/
theorem pentagonSolution_tauTuple_mul {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (hkv : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) {ψ : Fin 3 → Ass K (Fin 3)}
    (hψ : ψ ∈ tder K 3) (h : pentagonSolution u = tanExp ψ)
    (hsp : tupleDer ψ (gen 0 + gen 1 + gen 2) = 0) :
    pentagonSolution (tauTuple u) * tanExp (ins ![some 2, some 1, some 0] ψ) = 1 := by
  -- the exchanged tuple `u^{2,1}` and the composites of maps of strands
  have hA : ins ![some 1, some 1, some 0] u =
      ins ![some 0, some 0, some 1] (ins ![some 1, some 0] u) := by
    rw [ins_ins]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hB : ins ![some 1, some 0, none] u =
      ins ![some 0, some 1, none] (ins ![some 1, some 0] u) := by
    rw [ins_ins]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hD : ins ![some 1, some 0, some 0] u =
      ins ![some 0, some 1, some 1] (ins ![some 1, some 0] u) := by
    rw [ins_ins]
    congr 1
    funext i
    fin_cases i <;> rfl
  -- the factors of `τ(F)^s`
  have hT : ∀ s : Fin 3 → Option (Fin 2), tanExpUnit (ins s (tauTuple u)) =
      tanExpUnit (ins s (rTuple K)) *
        tanExpUnit (ins (fun i => (s i).bind ![some 1, some 0]) u) *
        tanExpUnit (-(1 / 2 : K) • ins s (tTuple K)) :=
    fun s => Units.ext (tanExp_ins_tauTuple s hu)
  have hT1 : tanExpUnit (ins ![some 0, some 0, some 1] (tauTuple u)) =
      tanExpUnit (ins ![some 0, some 0, some 1] (rTuple K)) *
        tanExpUnit (ins ![some 1, some 1, some 0] u) *
        tanExpUnit (-(1 / 2 : K) • ins ![some 0, some 0, some 1] (tTuple K)) := by
    rw [hT]
    congr 3
    funext i
    fin_cases i <;> rfl
  have hT2 : tanExpUnit (ins ![some 0, some 1, none] (tauTuple u)) =
      tanExpUnit (ins ![some 0, some 1, none] (rTuple K)) *
        tanExpUnit (ins ![some 1, some 0, none] u) *
        tanExpUnit (-(1 / 2 : K) • ins ![some 0, some 1, none] (tTuple K)) := by
    rw [hT]
    congr 3
    funext i
    fin_cases i <;> rfl
  have hT3 : tanExpUnit (ins ![none, some 0, some 1] (tauTuple u)) =
      tanExpUnit (ins ![none, some 0, some 1] (rTuple K)) *
        tanExpUnit (ins ![none, some 1, some 0] u) *
        tanExpUnit (-(1 / 2 : K) • ins ![none, some 0, some 1] (tTuple K)) := by
    rw [hT]
    congr 3
    funext i
    fin_cases i <;> rfl
  have hT4 : tanExpUnit (ins ![some 0, some 1, some 1] (tauTuple u)) =
      tanExpUnit (ins ![some 0, some 1, some 1] (rTuple K)) *
        tanExpUnit (ins ![some 1, some 0, some 0] u) *
        tanExpUnit (-(1 / 2 : K) • ins ![some 0, some 1, some 1] (tTuple K)) := by
    rw [hT]
    congr 3
    funext i
    fin_cases i <;> rfl
  -- `Φ_F^{3,2,1}` as a product
  have hψu : ψ = pentTuple u :=
    tanExp_injOn_tder hψ (pentTuple_mem_tder hu) (h.symm.trans (tanExp_pentTuple hu).symm)
  have h11 : tanExpUnit (ins ![some 2, some 1, some 0] ψ) =
      (tanExpUnit (ins ![some 1, some 0, some 0] u))⁻¹ *
        (tanExpUnit (ins ![none, some 1, some 0] u))⁻¹ *
        tanExpUnit (ins ![some 1, some 0, none] u) *
        tanExpUnit (ins ![some 1, some 1, some 0] u) := by
    refine Units.ext ?_
    rw [hψu]
    refine (tanExp_ins_pentTuple ![some 2, some 1, some 0] hu).trans ?_
    have e1 : (fun i => (![some 2, some 1, some 0] i : Option (Fin 3)).bind
        ![some 0, some 0, some 1]) = (![some 1, some 0, some 0] : Fin 3 → Option (Fin 2)) := by
      funext i
      fin_cases i <;> rfl
    have e2 : (fun i => (![some 2, some 1, some 0] i : Option (Fin 3)).bind
        ![some 0, some 1, none]) = (![none, some 1, some 0] : Fin 3 → Option (Fin 2)) := by
      funext i
      fin_cases i <;> rfl
    have e3 : (fun i => (![some 2, some 1, some 0] i : Option (Fin 3)).bind
        ![none, some 0, some 1]) = (![some 1, some 0, none] : Fin 3 → Option (Fin 2)) := by
      funext i
      fin_cases i <;> rfl
    have e4 : (fun i => (![some 2, some 1, some 0] i : Option (Fin 3)).bind
        ![some 0, some 1, some 1]) = (![some 1, some 1, some 0] : Fin 3 → Option (Fin 2)) := by
      funext i
      fin_cases i <;> rfl
    rw [e1, e2, e3, e4]
    rfl
  -- the exponentials of the tuples `t`
  have hc1 : (tanExpUnit (-(1 / 2 : K) • ins ![some 0, some 0, some 1] (tTuple K)))⁻¹ *
      (tanExpUnit (-(1 / 2 : K) • ins ![some 0, some 1, none] (tTuple K)))⁻¹ =
      (tanExpUnit (-(1 / 2 : K) •
        (infBraid K 3 0 1 + infBraid K 3 0 2 + infBraid K 3 1 2)))⁻¹ := by
    rw [← mul_inv_rev, ins_tTuple_coproduct_left, ins_tTuple_left, ← tanExpUnit_add,
      ← smul_add, add_assoc]
    rw [tupleDer_smul, tupleDer_smul]
    exact ((commute_tupleDer_infBraid_add (K := K) (n := 3) (i := 0) (j := 1) (l := 2)
      (by decide) (by decide) (by decide)).smul_left _).smul_right _
  have hc2 : tanExpUnit (-(1 / 2 : K) • ins ![none, some 0, some 1] (tTuple K)) *
      tanExpUnit (-(1 / 2 : K) • ins ![some 0, some 1, some 1] (tTuple K)) =
      ((tanExpUnit (-(1 / 2 : K) •
        (infBraid K 3 0 1 + infBraid K 3 0 2 + infBraid K 3 1 2)))⁻¹)⁻¹ := by
    rw [inv_inv, ins_tTuple_coproduct_right, ins_tTuple_right, ← tanExpUnit_add,
      ← smul_add, add_comm]
    rw [tupleDer_smul, tupleDer_smul]
    have hc := commute_tupleDer_infBraid_add (K := K) (n := 3) (i := 1) (j := 2) (l := 0)
      (by decide) (by decide) (by decide)
    rw [infBraid_comm 3 1 0, infBraid_comm 3 2 0] at hc
    exact (hc.smul_left _).smul_right _
  -- the commutation relations
  have h3 := (commute_tanExpUnit_t_left (-(1 / 2 : K)) (rTuple K)).inv_left
  have h4 := (commute_tanExpUnit_t_left (-(1 / 2 : K)) (ins ![some 1, some 0] u)).inv_left
  rw [← hA] at h4
  have h5 := commute_tanExpUnit_t_right (-(1 / 2 : K)) (rTuple K)
  have h6 := commute_tanExpUnit_t_right (-(1 / 2 : K)) (ins ![some 1, some 0] u)
  rw [← hD] at h6
  have h7 : Commute (tanExpUnit (ins ![some 0, some 0, some 1] (rTuple K)))
      (tanExpUnit (ins ![some 1, some 0, none] u)) := by
    rw [hB]
    exact commute_tanExpUnit (commute_tupleDer_r_coproduct_ins _)
  have h8 : tanExpUnit (ins ![some 0, some 0, some 1] (rTuple K)) =
      tanExpUnit (ins ![some 0, none, some 1] (rTuple K)) *
        tanExpUnit (ins ![none, some 0, some 1] (rTuple K)) :=
    Units.ext tanExp_r_coproduct_left
  have h9 : tanExpUnit (ins ![none, some 1, some 0] u) *
      tanExpUnit (ins ![some 0, some 1, some 1] (rTuple K)) *
      (tanExpUnit (ins ![none, some 1, some 0] u))⁻¹ =
      tanExpUnit (ins ![some 0, none, some 1] (rTuple K)) *
        tanExpUnit (ins ![some 0, some 1, none] (rTuple K)) :=
    Units.ext (tanExp_conj_r_coproduct_right' hkv)
  have h10 : tanExpUnit (ins ![some 0, some 1, none] (rTuple K)) *
      tanExpUnit (ins ![some 0, none, some 1] (rTuple K)) *
      tanExpUnit (ins ![none, some 0, some 1] (rTuple K)) =
      tanExpUnit (ins ![none, some 0, some 1] (rTuple K)) *
        tanExpUnit (ins ![some 0, none, some 1] (rTuple K)) *
        tanExpUnit (ins ![some 0, some 1, none] (rTuple K)) :=
    Units.ext tanExp_r_yangBaxter
  -- `e^{c/2}` commutes with `Φ_F^{3,2,1}`
  have hsp' : tupleDer (ins ![some 2, some 1, some 0] ψ) (gen 0 + gen 1 + gen 2) = 0 := by
    have e0 : subst (strandSum K (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)))
        (gen 0 + gen 1 + gen 2) = (gen 0 + gen 1 + gen 2 : Ass K (Fin 3)) := by
      rw [map_add, map_add, subst_strandSum_gen, subst_strandSum_gen, subst_strandSum_gen]
      simp [Fin.sum_univ_three]
      abel
    have e := tupleDer_ins_subst ![some 2, some 1, some 0] ψ (gen 0 + gen 1 + gen 2)
    rwa [hsp, map_zero, e0] at e
  have h12 : Commute (tanExpUnit (-(1 / 2 : K) •
      (infBraid K 3 0 1 + infBraid K 3 0 2 + infBraid K 3 1 2)))⁻¹
      (tanExpUnit (ins ![some 2, some 1, some 0] ψ)) := by
    refine (commute_tanExpUnit ?_).inv_left
    rw [tupleDer_smul]
    exact (commute_tupleDer_infBraid_sum hsp').smul_left _
  have key := symmetry_aux hc1 hc2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have hunit : (tanExpUnit (ins ![some 0, some 0, some 1] (tauTuple u)))⁻¹ *
      (tanExpUnit (ins ![some 0, some 1, none] (tauTuple u)))⁻¹ *
      tanExpUnit (ins ![none, some 0, some 1] (tauTuple u)) *
      tanExpUnit (ins ![some 0, some 1, some 1] (tauTuple u)) *
      tanExpUnit (ins ![some 2, some 1, some 0] ψ) = 1 := by
    rw [hT1, hT2, hT3, hT4, ← key]
    group
  exact congrArg Units.val hunit

/-- **Proposition 9.2 of Alekseev–Torossian**: if `F = exp u` satisfies `F (x + y) = ch(x, y)`,
agrees with `exp (r / 2)` in degree one, and its pentagon solution `Φ_F = exp ψ`, with `ψ`
special, satisfies the inversion relation `Φ_F^{3,2,1} Φ_F = 1`, then `τ(F) = F`. -/
theorem tau_tanExp_eq {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (h1 : u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2) {ψ : Fin 3 → Ass K (Fin 3)}
    (hψ : ψ ∈ tder K 3) (h : pentagonSolution u = tanExp ψ)
    (hsp : tupleDer ψ (gen 0 + gen 1 + gen 2) = 0)
    (hinv : tanExp (ins ![some 2, some 1, some 0] ψ) * tanExp ψ = 1)
    (hkv : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    tau (tanExp u) = tanExp u := by
  have h85 := pentagonSolution_tauTuple_mul hu hkv hψ h hsp
  have hP : pentagonSolution (tauTuple u) = pentagonSolution u := by
    have e := mul_assoc (pentagonSolution (tauTuple u))
      (tanExp (ins ![some 2, some 1, some 0] ψ)) (tanExp ψ)
    rw [h85, hinv, one_mul, mul_one] at e
    exact e.symm.trans h.symm
  have hd : tauTuple u - u ∈ tupleDegGE K 2 2 := by
    have e : tauTuple u - u =
        (tauTuple u - (2 : K)⁻¹ • rTuple K) - (u - (2 : K)⁻¹ • rTuple K) :=
      (sub_sub_sub_cancel_right _ _ _).symm
    rw [e]
    exact (tupleDegGE K 2 2).sub_mem (tauTuple_sub_mem_tupleDegGE hu h1) h1
  have hτ : tauTuple u = u := eq_of_pentagonSolution_eq (tauTuple_mem_tder hu) hu hd hP
  rw [← tanExp_tauTuple hu, hτ]

end KV
