/-
The tangential divergence under conjugation by an automorphism.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.DivergenceAdjoint
import Canon.Lemmas.GoldmanTuraev.Algebra.ExtraDegree

/-!
# The divergence of a conjugated derivation

The cocycle identity integrates: pulled back by `exp u`, the tangential divergence of the
conjugate of `w` differs from that of `w` by the value of `w` on the integral of the divergence
of `u`.  For a tuple of Lie series this integral is the action of the Jacobian on `T`.

## Main results

* `GoldmanTuraev.pairClass_tanExp_tdivLift_adTuple`: the transformation rule.
* `GoldmanTuraev.pairClass_tanExp_tdivLift_of_mem_lie`: the rule with the Jacobian.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- A linear map that keeps starting degrees goes into the sum of a sequence of series. -/
theorem map_assSum {X Y : Type*} {L : Ass K X →ₗ[K] Ass K Y}
    (hL : ∀ m, ∀ f ∈ degreeGE (gradedPart K X) m, L f ∈ degreeGE (gradedPart K Y) m)
    {s : ℕ → Ass K X} (hs : ∀ m, s m ∈ degreeGE (gradedPart K X) m) :
    L (Ass.sum s) = Ass.sum fun m => L (s m) := by
  refine Ass.eq_of_forall_sub_mem_degreeGE fun N => ?_
  have h1 := hL N _ (Ass.sum_sub_partial_mem_degreeGE hs N)
  have h2 := Ass.sum_sub_partial_mem_degreeGE (fun m => hL m _ (hs m)) N
  rw [map_sub, map_sum] at h1
  simpa using Submodule.sub_mem _ h1 h2

/-- Series linear in `T` with one pair of classes keep one pair of classes under the powers of the
derivation of a tuple. -/
theorem pairClass_tupleDer_pow_congr (u : Fin n → Ass K (Fin n)) (i : ℕ)
    {f g : Ass K (Fin (n + 1))} (hf : IsLinearExtra f) (hg : IsLinearExtra g)
    (h : pairClass f = pairClass g) :
    pairClass ((tupleDer (extendTuple u) ^ i) f) = pairClass ((tupleDer (extendTuple u) ^ i) g) := by
  induction i generalizing f g with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply]
    exact ih (hf.tupleDer u) (hg.tupleDer u) (pairClass_tupleDer_congr u hf hg h)

theorem IsLinearExtra.tupleDer_pow (u : Fin n → Ass K (Fin n)) (i : ℕ)
    {f : Ass K (Fin (n + 1))} (hf : IsLinearExtra f) :
    IsLinearExtra ((KV.tupleDer (extendTuple u) ^ i) f) := by
  induction i with
  | zero => simpa using hf
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ih.tupleDer u

/-- The automorphisms of extended tuples keep linearity in `T`. -/
theorem IsLinearExtra.tanExp_extendTuple (u : Fin n → Ass K (Fin n)) {f : Ass K (Fin (n + 1))}
    (hf : IsLinearExtra f) : IsLinearExtra (tanExp (extendTuple u) f) :=
  (HasExtraDegree.ofSum fun m =>
    ((hf.tupleDer_pow u m).hasExtraDegree).smul ((m.factorial : K)⁻¹)).isLinearExtra

theorem pairClass_tanExp_apply (a : Fin (n + 1) → Ass K (Fin (n + 1))) (f : Ass K (Fin (n + 1)))
    (cd : Cycle (Fin n) × Cycle (Fin n)) {N : ℕ} (hN : cd.1.length + cd.2.length + 1 < N) :
    pairClass (tanExp a f) cd =
      ∑ i ∈ range N, (i.factorial : K)⁻¹ * pairClass ((tupleDer a ^ i) f) cd := by
  have h := pairClass_eq_zero_of_mem (tanExp_sub_sum_mem_degreeGE a f N) cd hN
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at h
  rw [h, map_sum, Finset.sum_apply]
  exact sum_congr rfl fun i _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]

/-- Series linear in `T` with one pair of classes keep one pair of classes under the automorphisms
of extended tuples. -/
theorem pairClass_tanExp_congr (u : Fin n → Ass K (Fin n)) {f g : Ass K (Fin (n + 1))}
    (hf : IsLinearExtra f) (hg : IsLinearExtra g) (h : pairClass f = pairClass g) :
    pairClass (tanExp (extendTuple u) f) = pairClass (tanExp (extendTuple u) g) := by
  funext cd
  rw [pairClass_tanExp_apply _ f cd (Nat.lt_succ_self _),
    pairClass_tanExp_apply _ g cd (Nat.lt_succ_self _)]
  exact sum_congr rfl fun i _ => by rw [pairClass_tupleDer_pow_congr u i hf hg h]

theorem tdivLift_mem_degreeGE {u : Fin n → Ass K (Fin n)} {m : ℕ} (hu : u ∈ tupleDegGE K n m) :
    tdivLift u ∈ degreeGE (gradedPart K (Fin (n + 1))) m := by
  rw [tdivLift_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  have hk := doubleDeriv_mem_degreeGE k (mem_tupleDegGE_iff.1 hu k)
  exact Submodule.sub_mem _ (Ass.mul_mem_degreeGE_right _ hk) (Ass.mul_mem_degreeGE_left hk _)

theorem extendTuple_neg (u : Fin n → Ass K (Fin n)) : extendTuple (-u) = -extendTuple u := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [extendTuple_last]
  · simp [extendTuple_castSucc]

theorem bracketTuple_extendTuple (u w : Fin n → Ass K (Fin n)) :
    bracketTuple (extendTuple u) (extendTuple w) = extendTuple (bracketTuple u w) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [bracketTuple_apply, tbr, extendTuple_last]
  · simp [bracketTuple_apply, tbr, extendTuple_castSucc, tupleDer_extendTuple_extend, extend_mul]

/-- The conjugate of extended tuples is the extended conjugate. -/
theorem adTuple_extendTuple {u : Fin n → Ass K (Fin n)} (hu : ∀ k, Ass.coeff [] (u k) = 0)
    (w : Fin n → Ass K (Fin n)) :
    adTuple (extendTuple u) (extendTuple w) = extendTuple (adTuple u w) := by
  have hp : ∀ m : ℕ, (bracketTuple (extendTuple u) ^ m) (extendTuple w) =
      extendTuple ((bracketTuple u ^ m) w) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, bracketTuple_extendTuple, pow_succ',
        Module.End.mul_apply]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [adTuple, hp, extendTuple_last, smul_zero]
    exact map_zero (Ass.sum (K := K))
  · simp only [adTuple, hp, extendTuple_castSucc]
    rw [map_assSum (L := extend) (fun _ _ hf => Ass.subst_mem_degreeGE _ hf) fun m =>
      Submodule.smul_mem _ _ (mem_tupleDegGE_iff.1 (bracketTuple_pow_mem hu w m) j)]
    simp only [map_smul]

variable [CharZero K]

/-- The recursion of the sums weighted by the coefficients of `e^{-s} e^{t}`. -/
theorem succ_smul_sum_antidiagonal {M : Type*} [AddCommGroup M] [Module K M] (G : ℕ → ℕ → M)
    (N : ℕ) :
    ((N : K) + 1) • (∑ p ∈ antidiagonal (N + 1),
        ((-1) ^ p.1 * (p.1.factorial : K)⁻¹ * (p.2.factorial : K)⁻¹) • G p.1 p.2) =
      ∑ p ∈ antidiagonal N, ((-1) ^ p.1 * (p.1.factorial : K)⁻¹ * (p.2.factorial : K)⁻¹) •
        (G p.1 (p.2 + 1) - G (p.1 + 1) p.2) := by
  let c : ℕ → ℕ → K := fun i j => (-1) ^ i * (i.factorial : K)⁻¹ * (j.factorial : K)⁻¹
  have h1 : ∀ i j : ℕ, ((j + 1 : ℕ) : K) * c i (j + 1) = c i j := fun i j => by
    have : (j : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    simp only [c, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  have h2 : ∀ i j : ℕ, ((i + 1 : ℕ) : K) * c (i + 1) j = -c i j := fun i j => by
    have : (i : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero i
    simp only [c, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  have h3 : ((N : K) + 1) • (∑ p ∈ antidiagonal (N + 1), c p.1 p.2 • G p.1 p.2) =
      ∑ p ∈ antidiagonal (N + 1), (((p.2 : K) * c p.1 p.2) • G p.1 p.2 +
        ((p.1 : K) * c p.1 p.2) • G p.1 p.2) := by
    rw [smul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [← add_smul, smul_smul]
    congr 1
    have e : ((p.1 + p.2 : ℕ) : K) = ((N + 1 : ℕ) : K) := by rw [mem_antidiagonal.1 hp]
    push_cast at e
    rw [← e]
    ring
  rw [h3, sum_add_distrib, Nat.sum_antidiagonal_succ', Nat.sum_antidiagonal_succ]
  simp only [h1, h2, Nat.cast_zero, zero_mul, zero_smul, zero_add, neg_smul, sum_neg_distrib,
    smul_sub, sum_sub_distrib]
  rw [← sub_eq_add_neg]

/-- The sums of the conjugates of the derivation of `w` by the powers of that of `u` collapse. -/
theorem sum_antidiagonal_tupleDer_bracketTuple (u w : Fin n → Ass K (Fin n)) (N : ℕ)
    (a : Ass K (Fin (n + 1))) :
    ∑ p ∈ antidiagonal N, ((-1) ^ p.1 * (p.1.factorial : K)⁻¹ * (p.2.factorial : K)⁻¹) •
        (tupleDer (extendTuple u) ^ p.1)
          (tupleDer (extendTuple ((bracketTuple u ^ p.2) w)) a) =
      ((-1) ^ N * (N.factorial : K)⁻¹) •
        tupleDer (extendTuple w) ((tupleDer (extendTuple u) ^ N) a) := by
  induction N generalizing a with
  | zero => simp
  | succ N ih =>
    have hne : (N : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    refine smul_right_injective _ hne ?_
    change ((N : K) + 1) • (∑ p ∈ antidiagonal (N + 1),
        ((-1) ^ p.1 * (p.1.factorial : K)⁻¹ * (p.2.factorial : K)⁻¹) •
          (tupleDer (extendTuple u) ^ p.1)
            (tupleDer (extendTuple ((bracketTuple u ^ p.2) w)) a)) = ((N : K) + 1) • _
    rw [succ_smul_sum_antidiagonal (G := fun i j => (tupleDer (extendTuple u) ^ i)
      (tupleDer (extendTuple ((bracketTuple u ^ j) w)) a))]
    have hstep : ∀ i j : ℕ, (tupleDer (extendTuple u) ^ i)
          (tupleDer (extendTuple ((bracketTuple u ^ (j + 1)) w)) a) -
        (tupleDer (extendTuple u) ^ (i + 1))
          (tupleDer (extendTuple ((bracketTuple u ^ j) w)) a) =
        -(tupleDer (extendTuple u) ^ i)
          (tupleDer (extendTuple ((bracketTuple u ^ j) w)) (tupleDer (extendTuple u) a)) :=
      fun i j => by
      rw [pow_succ' (bracketTuple u), Module.End.mul_apply, ← bracketTuple_extendTuple,
        bracketTuple_apply, tupleDer_tbr, pow_succ, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, Module.End.mul_apply, map_sub, sub_sub_cancel_left]
    simp only [hstep, smul_neg, sum_neg_distrib, ih]
    rw [smul_smul, pow_succ (tupleDer (extendTuple u)), Module.End.mul_apply, ← neg_smul]
    congr 1
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp

/-- The sums of the transported divergences of the iterated brackets, up to pairs of classes. -/
theorem pairClass_sum_antidiagonal_tdivLift (u w : Fin n → Ass K (Fin n)) (N : ℕ) :
    ∑ p ∈ antidiagonal (N + 1), ((-1) ^ p.1 * (p.1.factorial : K)⁻¹ * (p.2.factorial : K)⁻¹) •
        pairClass ((tupleDer (extendTuple u) ^ p.1) (tdivLift ((bracketTuple u ^ p.2) w))) =
      -(((-1) ^ N * ((N + 1).factorial : K)⁻¹) •
        pairClass (tupleDer (extendTuple w) ((tupleDer (extendTuple u) ^ N) (tdivLift u)))) := by
  have hne : (N : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
  refine smul_right_injective _ hne ?_
  change ((N : K) + 1) • (∑ p ∈ antidiagonal (N + 1),
      ((-1) ^ p.1 * (p.1.factorial : K)⁻¹ * (p.2.factorial : K)⁻¹) •
        pairClass ((tupleDer (extendTuple u) ^ p.1) (tdivLift ((bracketTuple u ^ p.2) w)))) =
    ((N : K) + 1) • _
  rw [succ_smul_sum_antidiagonal (G := fun i j =>
    pairClass ((tupleDer (extendTuple u) ^ i) (tdivLift ((bracketTuple u ^ j) w))))]
  have hstep : ∀ i j : ℕ,
      pairClass ((tupleDer (extendTuple u) ^ i) (tdivLift ((bracketTuple u ^ (j + 1)) w))) -
        pairClass ((tupleDer (extendTuple u) ^ (i + 1)) (tdivLift ((bracketTuple u ^ j) w))) =
      -pairClass ((tupleDer (extendTuple u) ^ i)
        (tupleDer (extendTuple ((bracketTuple u ^ j) w)) (tdivLift u))) := fun i j => by
    rw [pow_succ' (bracketTuple u), Module.End.mul_apply,
      pairClass_tupleDer_pow_congr u i (isLinearExtra_tdivLift _)
        (((isLinearExtra_tdivLift _).tupleDer u).sub ((isLinearExtra_tdivLift u).tupleDer _))
        (pairClass_tdivLift_bracketTuple u _),
      map_sub (tupleDer (extendTuple u) ^ i), map_sub, pow_succ, Module.End.mul_apply,
      sub_sub_cancel_left]
  simp only [hstep, smul_neg, sum_neg_distrib]
  rw [← Finset.sum_congr rfl fun p _ => (pairClass (K := K) (n := n)).map_smul _ _, ← map_sum,
    sum_antidiagonal_tupleDer_bracketTuple, map_smul, smul_smul]
  congr 2
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

/-- **Transformation.**  The pull-back by `exp u` of the divergence of the conjugate of `w`. -/
theorem pairClass_tanExp_tdivLift_adTuple {u : Fin n → Ass K (Fin n)}
    (hu : ∀ k, Ass.coeff [] (u k) = 0) (w : Fin n → Ass K (Fin n)) :
    pairClass (tanExp (extendTuple (-u)) (tdivLift (adTuple u w))) =
      pairClass (tdivLift w - tupleDer (extendTuple w) (Ass.sum fun m =>
        ((-1) ^ m * ((m + 1).factorial : K)⁻¹) • (tupleDer (extendTuple u) ^ m) (tdivLift u))) := by
  funext cd
  set N := cd.1.length + cd.2.length + 2 with hN
  have hlt : cd.1.length + cd.2.length + 1 < N := by omega
  let P : ℕ → ℕ → K := fun i j =>
    pairClass ((tupleDer (extendTuple u) ^ i) (tdivLift ((bracketTuple u ^ j) w))) cd
  let F : ℕ → ℕ → K := fun i j =>
    ((-1) ^ i * (i.factorial : K)⁻¹ * (j.factorial : K)⁻¹) * P i j
  have hP : ∀ i j, N ≤ i + j → P i j = 0 := fun i j h =>
    pairClass_eq_zero_of_mem (tupleDer_pow_mem_degreeGE (extendTuple u) i
      (tdivLift_mem_degreeGE (bracketTuple_pow_mem hu w j))) cd (by omega)
  have hA : pairClass (tanExp (extendTuple (-u)) (tdivLift (adTuple u w))) cd =
      ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), F i j := by
    rw [pairClass_tanExp_apply _ _ cd (show cd.1.length + cd.2.length + 1 < N + 1 by omega)]
    refine sum_congr rfl fun i _ => ?_
    have hd := tdivLift_mem_degreeGE (adTuple_sub_sum_mem hu w (N + 1))
    have hd' := pairClass_eq_zero_of_mem (Ass.degreeGE_antitone (Nat.le_add_right _ _)
      (tupleDer_pow_mem_degreeGE (extendTuple u) i hd)) cd
      (show cd.1.length + cd.2.length + 1 < N + 1 by omega)
    rw [map_sub, map_sub, map_sub, Pi.sub_apply, sub_eq_zero] at hd'
    have e : tupleDer (extendTuple (-u)) ^ i = ((-1 : K) ^ i) • tupleDer (extendTuple u) ^ i := by
      rw [extendTuple_neg, tupleDer_neg, ← neg_one_smul K (tupleDer (extendTuple u)), smul_pow]
    rw [e, LinearMap.smul_apply, map_smul, Pi.smul_apply, hd', map_sum, map_sum, map_sum,
      Finset.sum_apply, smul_eq_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    simp only [F, P]
    ring
  have hB : ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), F i j =
      ∑ M ∈ range (N + 1), ∑ p ∈ antidiagonal M, F p.1 p.2 := by
    have h := sum_range_sum_range_sub_sum_diag_mem (⊥ : Submodule K K) F (N + 1) fun i j h => by
      rw [Submodule.mem_bot]
      simp only [F, hP i j (by omega), mul_zero]
    rw [Submodule.mem_bot, sub_eq_zero] at h
    rw [h]
    exact sum_congr rfl fun M _ =>
      (Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p => F p.1 p.2) M).symm
  have hM : ∀ M, ∑ p ∈ antidiagonal (M + 1), F p.1 p.2 = -(((-1) ^ M * ((M + 1).factorial : K)⁻¹) *
      pairClass (tupleDer (extendTuple w)
        ((tupleDer (extendTuple u) ^ M) (tdivLift u))) cd) := fun M => by
    have h := congrFun (pairClass_sum_antidiagonal_tdivLift u w M) cd
    rw [Finset.sum_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [F, P, Pi.smul_apply, smul_eq_mul] using h
  have hs := pairClass_eq_zero_of_mem (tupleDer_mem_degreeGE (extendTuple w)
    (Ass.sum_sub_partial_mem_degreeGE (s := fun m => ((-1) ^ m * ((m + 1).factorial : K)⁻¹) •
        (tupleDer (extendTuple u) ^ m) (tdivLift u))
      (fun m => Submodule.smul_mem _ _ (by
        simpa using tupleDer_pow_mem_degreeGE (extendTuple u) m
          (mem_degreeGE_zero (tdivLift u)))) N)) cd hlt
  rw [map_sub, map_sub, Pi.sub_apply, sub_eq_zero] at hs
  rw [hA, hB, sum_range_succ', sum_congr rfl fun M _ => hM M, sum_neg_distrib, map_sub,
    Pi.sub_apply, hs, map_sum, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
    pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Module.End.one_apply, F, P]
  ring

/-- The series whose class is the Jacobian of `exp u`. -/
abbrev jacobianSeries (u : Fin n → Ass K (Fin n)) : Ass K (Fin n) :=
  Ass.sum fun m => ((m + 1).factorial : K)⁻¹ •
    (tupleDer u ^ m) (∑ k, Ass.gen k * leftDeriv k (u k))

omit [CharZero K] in
/-- The action on `T` commutes with the automorphisms of tuples of Lie series. -/
theorem tanExp_adjointExtra {u : Fin n → Ass K (Fin n)} (hu : ∀ k, u k ∈ lie K (Fin n))
    (b : Ass K (Fin n)) :
    tanExp (extendTuple u) (adjointExtra b) = adjointExtra (tanExp u b) := by
  have hp : ∀ m : ℕ, (tupleDer (extendTuple u) ^ m) (adjointExtra b) =
      adjointExtra ((tupleDer u ^ m) b) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, tupleDer_adjointExtra hu, pow_succ',
        Module.End.mul_apply]
  change Ass.sum (fun m => (m.factorial : K)⁻¹ • (tupleDer (extendTuple u) ^ m) (adjointExtra b)) =
    adjointExtra (Ass.sum fun m => (m.factorial : K)⁻¹ • (tupleDer u ^ m) b)
  rw [map_assSum (fun _ _ hf => adjointExtra_mem_degreeGE hf) fun m => Submodule.smul_mem _ _ (by
    simpa using tupleDer_pow_mem_degreeGE u m (mem_degreeGE_zero b))]
  simp only [hp, map_smul]

omit [CharZero K] in
/-- The pair of classes of the action of the Jacobian, from the tangential divergences. -/
theorem pairClass_adjointExtra_jacobianSeries {u : Fin n → Ass K (Fin n)}
    (hu : ∀ k, u k ∈ lie K (Fin n)) :
    pairClass (Ass.sum fun m => ((m + 1).factorial : K)⁻¹ •
      (tupleDer (extendTuple u) ^ m) (tdivLift u)) = -pairClass (adjointExtra (jacobianSeries u)) := by
  set D := ∑ k, Ass.gen k * leftDeriv k (u k)
  have h : pairClass (tdivLift u) = pairClass (-adjointExtra D) := by
    rw [map_neg]
    exact pairClass_tdivLift_of_mem_lie hu
  have hp : ∀ m : ℕ, (tupleDer (extendTuple u) ^ m) (adjointExtra D) =
      adjointExtra ((tupleDer u ^ m) D) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, tupleDer_adjointExtra hu, pow_succ',
        Module.End.mul_apply]
  have hneg : IsLinearExtra (-adjointExtra D) := by
    simpa using (isLinearExtra_adjointExtra D).smul (-1 : K)
  funext cd
  have h1 := pairClass_eq_zero_of_mem (Ass.sum_sub_partial_mem_degreeGE
    (s := fun m => ((m + 1).factorial : K)⁻¹ • (tupleDer (extendTuple u) ^ m) (tdivLift u))
    (fun m => Submodule.smul_mem _ _ (by
      simpa using tupleDer_pow_mem_degreeGE (extendTuple u) m (mem_degreeGE_zero (tdivLift u))))
    (cd.1.length + cd.2.length + 2)) cd (by omega)
  have h2 := pairClass_eq_zero_of_mem (adjointExtra_mem_degreeGE (Ass.sum_sub_partial_mem_degreeGE
    (s := fun m => ((m + 1).factorial : K)⁻¹ • (tupleDer u ^ m) D)
    (fun m => Submodule.smul_mem _ _ (by
      simpa using tupleDer_pow_mem_degreeGE u m (mem_degreeGE_zero D)))
    (cd.1.length + cd.2.length + 2))) cd (by omega)
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at h1
  rw [map_sub, map_sub, Pi.sub_apply, sub_eq_zero] at h2
  rw [Pi.neg_apply, h1, h2, ← Pi.neg_apply, ← map_neg, map_sum, map_sum, ← sum_neg_distrib,
    map_sum]
  refine congrFun (sum_congr rfl fun m _ => ?_) cd
  rw [map_smul, map_smul, pairClass_tupleDer_pow_congr u m (isLinearExtra_tdivLift u) hneg h,
    map_neg (tupleDer (extendTuple u) ^ m), hp, map_neg, map_neg, map_smul, smul_neg]

/-- **Transformation for tuples of Lie series.**  The pull-back by `exp u` of the divergence is
the divergence of the pulled back derivation plus its value on the action of the pulled back
Jacobian. -/
theorem pairClass_tanExp_tdivLift_of_mem_lie {u : Fin n → Ass K (Fin n)}
    (hu : ∀ k, u k ∈ lie K (Fin n)) (v : Fin n → Ass K (Fin n)) :
    pairClass (tanExp (extendTuple (-u)) (tdivLift v)) =
      pairClass (tdivLift (adTuple (-u) v) + tupleDer (extendTuple (adTuple (-u) v))
        (adjointExtra (tanExp (-u) (jacobianSeries u)))) := by
  have hu0 : ∀ k, Ass.coeff [] ((-u) k) = 0 := fun k => by
    rw [Pi.neg_apply, map_neg, coeff_nil_of_mem_lie (hu k), neg_zero]
  have hnu : ∀ k, (-u) k ∈ lie K (Fin n) := fun k => (lie K (Fin n)).neg_mem (hu k)
  set a : Ass K (Fin (n + 1)) := Ass.sum fun m =>
    ((m + 1).factorial : K)⁻¹ • (tupleDer (extendTuple u) ^ m) (tdivLift u) with ha
  set R := adjointExtra (jacobianSeries u)
  have hR : IsLinearExtra R := isLinearExtra_adjointExtra _
  have halin : IsLinearExtra a := (HasExtraDegree.ofSum fun m =>
    (((isLinearExtra_tdivLift u).tupleDer_pow u m).hasExtraDegree).smul _).isLinearExtra
  have hW : pairClass (tupleDer (extendTuple v) a) = -pairClass (tupleDer (extendTuple v) R) := by
    rw [← map_neg, ← map_neg (tupleDer (extendTuple v))]
    refine pairClass_tupleDer_congr v halin (by simpa using hR.smul (-1 : K)) ?_
    rw [map_neg]
    exact pairClass_adjointExtra_jacobianSeries hu
  have h := pairClass_tanExp_tdivLift_adTuple hu0 v
  rw [neg_neg] at h
  have e : (fun m => ((-1) ^ m * ((m + 1).factorial : K)⁻¹) •
      (tupleDer (extendTuple (-u)) ^ m) (tdivLift (-u))) =
      -fun m => ((m + 1).factorial : K)⁻¹ • (tupleDer (extendTuple u) ^ m) (tdivLift u) := by
    funext m
    rw [extendTuple_neg, tupleDer_neg, ← neg_one_smul K (tupleDer (extendTuple u)), smul_pow,
      LinearMap.smul_apply, map_neg, map_neg, smul_smul, smul_neg, Pi.neg_apply, mul_right_comm,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [e, map_neg, ← ha, map_neg, sub_neg_eq_add, map_add, hW, ← sub_eq_add_neg, ← map_sub] at h
  have h' := pairClass_tanExp_congr (-u) ((isLinearExtra_tdivLift _).tanExp_extendTuple u)
    ((isLinearExtra_tdivLift v).sub (hR.tupleDer v)) h
  have hinv : tanExp (extendTuple (-u)) (tanExp (extendTuple u) (tdivLift (adTuple (-u) v))) =
      tdivLift (adTuple (-u) v) := by
    rw [extendTuple_neg, ← Module.End.mul_apply, tanExp_neg_mul_tanExp]
    rfl
  have hconj : tanExp (extendTuple (-u)) (tupleDer (extendTuple v) R) =
      tupleDer (extendTuple (adTuple (-u) v)) (adjointExtra (tanExp (-u) (jacobianSeries u))) := by
    rw [← adTuple_extendTuple hu0, ← tupleDer_adTuple_tanExp (coeff_nil_extendTuple hu0),
      tanExp_adjointExtra hnu]
  rw [hinv, map_sub, hconj, map_sub] at h'
  rw [map_add, h', sub_add_cancel]

end GoldmanTuraev

end
