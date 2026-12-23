/-
Conjugators of tangential automorphisms of Lie tuples, and tuples with given conjugators.
-/
import Canon.Lemmas.KashiwaraVergne.TanConj
import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.KashiwaraVergne.Subst
import Canon.Lemmas.KashiwaraVergne.TanExpFiltration
import Canon.Lemmas.RingTheory.GradedCompletionExpDiff

/-!
# Tangential automorphisms with given conjugators

For a tuple `a` of Lie series the series `G = exp L (1)`, `L f = u f + a_k f`, with
`exp u (x_k) = G⁻¹ x_k G` is the exponential of a Lie series: writing `exp L` as
`exp Λ(u, a_k) ∘ exp u` for the Lie series `Λ = ch(z + w, -z)`, the operator `Λ(u, a_k)` is the
left multiplication by a Lie series.  As `G` differs from `1 + a_k` in degrees above that of
`a_k`, every family of exponentials of Lie series is the family of conjugators of one tuple of
Lie series.

## Main results

* `KV.exists_conjExp_one_eq_exp`: the conjugator of a tuple of Lie series is group-like.
* `KV.exists_forall_conjExp_one_eq_exp`: every family of Lie series is reached.
* `KV.exists_tanExp_gen_eq_exp_conj`: the tangential automorphism with given conjugators.
-/

open GradedCompletion (degreeGE component)
open FreeAlgebra (gradedPart)

noncomputable section

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {n : ℕ}

/-- The derivation and the left multiplication whose sum is `L`. -/
def conjParts (a : Fin n → Ass K (Fin n)) (k : Fin n) : Fin 2 → Module.End K (Ass K (Fin n)) :=
  ![tupleDer a, LinearMap.mulLeft K (a k)]

/-- Both parts raise degrees. -/
theorem raisesDegree_conjParts (a : Fin n → Ass K (Fin n)) {k : Fin n}
    (hk : coeff [] (a k) = 0) (y : Fin 2) : RaisesDegree (conjParts a k y) := by
  fin_cases y
  · exact raisesDegree_tupleDer a
  · intro m f hf
    have h := mul_mem_degreeGE (mem_degreeGE_one_iff.2 hk) hf
    rw [add_comm] at h
    exact h

/-- A Lie polynomial in the two parts is a multiple of the derivation plus the left
multiplication by a Lie series. -/
theorem lift_conjParts_of_mem_lieSpan {a : Fin n → Ass K (Fin n)}
    (ha : ∀ i, a i ∈ lie K (Fin n)) (k : Fin n) {p : FreeAlgebra K (Fin 2)}
    (hp : p ∈ LieSubalgebra.lieSpan K (FreeAlgebra K (Fin 2)) (Set.range (FreeAlgebra.ι K))) :
    FreeAlgebra.lift K (conjParts a k) p 1 ∈ lie K (Fin n) ∧
      ∀ f, FreeAlgebra.lift K (conjParts a k) p f =
        coeff [0] (FreeAlgebra.lift K (gen : Fin 2 → Ass K (Fin 2)) p) • tupleDer a f +
          FreeAlgebra.lift K (conjParts a k) p 1 * f := by
  induction hp using LieSubalgebra.lieSpan_induction with
  | mem p hp =>
    obtain ⟨y, rfl⟩ := hp
    fin_cases y
    · exact ⟨by simp [conjParts, tupleDer_one],
        fun f => by simp [conjParts, tupleDer_one, coeff_gen]⟩
    · exact ⟨by simpa [conjParts] using ha k, fun f => by simp [conjParts, coeff_gen]⟩
  | zero => exact ⟨by simp, fun f => by simp⟩
  | add p q _ _ hp hq =>
    refine ⟨by rw [map_add, LinearMap.add_apply]; exact (lie K (Fin n)).add_mem hp.1 hq.1,
      fun f => ?_⟩
    simp only [map_add, LinearMap.add_apply, hp.2 f, hq.2 f, add_smul, add_mul]
    abel
  | smul c p _ hp =>
    refine ⟨by rw [map_smul, LinearMap.smul_apply]; exact (lie K (Fin n)).smul_mem c hp.1,
      fun f => ?_⟩
    simp only [map_smul, LinearMap.smul_apply, hp.2 f, smul_add, smul_smul, smul_mul_assoc,
      smul_eq_mul]
  | lie p q hp' hq' hp hq =>
    set P := FreeAlgebra.lift K (conjParts a k) p with hP
    set Q := FreeAlgebra.lift K (conjParts a k) q with hQ
    set cp := coeff [0] (FreeAlgebra.lift K (gen : Fin 2 → Ass K (Fin 2)) p) with hcp
    set cq := coeff [0] (FreeAlgebra.lift K (gen : Fin 2 → Ass K (Fin 2)) q) with hcq
    set R := cp • tupleDer a (Q 1) - cq • tupleDer a (P 1) + (P 1 * Q 1 - Q 1 * P 1) with hR
    have hlift : FreeAlgebra.lift K (conjParts a k) ⁅p, q⁆ = P * Q - Q * P := by
      rw [Ring.lie_def, map_sub, map_mul, map_mul, hP, hQ]
    have hf : ∀ f, (P * Q - Q * P) f = R * f := fun f => by
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hp.2 (Q f),
        hq.2 (P f), hp.2 f, hq.2 f, hR]
      simp only [map_add, map_smul, tupleDer_mul, mul_add, add_mul, sub_mul, mul_smul_comm,
        smul_mul_assoc, smul_add, smul_smul, mul_assoc, mul_comm cp cq]
      abel
    have h1 : (P * Q - Q * P) 1 = R := (hf 1).trans (mul_one R)
    have hc : coeff [0] (FreeAlgebra.lift K (gen : Fin 2 → Ass K (Fin 2)) ⁅p, q⁆) = 0 := by
      have hd : ∀ {r}, r ∈ LieSubalgebra.lieSpan K (FreeAlgebra K (Fin 2))
          (Set.range (FreeAlgebra.ι K)) →
          FreeAlgebra.lift K (gen : Fin 2 → Ass K (Fin 2)) r ∈ degreeGE (gradedPart K (Fin 2)) 1 :=
        fun hr => lie_le_degreeGE_one (lift_gen_mem_lie hr)
      rw [Ring.lie_def, map_sub, map_mul, map_mul, map_sub,
        mem_degreeGE_iff_coeff.1 (mul_mem_degreeGE (hd hp') (hd hq')) [0] (by simp),
        mem_degreeGE_iff_coeff.1 (mul_mem_degreeGE (hd hq') (hd hp')) [0] (by simp), sub_zero]
    refine ⟨?_, fun f => ?_⟩
    · rw [hlift, h1, hR]
      exact (lie K (Fin n)).add_mem
        ((lie K (Fin n)).sub_mem ((lie K (Fin n)).smul_mem _ (tupleDer_mem_lie ha hq.1))
          ((lie K (Fin n)).smul_mem _ (tupleDer_mem_lie ha hp.1)))
        (mul_sub_mul_mem_lie hp.1 hq.1)
    · rw [hlift, hc, zero_smul, zero_add, h1, hf]

/-- The value at the two parts of a Lie series without the first letter is the left
multiplication by a Lie series. -/
theorem exists_opEval_conjParts_eq_mul {a : Fin n → Ass K (Fin n)}
    (ha : ∀ i, a i ∈ lie K (Fin n)) (k : Fin n) {Λ : Ass K (Fin 2)} (hΛ : Λ ∈ lie K (Fin 2))
    (h0 : coeff [0] Λ = 0) :
    ∃ l ∈ lie K (Fin n), ∀ f, opEval Λ (conjParts a k) f = l * f := by
  have hN := raisesDegree_conjParts a (coeff_nil_of_mem_lie (ha k))
  set T : ℕ → Module.End K (Ass K (Fin n)) :=
    fun d => FreeAlgebra.lift K (conjParts a k) (component (gradedPart K (Fin 2)) d Λ) with hT
  have hTd : ∀ d f, T d f = T d 1 * f := fun d f => by
    obtain ⟨-, h⟩ := lift_conjParts_of_mem_lieSpan ha k (mem_lie_iff.1 hΛ d)
    rw [hT, h f, coeff_lift_gen_component, h0, ite_self, zero_smul, zero_add]
  have hdeg : ∀ d f, T d f ∈ degreeGE (gradedPart K (Fin n)) d := fun d f => by
    have := lift_apply_mem_degreeGE hN (component_mem d Λ) (mem_degreeGE_zero f)
    rwa [zero_add] at this
  refine ⟨Ass.sum fun d => T d 1,
    sum_mem_lie fun d => (lift_conjParts_of_mem_lieSpan ha k (mem_lie_iff.1 hΛ d)).1, fun f => ?_⟩
  rw [opEval_apply hN]
  refine eq_of_forall_sub_mem_degreeGE fun N => ?_
  have h1 := sum_sub_partial_mem_degreeGE (hdeg · f) N
  have h2 := mul_mem_degreeGE_left (sum_sub_partial_mem_degreeGE (hdeg · 1) N) f
  rw [sub_mul, Finset.sum_mul, ← Finset.sum_congr rfl fun d _ => hTd d f] at h2
  have := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at this

variable [CharZero K]

/-- The value of an exponential at operators, up to a degree. -/
theorem opEval_exp_sub_sum_mem_degreeGE {Y : Type*} {N : Y → Module.End K (Ass K (Fin n))}
    (hN : ∀ y, RaisesDegree (N y)) {Φ : Ass K Y} (hΦ : coeff [] Φ = 0) (f : Ass K (Fin n))
    (M : ℕ) :
    opEval (GradedCompletion.exp Φ) N f -
        ∑ j ∈ Finset.range M, (j.factorial : K)⁻¹ • (opEval Φ N ^ j) f ∈
      degreeGE (gradedPart K (Fin n)) M := by
  have hpow : ∀ j, opEval (Φ ^ j) N = opEval Φ N ^ j := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, opEval_one]
    | succ j ih => rw [pow_succ, pow_succ, opEval_mul hN, ih]
  have h := opEval_apply_mem_degreeGE_left (exp_sub_sum_mem_degreeGE hΦ M) hN f
  rw [← opEvalApply_apply hN f, map_sub, map_sum] at h
  simpa only [map_smul, opEvalApply_apply, hpow] using h

/-- **The conjugator of a tuple of Lie series is the exponential of a Lie series.** -/
theorem exists_conjExp_one_eq_exp {a : Fin n → Ass K (Fin n)}
    (ha : ∀ i, a i ∈ lie K (Fin n)) (k : Fin n) :
    ∃ g ∈ lie K (Fin n), conjExp a k 1 = GradedCompletion.exp g := by
  set z : Ass K (Fin 2) := gen 0 with hz
  set w : Ass K (Fin 2) := gen 1 with hw
  have hk := coeff_nil_of_mem_lie (ha k)
  have hN := raisesDegree_conjParts a hk
  have h0 : coeff [] z = 0 := by simp [hz, coeff_gen]
  have h01 : coeff [] (z + w) = 0 := by simp [hz, hw, coeff_gen]
  have hn : coeff [] (-z) = 0 := by rw [map_neg, h0, neg_zero]
  have hzl : z ∈ lie K (Fin 2) := gen_mem_lie 0
  have hΛ : ch (z + w) (-z) ∈ lie K (Fin 2) :=
    ch_mem_lie ((lie K (Fin 2)).add_mem hzl (gen_mem_lie 1)) ((lie K (Fin 2)).neg_mem hzl)
  have hΛ0 : coeff [0] (ch (z + w) (-z)) = 0 := by
    have hmul : ∀ {f g : Ass K (Fin 2)}, coeff [] f = 0 → coeff [] g = 0 →
        coeff [0] (f * g) = 0 := fun hf hg =>
      mem_degreeGE_iff_coeff.1
        (mul_mem_degreeGE (mem_degreeGE_one_iff.2 hf) (mem_degreeGE_one_iff.2 hg)) [0] (by simp)
    rw [coeff_ch_of_length_lt_three h01 hn (by simp), hmul h01 hn, hmul hn h01]
    simp [hz, hw, coeff_gen]
  obtain ⟨l, hl, hl'⟩ := exists_opEval_conjParts_eq_mul ha k hΛ hΛ0
  refine ⟨l, hl, ?_⟩
  have hfac : GradedCompletion.exp (ch (z + w) (-z)) * GradedCompletion.exp z =
      GradedCompletion.exp (z + w) := by
    rw [exp_ch, mul_assoc, exp_neg_mul_exp h0, mul_one]
  have e1 : opEval (GradedCompletion.exp (z + w)) (conjParts a k) 1 = conjExp a k 1 := by
    have hop : opEval (z + w) (conjParts a k) = conjOp a k := by
      rw [hz, hw, opEval_add hN, opEval_gen, opEval_gen]
      rfl
    refine eq_of_forall_sub_mem_degreeGE fun M => ?_
    have h1 := opEval_exp_sub_sum_mem_degreeGE hN h01 1 M
    rw [hop] at h1
    have := Submodule.sub_mem _ h1 (conjExp_sub_sum_mem_degreeGE a hk 1 M)
    rwa [sub_sub_sub_cancel_right] at this
  have e2 : opEval (GradedCompletion.exp z) (conjParts a k) 1 = 1 := by
    have hop : opEval z (conjParts a k) = tupleDer a := by
      rw [hz, opEval_gen]
      rfl
    refine eq_of_forall_sub_mem_degreeGE fun M => ?_
    have h1 := opEval_exp_sub_sum_mem_degreeGE hN h0 1 (M + 1)
    rw [hop, Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
      rw [pow_succ, Module.End.mul_apply, tupleDer_one, map_zero, smul_zero]] at h1
    refine Ass.degreeGE_antitone (Nat.le_succ M) ?_
    simpa using h1
  have hpow : ∀ j, (opEval (ch (z + w) (-z)) (conjParts a k) ^ j) 1 = l ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, hl', pow_succ']
  rw [← e1, ← hfac, opEval_mul hN, Module.End.mul_apply, e2]
  refine eq_of_forall_sub_mem_degreeGE fun M => ?_
  have h1 := opEval_exp_sub_sum_mem_degreeGE hN (coeff_nil_ch (z + w) (-z)) 1 M
  simp only [hpow] at h1
  have := Submodule.sub_mem _ h1 (exp_sub_sum_mem_degreeGE (coeff_nil_of_mem_lie hl) M)
  rwa [sub_sub_sub_cancel_right] at this

omit [CharZero K] in
/-- In the lowest degree the conjugator is linear in the tuple. -/
theorem conjExp_one_sub_sub_mem_degreeGE {a b : Fin n → Ass K (Fin n)}
    (ha : ∀ i, coeff [] (a i) = 0) (hb : ∀ i, coeff [] (b i) = 0) {m : ℕ}
    (h : ∀ i, b i - a i ∈ degreeGE (gradedPart K (Fin n)) m) (k : Fin n) :
    conjExp b k 1 - conjExp a k 1 - (b k - a k) ∈ degreeGE (gradedPart K (Fin n)) (m + 1) := by
  have hone : (1 : Ass K (Fin n)) ∈ degreeGE (gradedPart K (Fin n)) 0 := mem_degreeGE_zero _
  have hstep : ∀ j, (conjOp b k ^ (j + 1)) 1 - (conjOp a k ^ (j + 1)) 1 ∈
      degreeGE (gradedPart K (Fin n)) (m + j) := fun j => by
    induction j with
    | zero => simpa [conjOp, tupleDer_one] using h k
    | succ j ih =>
      set X := (conjOp b k ^ (j + 1)) 1
      set Y := (conjOp a k ^ (j + 1)) 1
      have hY : Y ∈ degreeGE (gradedPart K (Fin n)) (0 + (j + 1)) :=
        conjOp_pow_mem_degreeGE a (ha k) (j + 1) hone
      rw [zero_add] at hY
      have e : conjOp b k X - conjOp a k Y =
          conjOp b k (X - Y) + (tupleDer (b - a) Y + (b k - a k) * Y) := by
        have hadd : tupleDer (b - a) + tupleDer a = tupleDer b := by
          rw [← tupleDer_add, sub_add_cancel]
        have h' := LinearMap.congr_fun hadd Y
        rw [LinearMap.add_apply] at h'
        simp only [conjOp, LinearMap.add_apply, LinearMap.mulLeft_apply, map_sub, ← h', sub_mul]
        abel
      rw [pow_succ' (conjOp b k), pow_succ' (conjOp a k), Module.End.mul_apply,
        Module.End.mul_apply, e]
      refine Submodule.add_mem _ (conjOp_mem_degreeGE_succ b (hb k) ih) (Submodule.add_mem _ ?_ ?_)
      · have := tupleDer_mem_degreeGE_add (b - a) h hY
        rwa [add_comm] at this
      · exact mul_mem_degreeGE (h k) hY
  have h1 := conjExp_sub_sum_mem_degreeGE b (hb k) 1 (m + 2)
  have h2 := conjExp_sub_sum_mem_degreeGE a (ha k) 1 (m + 2)
  have h3 : ∑ j ∈ Finset.range (m + 2), (j.factorial : K)⁻¹ • (conjOp b k ^ j) 1 -
      ∑ j ∈ Finset.range (m + 2), (j.factorial : K)⁻¹ • (conjOp a k ^ j) 1 - (b k - a k) ∈
      degreeGE (gradedPart K (Fin n)) (m + 1) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range_succ']
    have e : ((0 + 1).factorial : K)⁻¹ • (conjOp b k ^ (0 + 1)) 1 -
        ((0 + 1).factorial : K)⁻¹ • (conjOp a k ^ (0 + 1)) 1 = b k - a k := by
      simp [conjOp, tupleDer_one]
    rw [e, pow_zero, pow_zero, sub_self, add_zero, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← smul_sub]
    exact Submodule.smul_mem _ _ (Ass.degreeGE_antitone (by omega) (hstep (j + 1)))
  have := Submodule.add_mem _
    (Ass.degreeGE_antitone (show m + 1 ≤ m + 2 by omega) (Submodule.sub_mem _ h1 h2)) h3
  convert this using 1
  abel

/-- **Every family of exponentials of Lie series is the family of conjugators of a tuple of Lie
series.** -/
theorem exists_forall_conjExp_one_eq_exp (t : Fin n → Ass K (Fin n))
    (ht : ∀ k, t k ∈ lie K (Fin n)) :
    ∃ a : Fin n → Ass K (Fin n), (∀ k, a k ∈ lie K (Fin n)) ∧
      ∀ k, conjExp a k 1 = GradedCompletion.exp (t k) := by
  have H : ∀ a : {a : Fin n → Ass K (Fin n) // ∀ i, a i ∈ lie K (Fin n)}, ∀ k,
      ∃ g ∈ lie K (Fin n), conjExp a.1 k 1 = GradedCompletion.exp g :=
    fun a => exists_conjExp_one_eq_exp a.2
  choose g hg hge using H
  let F : {a : Fin n → Ass K (Fin n) // ∀ i, a i ∈ lie K (Fin n)} →
      {a : Fin n → Ass K (Fin n) // ∀ i, a i ∈ lie K (Fin n)} :=
    fun a => ⟨fun k => a.1 k + (t k - g a k), fun k =>
      (lie K (Fin n)).add_mem (a.2 k) ((lie K (Fin n)).sub_mem (ht k) (hg a k))⟩
  have key : ∀ m, ∀ a b : {a : Fin n → Ass K (Fin n) // ∀ i, a i ∈ lie K (Fin n)},
      b.1 - a.1 ∈ tupleDegGE K n m → (F b).1 - (F a).1 ∈ tupleDegGE K n (m + 1) := by
    intro m a b h
    rw [mem_tupleDegGE_iff] at h ⊢
    simp only [Pi.sub_apply] at h
    intro k
    have hG := conjExp_one_sub_sub_mem_degreeGE (fun i => coeff_nil_of_mem_lie (a.2 i))
      (fun i => coeff_nil_of_mem_lie (b.2 i)) h k
    rw [hge, hge] at hG
    have hcomp : ∀ j ≤ m, g b k - g a k ∈ degreeGE (gradedPart K (Fin n)) j →
        component (gradedPart K (Fin n)) j (g b k - g a k) =
          component (gradedPart K (Fin n)) j (b.1 k - a.1 k) := fun j hj hd => by
      have e := GradedCompletion.component_exp_sub_component_exp
        (lie_le_degreeGE_one (hg b k)) (lie_le_degreeGE_one (hg a k)) hd
      have e2 := mem_degreeGE_iff.1 hG j (by omega)
      rw [map_sub, sub_eq_zero, map_sub, e] at e2
      rw [map_sub, e2]
    have hsmall : ∀ j ≤ m, g b k - g a k ∈ degreeGE (gradedPart K (Fin n)) j := fun j hj => by
      induction j with
      | zero => exact mem_degreeGE_zero _
      | succ j ih =>
        refine mem_degreeGE_iff.2 fun d hd => ?_
        rcases Nat.lt_or_ge d j with hdj | hdj
        · exact mem_degreeGE_iff.1 (ih (by omega)) d hdj
        · obtain rfl : d = j := by omega
          rw [hcomp d (by omega) (ih (by omega))]
          exact mem_degreeGE_iff.1 (h k) d (by omega)
    refine mem_degreeGE_iff.2 fun d hd => ?_
    have e : (F b).1 k - (F a).1 k = (b.1 k - a.1 k) - (g b k - g a k) := by
      simp only [F]
      abel
    rw [Pi.sub_apply, e, map_sub]
    rcases Nat.lt_or_ge d m with hdm | hdm
    · rw [mem_degreeGE_iff.1 (h k) d hdm, mem_degreeGE_iff.1 (hsmall m le_rfl) d hdm, sub_zero]
    · obtain rfl : d = m := by omega
      rw [hcomp d le_rfl (hsmall d le_rfl), sub_self]
  let s : ℕ → {a : Fin n → Ass K (Fin n) // ∀ i, a i ∈ lie K (Fin n)} :=
    fun j => F^[j] ⟨0, fun _ => (lie K (Fin n)).zero_mem⟩
  have hsucc : ∀ j, s (j + 1) = F (s j) := fun j => Function.iterate_succ_apply' F j _
  have hs : ∀ j, (s (j + 1)).1 - (s j).1 ∈ tupleDegGE K n (j + 1) := fun j => by
    induction j with
    | zero =>
      exact mem_tupleDegGE_iff.2 fun k => Submodule.sub_mem _
        (lie_le_degreeGE_one ((s 1).2 k)) (lie_le_degreeGE_one ((s 0).2 k))
    | succ j ih =>
      rw [hsucc (j + 1), hsucc j]
      exact key _ _ _ (hsucc j ▸ ih)
  obtain ⟨a, ha⟩ := exists_tuple_limit (fun j => (s j).1) hs
  have hal : ∀ k, a k ∈ lie K (Fin n) := fun k => mem_lie_iff.2 fun d => by
    have h1 := mem_degreeGE_iff.1 (mem_tupleDegGE_iff.1 (ha d) k) d (Nat.lt_succ_self d)
    rw [Pi.sub_apply, map_sub, sub_eq_zero] at h1
    rw [h1]
    exact mem_lie_iff.1 ((s d).2 k) d
  refine ⟨a, hal, fun k => ?_⟩
  have hfix : (F ⟨a, hal⟩).1 k = a k := eq_of_forall_sub_mem_degreeGE fun N => by
    have h1 := mem_tupleDegGE_iff.1 (key _ (s N) ⟨a, hal⟩ (ha N)) k
    have h2 := mem_tupleDegGE_iff.1 (ha (N + 1)) k
    rw [← hsucc] at h1
    simp only [Pi.sub_apply] at h1 h2
    have h3 := Submodule.sub_mem _ h1 h2
    rw [sub_sub_sub_cancel_right] at h3
    exact Ass.degreeGE_antitone (by omega) h3
  have e : g ⟨a, hal⟩ k = t k := by
    have h' : t k - g ⟨a, hal⟩ k = 0 := add_eq_left.1 hfix
    exact (sub_eq_zero.1 h').symm
  rw [← e]
  exact hge ⟨a, hal⟩ k

/-- **The tangential automorphism with given conjugators**: for Lie series `v_k` a tuple of Lie
series has `exp u (x_k) = e^{v_k} x_k e^{-v_k}` for all `k`. -/
theorem exists_tanExp_gen_eq_exp_conj (v : Fin n → Ass K (Fin n))
    (hv : ∀ k, v k ∈ lie K (Fin n)) :
    ∃ a : Fin n → Ass K (Fin n), (∀ k, a k ∈ lie K (Fin n)) ∧
      ∀ k, tanExp a (gen k) =
        GradedCompletion.exp (v k) * gen k * GradedCompletion.exp (-v k) := by
  obtain ⟨a, ha, h⟩ := exists_forall_conjExp_one_eq_exp (fun k => -v k)
    fun k => (lie K (Fin n)).neg_mem (hv k)
  refine ⟨a, ha, fun k => ?_⟩
  have hk := coeff_nil_of_mem_lie (ha k)
  have hG := conjExp_mul a hk 1 (gen k)
  have hx := conjExp_gen_mul a hk 1
  rw [one_mul] at hG
  rw [mul_one] at hx
  rw [hG, h k] at hx
  rw [mul_assoc, ← hx, ← mul_assoc, exp_mul_exp_neg (coeff_nil_of_mem_lie (hv k)), one_mul]

end KV

end
