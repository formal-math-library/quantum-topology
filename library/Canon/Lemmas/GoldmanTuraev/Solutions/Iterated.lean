/-
Solutions of the Kashiwara–Vergne problem in n letters from a solution in two letters.
-/
import Canon.KashiwaraVergne.AlekseevTorossian
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.GoldmanTuraev.Centre.Duflo
import Canon.Lemmas.GoldmanTuraev.Solutions.Jacobian
import Canon.Lemmas.KashiwaraVergne.AlekseevTorossian
import Canon.Lemmas.KashiwaraVergne.EvenSolution

/-!
# Solutions in `n` letters

For a solution in two letters `G = exp u`, with `G(ch(x, y)) = x + y` and
`j(G) = |a(x) + a(y) - a(x + y)|`, the composite `G^{1,2⋯n} ∘ ⋯ ∘ G^{n-1,n}` is the inverse of a
solution `exp U` of the Kashiwara–Vergne problem in `n` letters, whose Duflo function is
`a(-z)`.

## Main results

* `GoldmanTuraev.exists_isKVSolution_of_eq`: the solution in `n` letters.
* `GoldmanTuraev.exists_isKVSolution_iteratedInverse`: the case of a pair of Alekseev and
  Torossian.
* `GoldmanTuraev.isKVSolution_neg_of_isAlekseevTorossianPair`: the solution in two letters.
* `GoldmanTuraev.eq_of_isAlekseevTorossianPair`: the derivation of a pair is unique.
* `GoldmanTuraev.exists_isAlekseevTorossianPair`: pairs exist over every field of characteristic
  zero.
-/

noncomputable section

open GradedCompletion Finset

namespace KV

variable {K : Type*} [Field K] {n : ℕ}

/-- The letters from the `k`-th on. -/
def tailSet (n k : ℕ) : Finset (Fin n) :=
  univ.filter fun i => k ≤ (i : ℕ)

/-- The members of `tailSet`. -/
@[simp]
theorem mem_tailSet {k : ℕ} {i : Fin n} : i ∈ tailSet n k ↔ k ≤ (i : ℕ) := by
  simp [tailSet]

/-- All letters come from the first on. -/
@[simp]
theorem tailSet_zero : tailSet n 0 = univ := by
  ext i
  simp

/-- The letters from the `k`-th on, by the first of them. -/
theorem tailSet_eq_insert {k : ℕ} (hk : k < n) :
    tailSet n k = insert ⟨k, hk⟩ (tailSet n (k + 1)) := by
  ext i
  simp only [mem_tailSet, mem_insert, Fin.ext_iff]
  omega

/-- The sum of the letters from the `k`-th on. -/
def tailSum (K : Type*) [Field K] (n k : ℕ) : Ass K (Fin n) :=
  ∑ i ∈ tailSet n k, Ass.gen i

/-- The strands of the `k`-th factor: the `k`-th letter, the later letters. -/
def tailStrand (n k : ℕ) : Fin n → Option (Fin 2) :=
  fun j => if (j : ℕ) < k then none else if (j : ℕ) = k then some 0 else some 1

/-- The first letter stands for the `k`-th one. -/
theorem strandSum_tailStrand_zero {k : ℕ} (hk : k < n) :
    strandSum K (tailStrand n k) 0 = Ass.gen ⟨k, hk⟩ := by
  rw [strandSum, show univ.filter (fun i : Fin n => tailStrand n k i = some 0) = {⟨k, hk⟩} from ?_,
    sum_singleton]
  ext i
  simp [tailStrand, Fin.ext_iff]
  omega

/-- The second letter stands for the sum of the later ones. -/
theorem strandSum_tailStrand_one (k : ℕ) :
    strandSum K (tailStrand n k) 1 = tailSum K n (k + 1) := by
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp [tailStrand]
  omega

/-- The sum from the `k`-th letter on, by its first letter. -/
theorem tailSum_eq_add {k : ℕ} (hk : k < n) :
    tailSum K n k = Ass.gen ⟨k, hk⟩ + tailSum K n (k + 1) := by
  rw [tailSum, tailSum, tailSet_eq_insert hk, sum_insert (by simp)]

/-- A filtered algebra map sends the value of a power series to the value. -/
theorem subst_evalSeries {X Y : Type*} (b : X → Ass K Y) (p : PowerSeries K) {f : Ass K X}
    (hf : Ass.coeff [] f = 0) :
    Ass.subst b (Ass.evalSeries p f) = Ass.evalSeries p (Ass.subst b f) :=
  map_evalSeries_of_isFilteredAlgHom (Ass.isFilteredAlgHom_subst b) p hf

variable [CharZero K]

/-- The logarithm of the product of the exponentials of the letters from the `k`-th on. -/
def tailBch (K : Type*) [Field K] [CharZero K] (n k : ℕ) : Ass K (Fin n) :=
  log ((List.ofFn fun i => exp (Ass.gen i : Ass K (Fin n))).drop k).prod

/-- A product of exponentials of letters has constant term `1`. -/
theorem component_zero_tailProd (k : ℕ) :
    component (FreeAlgebra.gradedPart K (Fin n)) 0
      ((List.ofFn fun i => exp (Ass.gen i : Ass K (Fin n))).drop k).prod = 1 := by
  have key : ∀ l : List (Ass K (Fin n)),
      (∀ g ∈ l, component (FreeAlgebra.gradedPart K (Fin n)) 0 g = 1) →
        component (FreeAlgebra.gradedPart K (Fin n)) 0 l.prod = 1 := fun l hl => by
    induction l with
    | nil => rw [List.prod_nil, component_zero_one]
    | cons g l ih =>
      rw [List.prod_cons, component_zero_mul, hl g (List.mem_cons_self ..),
        ih fun h hh => hl h (List.mem_cons_of_mem _ hh), one_mul]
  refine key _ fun g hg => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_drop hg)
  exact component_zero_exp _

/-- The logarithm from the `k`-th letter on, by its first letter. -/
theorem tailBch_eq_ch {k : ℕ} (hk : k < n) :
    tailBch K n k = ch (Ass.gen ⟨k, hk⟩) (tailBch K n (k + 1)) := by
  rw [tailBch, tailBch, ch, exp_log (component_zero_tailProd (k + 1)),
    List.drop_eq_getElem_cons (by simpa using hk), List.prod_cons, List.getElem_ofFn]

/-- The logarithm from the first letter on is the Campbell–Hausdorff series of all the letters. -/
theorem tailBch_zero : tailBch K n 0 = GoldmanTuraev.bchList n :=
  rfl

/-- The logarithm from the last letter on is the letter. -/
theorem tailBch_last {k : ℕ} (hk : k + 1 = n) :
    tailBch K n k = Ass.gen ⟨k, by omega⟩ := by
  have e : tailBch K n (k + 1) = 0 := by
    rw [tailBch, List.drop_eq_nil_iff.2 (by simp; omega), List.prod_nil, log_one]
  rw [tailBch_eq_ch (by omega), e, ch_zero_right (by simp [Ass.coeff_gen])]

/-- The product of the factors from the `k`-th on. -/
def tailOp (n : ℕ) (u : Fin 2 → Ass K (Fin 2)) (k : ℕ) : Module.End K (Ass K (Fin n)) :=
  ((List.ofFn fun i : Fin (n - 1) => tanExp (ins (tailStrand n i) u)).drop k).prod

/-- The product from the first factor on is the composite in `n` letters. -/
theorem tailOp_zero (n : ℕ) (u : Fin 2 → Ass K (Fin 2)) :
    tailOp n u 0 = GoldmanTuraev.iteratedInverse n (-u) := by
  have e : ∀ s : Fin n → Option (Fin 2), -ins s (-u) = ins s u := fun s => by
    funext i
    simp only [Pi.neg_apply, ins]
    rcases s i with - | j
    · simp
    · simp [map_neg]
  simp only [tailOp, List.drop_zero, GoldmanTuraev.iteratedInverse, e]
  rfl

/-- **The product of the factors from the `k`-th on is a tangential automorphism that sends the
logarithm from there on to the sum**, with the Jacobian of the same shape. -/
theorem exists_tailOp {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2) {a : PowerSeries K}
    (hch : tanExp u (ch (Ass.gen 0) (Ass.gen 1)) = Ass.gen 0 + Ass.gen 1)
    (hj : jac u = tr.mk (Ass.evalSeries a (Ass.gen 0) + Ass.evalSeries a (Ass.gen 1) -
      Ass.evalSeries a (Ass.gen 0 + Ass.gen 1))) (j : ℕ) :
    ∀ k, k + j + 1 = n → ∃ W ∈ tder K n, tanExp W = tailOp n u k ∧
      tanExp W (tailBch K n k) = tailSum K n k ∧
      jac W = tr.mk ((∑ i ∈ tailSet n k, Ass.evalSeries a (Ass.gen i)) -
        Ass.evalSeries a (tailSum K n k)) ∧
      ∀ i : Fin n, (i : ℕ) < k → tanExp W (Ass.gen i) = Ass.gen i := by
  have h1 : Ass.coeff [] (Ass.gen 1 : Ass K (Fin 2)) = 0 := by simp [Ass.coeff_gen]
  have h0 : Ass.coeff [] (Ass.gen 0 : Ass K (Fin 2)) = 0 := by simp [Ass.coeff_gen]
  induction j with
  | zero =>
    intro k hk
    have hfil : tailSet n k = {⟨k, by omega⟩} := by
      ext i
      simp only [mem_tailSet, mem_singleton, Fin.ext_iff]
      omega
    refine ⟨0, Submodule.zero_mem _, ?_, ?_, ?_, fun i _ => by rw [tanExp_zero]; rfl⟩
    · rw [tailOp, List.drop_eq_nil_iff.2 (by simp; omega), List.prod_nil, tanExp_zero]
    · rw [tanExp_zero, tailBch_last (by omega), tailSum, hfil, sum_singleton]
      rfl
    · rw [jac_zero, tailSum, hfil, sum_singleton, sum_singleton, sub_self, map_zero]
  | succ j ih =>
    intro k hk
    obtain ⟨W, hW, hop, hbch, hjac, hfix⟩ := ih (k + 1) (by omega)
    set s := tailStrand n k with hs
    have hG := ins_mem_tder s hu
    have hkn : k < n := by omega
    have hmul : tanExp (bch (ins s u) W) = tanExp (ins s u) * tanExp W :=
      tanExp_bch (tder_le_tupleDegGE_one n hG) (tder_le_tupleDegGE_one n hW)
    have hsub : ∀ f : Ass K (Fin 2), tanExp (ins s u) (Ass.subst (strandSum K s) f) =
        Ass.subst (strandSum K s) (tanExp u f) := tanExp_ins_subst s u
    have hx : Ass.subst (strandSum K s) (Ass.gen 0) = Ass.gen ⟨k, hkn⟩ := by
      rw [Ass.subst_gen_of_coeff_nil (coeff_nil_strandSum s 0), strandSum_tailStrand_zero hkn]
    have hy : Ass.subst (strandSum K s) (Ass.gen 1) = tailSum K n (k + 1) := by
      rw [Ass.subst_gen_of_coeff_nil (coeff_nil_strandSum s 1), strandSum_tailStrand_one]
    refine ⟨bch (ins s u) W, bch_mem_tder hG hW, ?_, ?_, ?_, fun i hi => ?_⟩
    · have e : tailOp n u k = tanExp (ins (tailStrand n k) u) * tailOp n u (k + 1) := by
        rw [tailOp, tailOp, List.drop_eq_getElem_cons (by simp; omega), List.prod_cons,
          List.getElem_ofFn]
      rw [hmul, hop, e]
    · rw [hmul, Module.End.mul_apply, tailBch_eq_ch hkn,
        (isFilteredAlgHom_tanExp W).map_ch (by simp [Ass.coeff_gen]) (by
          rw [← Ass.component_zero_eq_zero_iff, tailBch, component_zero_log]),
        hfix ⟨k, hkn⟩ (Nat.lt_succ_self k), hbch, ← hx, ← hy,
        ← (Ass.isFilteredAlgHom_subst _).map_ch h0 h1, hsub, hch, map_add, hx, hy,
        ← tailSum_eq_add hkn]
    · have hfil := tailSet_eq_insert hkn
      have hS : tr.mk (tanExp (ins s u) (Ass.evalSeries a (tailSum K n (k + 1)))) =
          tr.mk (Ass.evalSeries a (tailSum K n (k + 1))) := by
        rw [← hy, ← subst_evalSeries _ a h1, hsub,
          ← tr.map_mk_of_isFilteredAlgHom (Ass.isFilteredAlgHom_subst (strandSum K s)),
          tr.mk_tanExp_evalSeries_gen hu a 1,
          tr.map_mk_of_isFilteredAlgHom (Ass.isFilteredAlgHom_subst (strandSum K s))]
      rw [jac_of_tanExp_eq_mul hG hW (bch_mem_tder hG hW) hmul, hjac, jac_ins, hj,
        tr.map_mk_of_isFilteredAlgHom (Ass.isFilteredAlgHom_subst _),
        tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp _), map_sub (Ass.subst _),
        map_add (Ass.subst _), subst_evalSeries _ a h0, subst_evalSeries _ a h1,
        subst_evalSeries _ a (by rw [map_add, h0, h1, add_zero]), map_add (Ass.subst _), hx, hy,
        ← tailSum_eq_add hkn, hfil, sum_insert (by simp)]
      simp only [map_sub, map_add, map_sum, hS, tr.mk_tanExp_evalSeries_gen hG a]
      abel
    · have hz : tupleDer (ins s u) (Ass.gen i) = 0 := by
        rw [tupleDer_gen, ins_apply_of_eq_none u (if_pos hi), mul_zero, zero_mul, sub_zero]
      rw [hmul, Module.End.mul_apply, hfix i (by omega),
        tanExp_apply_of_tupleDer_eq_zero _ hz]

end KV

namespace GoldmanTuraev

open KV

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- A derivation in two letters that has these two properties gives a solution in `n` letters,
with the Duflo function `a(-z)`. -/
theorem exists_isKVSolution_of_eq (n : ℕ) {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    {a : PowerSeries K} (ha : PowerSeries.constantCoeff a = 0)
    (hch : tanExp u (ch (Ass.gen 0) (Ass.gen 1)) = Ass.gen 0 + Ass.gen 1)
    (hj : jac u = tr.mk (Ass.evalSeries a (Ass.gen 0) + Ass.evalSeries a (Ass.gen 1) -
      Ass.evalSeries a (Ass.gen 0 + Ass.gen 1))) :
    ∃ U ∈ tder K n, tanExp (-U) = iteratedInverse n (-u) ∧ IsKVSolution U ∧
      leftJacobian U = Ass.cyclicClass
        ((∑ i, Ass.evalSeries (PowerSeries.evalNegHom a) (Ass.gen i)) -
          Ass.evalSeries (PowerSeries.evalNegHom a) (bchList n)) := by
  obtain ⟨W, hW, hop, hbch, hjac⟩ : ∃ W ∈ tder K n, tanExp W = iteratedInverse n (-u) ∧
      tanExp W (bchList n) = ∑ i, Ass.gen i ∧
      jac W = tr.mk ((∑ i, Ass.evalSeries a (Ass.gen i)) -
        Ass.evalSeries a (∑ i, Ass.gen i)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, Submodule.zero_mem _, ?_, ?_, ?_⟩
      · rw [tanExp_zero, iteratedInverse]
        rfl
      · simp [bchList, log_one]
      · have e : Ass.evalSeries a (0 : Ass K (Fin 0)) = 0 := by
          refine Ass.ext fun w => ?_
          rw [map_zero, Ass.coeff_evalSeries]
          refine sum_eq_zero fun k _ => ?_
          rcases k with - | k
          · simp [ha]
          · simp [zero_pow]
        rw [jac_zero]
        simp [e]
    · obtain ⟨W, hW, h1, h2, h3, -⟩ := exists_tailOp (n := n) hu hch hj (n - 1) 0 (by omega)
      refine ⟨W, hW, h1.trans (tailOp_zero n u), ?_, ?_⟩
      · simpa [tailBch_zero, tailSum] using h2
      · simpa [tailSum] using h3
  have hneg : -W ∈ tder K n := (tder K n).neg_mem hW
  have hlie : ∀ i, (-W) i ∈ lie K (Fin n) := fun i => (mem_tder_iff.1 hneg i).1
  have hsum : tanExp (-W) (∑ i, Ass.gen i) = bchList n := by
    rw [← hbch]
    exact LinearMap.congr_fun (tanExp_neg_mul_tanExp W) _
  have hB : bchList n ∈ lie K (Fin n) := by
    rw [← hsum]
    exact tanExp_mem_lie hlie (Submodule.sum_mem (lie K (Fin n)).toSubmodule
      fun i _ => gen_mem_lie i)
  have hs0 : Ass.coeff [] (∑ i, Ass.gen i : Ass K (Fin n)) = 0 := by simp [Ass.coeff_gen]
  have hjneg : jac (-W) = tr.mk (Ass.evalSeries a (bchList n) -
      ∑ i, Ass.evalSeries a (Ass.gen i)) := by
    rw [jac_neg_of_mem_tder hW, hjac,
      tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp (-W))]
    simp only [map_sub, map_sum, tr.mk_tanExp_evalSeries_gen hneg a,
      map_evalSeries_of_isFilteredAlgHom (isFilteredAlgHom_tanExp (-W)) a hs0, hsum, neg_sub]
  have hcoeff : ∀ f : Ass K (Fin n), Ass.coeff [] (Ass.evalSeries a f) = 0 := fun f => by
    simp [Ass.coeff_evalSeries, ha]
  have hjacobian : leftJacobian (-W) = Ass.cyclicClass
      ((∑ i, Ass.evalSeries (PowerSeries.evalNegHom a) (Ass.gen i)) -
        Ass.evalSeries (PowerSeries.evalNegHom a) (bchList n)) := by
    rw [leftJacobian_eq_of_jac_eq hlie hjneg (by simp [hcoeff]), ← map_neg]
    refine congrArg _ ?_
    simp only [map_sub, map_sum, Ass.antipode_evalSeries, Ass.antipode_gen,
      Ass.antipode_of_mem_lie hB, evalSeries_apply_neg, neg_sub]
  exact ⟨-W, hneg, by rw [neg_neg, hop],
    ⟨mem_tangentialDerivations_iff.2 hlie, hsum, (hasDufloFunction_iff hlie hsum).2 ⟨_, hjacobian⟩⟩, hjacobian⟩

/-- **The solution in `n` letters of a pair of Alekseev and Torossian.** -/
theorem exists_isKVSolution_iteratedInverse (n : ℕ) {Φ : Ass K (Fin 2)} {u : tder K 2}
    {a : PowerSeries K} (h : IsAlekseevTorossianPair Φ u a) :
    ∃ U ∈ tder K n, tanExp (-U) = iteratedInverse n (-(u : Fin 2 → Ass K (Fin 2))) ∧
      IsKVSolution U := by
  obtain ⟨U, hU, h1, h2, -⟩ := exists_isKVSolution_of_eq n u.2 h.2.2.2.1
    (isDufloFunction_neg_of_conj h.1 h.2.1 h.2.2.1 h.2.2.2.2).1 h.2.2.2.2
  exact ⟨U, hU, h1, h2⟩

/-- **The inverse of the automorphism of a pair of Alekseev and Torossian is a solution** of the
Kashiwara–Vergne problem in two letters. -/
theorem isKVSolution_neg_of_isAlekseevTorossianPair {Φ : Ass K (Fin 2)} {u : tder K 2}
    {a : PowerSeries K} (h : IsAlekseevTorossianPair Φ u a) :
    IsKVSolution (-(u : Fin 2 → Ass K (Fin 2))) := by
  obtain ⟨U, hU, h1, h2⟩ := exists_isKVSolution_iteratedInverse 2 h
  have hs : tailStrand 2 0 = some := by
    funext i
    fin_cases i <;> rfl
  have hgen : strandSum K (some : Fin 2 → Option (Fin 2)) = Ass.gen := by
    funext l
    simp [strandSum, sum_filter]
  have hins : ins (tailStrand 2 0) (u : Fin 2 → Ass K (Fin 2)) = u := by
    funext i
    rw [hs, ins_apply_of_eq_some _ rfl, hgen, Ass.subst_gen_self]
  have hu : -U = u := eq_of_tanExp_gen_eq ((tder K 2).neg_mem hU) u.2 fun i => by
    rw [h1, ← tailOp_zero]
    simp [tailOp, hins]
  rwa [← hu, neg_neg]

/-- The derivation of a pair is determined by the associator. -/
theorem eq_of_isAlekseevTorossianPair {Φ : Ass K (Fin 2)} {u u' : tder K 2}
    {a a' : PowerSeries K} (h : IsAlekseevTorossianPair Φ u a)
    (h' : IsAlekseevTorossianPair Φ u' a') : u = u' := by
  refine Subtype.ext (eq_of_tanExp_gen_eq u.2 u'.2 fun i => ?_)
  fin_cases i
  · exact h.2.1.trans h'.2.1.symm
  · exact h.2.2.1.trans h'.2.2.1.symm

/-- Drinfeld series exist over every field of characteristic zero. -/
theorem exists_isDrinfeldSeries (K : Type*) [Field K] [CharZero K] :
    ∃ Φ : Ass K (Fin 2), Associator.IsDrinfeldSeries Φ :=
  Associator.exists_isDrinfeldAssociator_one_of_algebra K

/-- Every Drinfeld series has a pair of Alekseev and Torossian. -/
theorem exists_isAlekseevTorossianPair {Φ : Ass K (Fin 2)}
    (h : Associator.IsDrinfeldSeries Φ) :
    ∃ (u : tder K 2) (a : PowerSeries K), IsAlekseevTorossianPair Φ u a := by
  obtain ⟨w, a, hw, hx, hy, -, ha, hj⟩ := exists_tder_conj_of_isDrinfeldAssociator_one h
  exact ⟨⟨w, hw⟩, a, h, hx, hy, by
    simpa using PowerSeries.X_pow_dvd_iff.1 ha 0 (by norm_num), hj⟩

end GoldmanTuraev

end
