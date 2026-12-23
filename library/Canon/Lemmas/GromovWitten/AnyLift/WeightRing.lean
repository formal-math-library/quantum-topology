/-
The coefficients of the amplitudes are polynomials in the weights.
-/
import Canon.Lemmas.GromovWitten.AnyLift.TwoSided

/-!
# Polynomials in the weights

If the first weight is rational, all flags on the first axis have rational parameters.  Then the
coefficients of an amplitude with marked points are polynomials in the weights.  So the terms of the
sum over the covers of the resolved conifold have a bounded order at infinity.

## Main definitions

* `GromovWitten.AnyLift.coeffSubring`: the Laurent series with coefficients in a subalgebra.
* `GromovWitten.AnyLift.quotientSubalgebra`: the quotients by powers of one element.

## Main results

* `GromovWitten.AnyLift.markedAmplitude_mem`, `GromovWitten.AnyLift.coverWeight_mem`: the amplitudes
  and the factors of the covers.
* `GromovWitten.AnyLift.exists_pow_mul_coeff_mem`: the terms of the sum over the covers.
-/

noncomputable section

open Finset GraphSum SplitProduct TopologicalVertex TopologicalVertex.HodgeSide
  TopologicalVertex.Continuation

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K] {S : Subalgebra ℚ K} {w : Fin 3 → K}

/-- A triple Hodge integral is a polynomial in the weights. -/
theorem hodgeNumber_mem (hw : ∀ i, w i ∈ S) (g : ℕ) (d : Multiset ℕ) :
    hodgeNumber g d (∏ i, dualHodgePolynomial g (w i)) ∈ S := by
  have h := map_hodgeNumber S.val.toRingHom g d (∏ i, dualHodgePolynomial g (⟨w i, hw i⟩ : S))
  rw [map_prod] at h
  simp only [map_dualHodgePolynomial] at h
  exact h ▸ Subtype.property _

/-- The number of a vertex whose flags have rational parameters. -/
theorem markedNumber_mem (hw : ∀ i, w i ∈ S) (g : ℕ) {m : ℕ} (z : Fin m → ℚ) {k : Multiset ℕ}
    (h : 0 < m + k.card) : markedNumber g w (fun j => (z j : K)) k ∈ S := by
  have := algebraRat.charZero K
  have hq (q : ℚ) : (q : K) ∈ S := eq_ratCast (algebraMap ℚ K) q ▸ S.algebraMap_mem q
  have hW : ∏ i, w i ∈ S := prod_mem fun i _ => hw i
  have hp (n : ℕ) (hn : 0 < n) : (∏ i, w i) ^ ((n : ℤ) - 1) ∈ S := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.cast_add_one, add_sub_cancel_right, zpow_natCast]
    exact pow_mem hW n
  have hz (e : ℕ) (j : Fin m) : ((z j : K)⁻¹) ^ e ∈ S := by
    exact_mod_cast hq ((z j)⁻¹ ^ e)
  have hs (M : ℕ) (k : Multiset ℕ) : ∑ e : Fin m → Fin M, (∏ j, (z j : K)⁻¹ ^ ((e j : ℕ) + 1)) *
      hodgeNumber g (univ.val.map (fun j => (e j : ℕ)) + k)
        (∏ i, dualHodgePolynomial g (w i)) ∈ S :=
    sum_mem fun e _ => mul_mem (prod_mem fun j _ => hz _ j) (hodgeNumber_mem hw g _)
  rw [markedNumber]
  split_ifs with h1 h2
  · subst h1
    rw [flagNumber]
    split_ifs
    · exact prod_mem fun j _ => hq _
    · rw [mul_div_assoc]
      exact mul_mem hW (by exact_mod_cast hq ((∏ j, (z j)⁻¹) / ∑ j, (z j)⁻¹))
    · exact mul_mem (hp m (by simpa using h)) (by simpa using hs (3 * g + m + 1) 0)
  · exact mul_mem hW (prod_mem fun j _ => pow_mem (neg_mem (hq _)) _)
  · exact mul_mem (hp _ h) (hs _ k)

/-- The Laurent series with coefficients in a subalgebra. -/
def coeffSubring (S : Subalgebra ℚ K) : Subring (LaurentSeries K) where
  carrier := {f | ∀ n, f.coeff n ∈ S}
  one_mem' n := by
    rw [HahnSeries.coeff_one]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  zero_mem' _ := S.zero_mem
  add_mem' hf hg n := S.add_mem (hf n) (hg n)
  neg_mem' hf n := S.neg_mem (hf n)
  mul_mem' hf hg n := by
    rw [HahnSeries.coeff_mul]
    exact sum_mem fun x _ => S.mul_mem (hf _) (hg _)

/-- A sum over gatherings lies in every ring that contains the vertices. -/
theorem gatheringSum_mem {R A : Type*} [CommRing R] [Algebra ℚ R] {φ : Multiset A → R}
    (h0 : φ 0 = 0) {T : Subring R} {M : Multiset A} (h : ∀ U ≤ M, φ U ∈ T) :
    gatheringSum φ M ∈ T := by
  induction M using Multiset.strongInductionOn with
  | _ M ih =>
    rcases M.empty_or_exists_mem with rfl | ⟨x, hx⟩
    · rw [gatheringSum_zero]
      exact T.one_mem
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [gatheringSum_cons h0, splitMul]
    refine T.multiset_sum_mem _ fun y hy => ?_
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hy
    obtain rfl := Multiset.mem_antidiagonal.1 hp
    refine T.mul_mem (h _ (Multiset.cons_le_cons _ (Multiset.le_add_right _ _)))
      (ih _ (lt_of_le_of_lt (Multiset.le_add_left _ _) (Multiset.lt_cons_self _ _))
        fun U hU => h U (hU.trans ((Multiset.le_add_left _ _).trans (Multiset.le_cons_self _ _))))

/-- The connected vertex with flags on the first axis. -/
theorem markedSeries_mem (hw : ∀ i, w i ∈ S) {q : ℚ} (h0 : w 0 = q) {M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)}
    (hM : ∀ p, .inl p ∈ M → p.1 = 0) : markedSeries w M ∈ coeffSubring S := by
  have := algebraRat.charZero K
  rw [markedSeries]
  split_ifs with h
  · exact (coeffSubring S).zero_mem
  refine (coeffSubring S).mul_mem (fun n => ?_) fun n => ?_
  · rw [HahnSeries.coeff_single]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_mk]
  split_ifs
  · exact S.zero_mem
  · refine S.mul_mem (pow_mem (neg_mem S.one_mem) _) ?_
    set L := M.filterMap Sum.getLeft? with hL
    have e : (fun j : Fin L.toList.length => flagParameter w L.toList[j]) =
        fun j => ((q / (L.toList[j].2 : ℚ) : ℚ) : K) := funext fun j => by
      have hj : L.toList[j] ∈ L := Multiset.mem_toList.1 (List.getElem_mem _)
      have h1 : L.toList[j].1 = 0 := hM _ (by simpa [hL] using hj)
      rw [flagParameter, h1, h0]
      push_cast
      rfl
    rw [markedVertex, e]
    refine markedNumber_mem hw _ _ ?_
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
    rw [Multiset.length_toList]
    rcases x with y | y
    · exact Nat.add_pos_left (Multiset.card_pos_iff_exists_mem.2 ⟨y, by simpa [hL] using hx⟩) _
    · exact Nat.add_pos_right _ (Multiset.card_pos_iff_exists_mem.2 ⟨y, by simpa using hx⟩)
  · exact S.zero_mem

/-- **The coefficients of an amplitude with flags on the first axis** lie in every ring that
contains the weights. -/
theorem markedAmplitude_mem (hw : ∀ i, w i ∈ S) {q : ℚ} (h0 : w 0 = q) {L : Multiset (Fin 3 × ℕ)}
    (hL : ∀ p ∈ L, p.1 = 0) (k : Multiset ℕ) : markedAmplitude w L k ∈ coeffSubring S :=
  gatheringSum_mem (markedSeries_zero w) fun U hU => markedSeries_mem hw h0 fun p hp =>
    hL p (by simpa using Multiset.mem_of_le hU hp)

/-- The factor of the covers is a polynomial in the weights. -/
theorem coverWeight_mem {a b : K} (ha : a ∈ S) (hb : b ∈ S) (μ : ℕ →₀ ℕ) :
    coverWeight a b μ ∈ S := by
  have := algebraRat.charZero K
  have hq (q : ℚ) : (q : K) ∈ S := eq_ratCast (algebraMap ℚ K) q ▸ S.algebraMap_mem q
  have hf {x : K} (hx : x ∈ S) (m : ℕ) : lineBundleFactor 1 x (-1) m ∈ S := by
    rw [lineBundleFactor, if_neg (by simp)]
    exact prod_mem fun j _ => add_mem hx (by simpa using hq (j / m))
  refine prod_mem fun j _ => S.mul_mem (S.algebraMap_mem _) (pow_mem (neg_mem ?_) _)
  refine S.mul_mem (S.mul_mem ?_ (hf ha _)) (hf hb _)
  have h := hq (((j + 1 : ℕ) : ℚ)⁻¹ * ((-1) ^ (j + 1) * ((j + 1 : ℕ) : ℚ) ^ (2 * (j + 1)) /
    (((j + 1).factorial : ℚ) ^ 2 * 1 ^ (2 * (j + 1)))))
  push_cast at h ⊢
  exact h

/-- The quotients of the elements of `O` by powers of `y`. -/
def quotientSubalgebra {O : Subalgebra ℚ K} {y : K} (hy : y ∈ O) : Subalgebra ℚ K where
  carrier := {x | ∃ M : ℕ, y ^ M * x ∈ O}
  algebraMap_mem' q := ⟨0, by simpa using O.algebraMap_mem q⟩
  add_mem' := by
    rintro x x' ⟨M, hM⟩ ⟨M', hM'⟩
    refine ⟨M + M', ?_⟩
    have h := O.add_mem (O.mul_mem (O.pow_mem hy M') hM) (O.mul_mem (O.pow_mem hy M) hM')
    convert h using 1
    ring
  mul_mem' := by
    rintro x x' ⟨M, hM⟩ ⟨M', hM'⟩
    refine ⟨M + M', ?_⟩
    convert O.mul_mem hM hM' using 1
    ring

/-- **The coefficients of a term of the sum over the covers** are multiples of a power of `b` in a
ring that contains `b⁻¹` and `a / b`. -/
theorem exists_pow_mul_coeff_mem {O : Subalgebra ℚ K} {a b : K} (hb : b ≠ 0) (hO : b⁻¹ ∈ O)
    (hO' : a * b⁻¹ ∈ O) (μ : ℕ →₀ ℕ) (k k' : Multiset ℕ) (n : ℤ) :
    ∃ M : ℕ, b⁻¹ ^ M * (HahnSeries.C (coverWeight a b μ) *
      (markedAmplitude ![1, a, b] (coverFlags μ) k *
        markedAmplitude ![-1, a + 1, b + 1] (coverFlags μ) k')).coeff n ∈ O := by
  have hb' : b ∈ quotientSubalgebra hO := ⟨1, by simp [hb]⟩
  have ha : a ∈ quotientSubalgebra hO := ⟨1, by rwa [pow_one, mul_comm]⟩
  have h1 := (quotientSubalgebra hO).one_mem
  have hL : ∀ p ∈ coverFlags μ, p.1 = 0 := fun p hp => by
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hp
    rfl
  have hA := markedAmplitude_mem (w := ![1, a, b]) (S := quotientSubalgebra hO) (q := 1)
    (by simp [Fin.forall_fin_succ, ha, hb', h1]) (by simp) hL k
  have hA' := markedAmplitude_mem (w := ![-1, a + 1, b + 1]) (S := quotientSubalgebra hO) (q := -1)
    (by simp [Fin.forall_fin_succ, add_mem ha h1, add_mem hb' h1, neg_mem h1]) (by simp) hL k'
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  exact mul_mem (coverWeight_mem ha hb' μ) ((coeffSubring _).mul_mem hA hA' n)

end GromovWitten.AnyLift
