/-
The connected correlators determine the invariants.
-/
import Canon.Lemmas.Homfly.TorusKnot.OrderedCorrelator
import Canon.Lemmas.SymmetricFunction.PowerSumBasis
import Canon.Lemmas.SymmetricFunction.SmallDiagrams

/-!
# Invariants from connected correlators

A series with constant term `1` is determined by its logarithm, one total degree after the other,
and the series `∑_R W R s_R` determines `W`, the Schur functions being a basis.

## Main results

* `Homfly.TorusKnot.generatingFunction_injective`.
* `Homfly.TorusKnot.eq_of_connectedCorrelator_eq`: the invariants from the correlators.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction MvPolynomial

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The generating function as a finite sum over the diagrams of its degree. -/
theorem generatingFunction_eq_sum (W : YoungDiagram → K) (m : ℕ →₀ ℕ) :
    generatingFunction W m =
      ∑ R ∈ (YoungDiagram.finite_setOf_card (Finsupp.weight partWeight m)).toFinset,
        (powerSumExpansion R).coeff m • W R := by
  have hw : weightedDegree m = Finsupp.weight partWeight m := by
    simp [weightedDegree, Finsupp.weight_apply, partWeight, mul_comm]
  rw [generatingFunction, hw]
  exact finsum_mem_eq_finite_toFinset_sum
    (fun R => (powerSumExpansion R).coeff m • W R)
    (YoungDiagram.finite_setOf_card (Finsupp.weight partWeight m))

/-- The series `∑_R W R s_R` determines `W`. -/
theorem generatingFunction_injective :
    Function.Injective (generatingFunction : (YoungDiagram → K) → MvPowerSeries ℕ K) := by
  classical
  intro W' W h
  funext A
  set S := (YoungDiagram.finite_setOf_card A.card).toFinset with hS
  have hmem : ∀ R, R ∈ S ↔ R.card = A.card := fun R => Set.Finite.mem_toFinset _
  have hm : ∀ m : ℕ →₀ ℕ, Finsupp.weight partWeight m = A.card →
      ∑ R ∈ S, (powerSumExpansion R).coeff m • (W' R - W R) = 0 := by
    intro m hm
    have h1 := congrFun h m
    rw [generatingFunction_eq_sum, generatingFunction_eq_sum, hm, ← hS] at h1
    simp only [smul_sub, Finset.sum_sub_distrib, h1, sub_self]
  set M := S.biUnion fun R => (powerSumExpansion R).support with hM
  set c : (ℕ →₀ ℕ) → ℚ := fun m => powerSumBasis.repr (monomial m 1) A with hc
  have key : ∀ R ∈ S, ∑ m ∈ M, c m * (powerSumExpansion R).coeff m = if R = A then 1 else 0 := by
    intro R hR
    have he : powerSumExpansion R =
        ∑ m ∈ M, (powerSumExpansion R).coeff m • monomial m (1 : ℚ) := by
      conv_lhs => rw [(powerSumExpansion R).as_sum]
      simp only [smul_monomial, smul_eq_mul, mul_one]
      refine Finset.sum_subset
        (Finset.subset_biUnion_of_mem (fun R => (powerSumExpansion R).support) hR) fun m _ hm => ?_
      rw [notMem_support_iff.1 hm, map_zero]
    have h2 : powerSumBasis.repr (powerSumExpansion R) A = if R = A then 1 else 0 := by
      rw [← powerSumBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [he, map_sum, Finsupp.finsetSum_apply] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [hc, mul_comm]
  have hsum : ∑ m ∈ M, c m • ∑ R ∈ S, (powerSumExpansion R).coeff m • (W' R - W R) = 0 := by
    refine Finset.sum_eq_zero fun m hmM => ?_
    obtain ⟨R, hR, hRm⟩ := Finset.mem_biUnion.1 hmM
    rw [hm m ((weight_eq_card_of_coeff_ne_zero (mem_support_iff.1 hRm)).trans ((hmem R).1 hR)),
      smul_zero]
  simp only [Finset.smul_sum, smul_smul] at hsum
  rw [Finset.sum_comm, Finset.sum_congr rfl fun R hR => by rw [← Finset.sum_smul, key R hR]] at hsum
  simpa [ite_smul, hmem, sub_eq_zero] using hsum

/-- A series without constant term is determined by the truncations of its logarithm. -/
theorem eq_of_log_coeff_eq {σ : Type*} {F F' : MvPowerSeries σ K}
    (h0 : MvPowerSeries.coeff 0 F = 0) (h0' : MvPowerSeries.coeff 0 F' = 0)
    (h : ∀ m : σ →₀ ℕ, m ≠ 0 →
      ∑ k ∈ Finset.Icc 1 m.degree, ((-1) ^ (k + 1) / k : ℚ) • MvPowerSeries.coeff m (F ^ k) =
      ∑ k ∈ Finset.Icc 1 m.degree, ((-1) ^ (k + 1) / k : ℚ) • MvPowerSeries.coeff m (F' ^ k)) :
    F = F' := by
  classical
  refine MvPowerSeries.ext fun m => ?_
  induction hd : m.degree using Nat.strong_induction_on generalizing m with
  | _ d ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · rw [h0, h0']
    have hpos : 0 < d := hd ▸ Nat.pos_of_ne_zero fun e => hm ((Finsupp.degree_eq_zero_iff m).1 e)
    have h1 := h m hm
    rw [hd, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ d), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)] at h1
    have h2 : ∀ k ∈ Finset.Icc (1 + 1) d,
        MvPowerSeries.coeff m (F ^ k) = MvPowerSeries.coeff m (F' ^ k) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [MvPowerSeries.coeff_pow, MvPowerSeries.coeff_pow]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_finsuppAntidiag] at hl
      by_cases hz : ∃ i ∈ Finset.range k, l i = 0
      · obtain ⟨i, hi, hli⟩ := hz
        rw [Finset.prod_eq_zero hi (by rw [hli, h0]), Finset.prod_eq_zero hi (by rw [hli, h0'])]
      push Not at hz
      refine Finset.prod_congr rfl fun i hi => ih _ ?_ _ rfl
      obtain ⟨j, hj, hji⟩ : ∃ j ∈ Finset.range k, j ≠ i :=
        Finset.exists_mem_ne (by simp; omega) i
      have hle : (l i).degree + (l j).degree ≤ d := by
        rw [← hd, ← hl.1, map_sum,
          ← Finset.sum_pair (f := fun x => (l x).degree) hji.symm]
        exact Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.2 ⟨hi, by simpa using hj⟩)
      have : 0 < (l j).degree :=
        Nat.pos_of_ne_zero fun e => hz j hj ((Finsupp.degree_eq_zero_iff _).1 e)
      omega
    rw [Finset.sum_congr rfl fun k hk => by rw [h2 k hk]] at h1
    simpa using h1

/-- **The correlators determine the invariants.** -/
theorem eq_of_connectedCorrelator_eq {W' W : YoungDiagram → K} (h' : W' ⊥ = 1) (h : W ⊥ = 1)
    (he : ∀ (n : ℕ) (w : Fin n → ℕ+), 0 < n → connectedCorrelator W' w = connectedCorrelator W w) :
    W' = W := by
  refine generatingFunction_injective (sub_left_injective (b := (1 : MvPowerSeries ℕ K)) ?_)
  have h0 : ∀ V : YoungDiagram → K, V ⊥ = 1 →
      MvPowerSeries.coeff 0 (generatingFunction V - 1) = 0 := by
    intro V hV
    have hs : (YoungDiagram.finite_setOf_card (Finsupp.weight partWeight (0 : ℕ →₀ ℕ))).toFinset =
        {⊥} := by
      ext R
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_zero, Finset.mem_singleton]
      exact ⟨fun hR => YoungDiagram.ext (Finset.card_eq_zero.1 hR), fun hR => by subst hR; rfl⟩
    rw [map_sub, MvPowerSeries.coeff_zero_one, MvPowerSeries.coeff_apply, generatingFunction_eq_sum,
      hs, Finset.sum_singleton, hV]
    have hbot : powerSumExpansion ⊥ = 1 := by
      rw [powerSumExpansion, SmallDiagrams.schur_bot, map_one]
    simp [hbot]
  refine eq_of_log_coeff_eq (h0 W' h') (h0 W h) fun m hm => ?_
  obtain ⟨L, hL⟩ : ∃ L : List ℕ, (L : Multiset ℕ) = Finsupp.toMultiset m :=
    ⟨_, Multiset.coe_toList _⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin L.length → ℕ+, ∀ i, (w i : ℕ) - 1 = L[i] :=
    ⟨fun i => ⟨L[i] + 1, Nat.succ_pos _⟩, fun i => Nat.add_sub_cancel ..⟩
  have hsum : ∀ L : List ℕ, ∑ i : Fin L.length, ({L[i]} : Multiset ℕ) = (L : Multiset ℕ) := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      rw [← Multiset.cons_coe, ← Multiset.singleton_add]
      exact congrArg ({a} + ·) ih
  have hm' : (∑ i, Finsupp.single ((w i : ℕ) - 1) 1 : ℕ →₀ ℕ) = m := by
    refine Multiset.toFinsupp.symm.injective ?_
    change Finsupp.toMultiset _ = Finsupp.toMultiset m
    simp only [map_sum, hw, Finsupp.toMultiset_single, one_nsmul, hsum, hL]
  have hlen : L.length = m.degree := by
    rw [← Multiset.coe_card, hL, Finsupp.card_toMultiset]
    rfl
  have hpos : 0 < L.length :=
    hlen ▸ Nat.pos_of_ne_zero fun e => hm ((Finsupp.degree_eq_zero_iff m).1 e)
  have h1 := orderedCorrelator_eq_of_connectedCorrelator_eq (he L.length w hpos)
  simp only [orderedCorrelator, hm'] at h1
  rw [hlen] at h1
  refine (IsUnit.smul_left_cancel (a := ((m.prod fun _ k => k.factorial : ℕ) : ℚ)) ?_).1 ?_
  · exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _))
  · rwa [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

/-- The invariants of a torus knot are determined by its connected correlators. -/
theorem eq_colouredTorusKnot_of_connectedCorrelator_eq (P Q : ℕ) (l : ℂˣ)
    {W' : YoungDiagram → LaurentSeries ℂ} (h' : W' ⊥ = 1)
    (he : ∀ (n : ℕ) (w : Fin n → ℕ+), 0 < n →
      connectedCorrelator W' w = connectedCorrelator (colouredTorusKnot P Q l) w) :
    W' = colouredTorusKnot P Q l := by
  refine eq_of_connectedCorrelator_eq h' ?_ he
  have hs : schur ℚ (⊥ : YoungDiagram) = 1 := SmallDiagrams.schur_bot ℚ
  have h1 : adamsCoefficient P ⊥ = Finsupp.single ⊥ 1 := by
    rw [adamsCoefficient, hs, map_one, ← hs, ← schurBasis_apply, Module.Basis.repr_self]
  rw [colouredTorusKnot, h1, Finsupp.sum_single_index (by simp)]
  have hcol : (⊥ : YoungDiagram).colLen 0 = 0 := SmallDiagrams.colLen_eq fun i => by simp
  simp [quantumDimension, YoungDiagram.kappa, qPow, hcol]

end Homfly.TorusKnot
