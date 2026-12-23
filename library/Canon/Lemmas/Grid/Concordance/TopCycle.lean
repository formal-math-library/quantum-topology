/-
The cycles of the grid complex behind the minus families of knots.
-/
import Canon.Lemmas.Grid.Concordance.Endpoints
import Canon.Lemmas.Grid.Concordance.FamilyMap
import Canon.Lemmas.Grid.HatTauUnknot

/-!
# Top cycles

A top cycle of level `K` is a cycle of `C⁻(G)` of Maslov grading zero and total Alexander level at
most `K` with coefficient one at the top state: the generator of the homology, found in the level
`K` of the filtration.  Its existence is finer than the existence of a class of `Ĉ(G)` of that
level, as it gives a chain of level at most `K` whose powers of the variables are not negative.
For a knot it is the same as a minus family of level `K + 1`: the powers of `u` are replaced by
those of the marked variable.

## Main definitions

* `Grid.Diagram.HasTopCycle`: some top cycle of a level exists.

## Main results

* `Grid.Diagram.HasMinusFamily.hasTopCycle`, `Grid.Diagram.HasTopCycle.hasMinusFamily`: the two
  notions agree for knots.
* `Grid.Diagram.unknotTwo_hasTopCycle_zero`: the unknot.
-/

open Finset MvPolynomial

namespace Grid

namespace Diagram

/-- The diagram has a cycle of Maslov grading zero in the level `K` of the total filtration with
coefficient one at the top state. -/
def HasTopCycle {n : ℕ} (G : Diagram n) (K : ℤ) : Prop :=
  ∃ z ∈ G.totalLevel K, z ∈ G.maslovPiece (ZMod 2) 0 ∧
    G.differential (ZMod 2) (fun _ => 1) z = 0 ∧ G.topCoeff z = 1

variable {n : ℕ} {G : Diagram n}

/-- The level of a top cycle may be raised. -/
theorem HasTopCycle.mono {K K' : ℤ} (h : G.HasTopCycle K) (hK : K ≤ K') : G.HasTopCycle K' := by
  obtain ⟨z, hz, hz'⟩ := h
  exact ⟨z, G.mem_totalLevel_iff.2 fun x a ha => (G.mem_totalLevel_iff.1 hz x a ha).trans hK, hz'⟩

/-- A power of a variable lowers the level by it and the Maslov grading by twice it. -/
theorem X_pow_smul_mem (i : Fin n) (k : ℕ) {K e : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hc : c ∈ G.totalLevel K) (hc' : c ∈ G.maslovPiece (ZMod 2) e) :
    (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ k • c ∈ G.totalLevel (K - k) ∧
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ k • c ∈
        G.maslovPiece (ZMod 2) (e - 2 * k) := by
  induction k with
  | zero => simpa using ⟨hc, hc'⟩
  | succ k ih =>
    rw [pow_succ', mul_smul]
    refine ⟨?_, ?_⟩
    · refine G.mem_totalLevel_iff.2 fun x a ha => ?_
      rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.support_X_mul] at ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
      have h := G.mem_totalLevel_iff.1 ih.1 x b hb
      simp only [addLeftEmbedding_apply, Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib,
        Finsupp.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      linarith
    · convert G.X_smul_mem_maslovPiece (ZMod 2) i ih.2 using 2
      push_cast
      ring

/-- The Maslov gradings above those of all states are empty. -/
theorem eq_zero_of_mem_maslovPiece {e : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hc : c ∈ G.maslovPiece (ZMod 2) e) (he : ∑ x, |G.maslov x| < e) : c = 0 := by
  refine Finsupp.ext fun x => MvPolynomial.ext _ _ fun a => ?_
  by_contra h
  have h1 := G.mem_maslovPiece_iff.1 hc x a (mem_support_iff.2 (by simpa using h))
  have h2 := Finset.single_le_sum (fun y _ => abs_nonneg (G.maslov y)) (Finset.mem_univ x)
  have h3 : (0 : ℤ) ≤ ∑ i, (a i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
  linarith [le_abs_self (G.maslov x)]

/-- A one-element cluster system has the one transversal. -/
theorem isTransversal_fin_one_iff {cl : Fin 1 → ℕ} {T : Finset (Fin 1)} :
    IsTransversal cl T ↔ T = {0} := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨t, ⟨ht, -⟩, -⟩ := h 0
    exact Finset.eq_singleton_iff_unique_mem.2
      ⟨Subsingleton.elim t 0 ▸ ht, fun u _ => Subsingleton.elim u 0⟩
  · rintro rfl j
    exact ⟨0, by simp [Subsingleton.elim j 0], fun t _ => Subsingleton.elim t 0⟩

/-- The sum of the members of a minus family of a knot times the powers of the marked variable
is a cycle of grading zero with coefficient one at the top state. -/
theorem IsMinusFamily.sum_isTopCycle {μ : Fin 1 → Fin n} {cl : Fin 1 → ℕ} {L : ℤ}
    {v : ℕ → Finset (Fin 1) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hv : G.IsMinusFamily μ cl L v) {N : ℕ} (hN : (∑ x, |G.maslov x|).toNat < N) :
    G.differential (ZMod 2) (fun _ => 1)
        (∑ j ∈ Finset.range (N + 1), (MvPolynomial.X (μ 0) : MvPolynomial (Fin n) (ZMod 2)) ^ j •
          v j {0}) = 0 ∧
      (∑ j ∈ Finset.range (N + 1), (MvPolynomial.X (μ 0) : MvPolynomial (Fin n) (ZMod 2)) ^ j •
        v j {0}) ∈ G.maslovPiece (ZMod 2) 0 ∧
      G.topCoeff (∑ j ∈ Finset.range (N + 1),
        (MvPolynomial.X (μ 0) : MvPolynomial (Fin n) (ZMod 2)) ^ j • v j {0}) = 1 := by
  have hc : (numClusters cl : ℤ) = 1 := by simp [numClusters]
  set d := G.differential (ZMod 2) fun _ => 1
  set U : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X (μ 0)
  have hvan : v N ∅ = 0 := by
    refine G.eq_zero_of_mem_maslovPiece (hv.degree N ∅) ?_
    rw [hc, Finset.card_empty]
    push_cast
    omega
  have hsum : ∀ k, d (∑ j ∈ Finset.range (k + 1), U ^ j • v j {0}) = U ^ (k + 1) • v k ∅ := by
    intro k
    induction k with
    | zero => simpa [U] using hv.zero.differential {0}
    | succ k ih =>
      rw [Finset.sum_range_succ, map_add, ih, map_smul, hv.boundary k {0}]
      simp only [familySum, Finset.sum_singleton, Finset.erase_singleton, smul_add, smul_smul,
        ← pow_succ, U]
      rw [add_comm, add_assoc, chain_add_self, add_zero]
  refine ⟨by rw [hsum, hvan, smul_zero], ?_, ?_⟩
  · refine Submodule.sum_mem _ fun j _ => ?_
    convert (X_pow_smul_mem (μ 0) j (hv.level j {0}) (hv.degree j {0})).2 using 2
    simp only [Finset.card_singleton, hc]
    push_cast
    ring
  · rw [map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.succ_pos _))
      fun j _ hj => ?_]
    · simpa using (hv.zero.topCoeff_eq {0}).1 (isTransversal_fin_one_iff.2 rfl)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [pow_succ', mul_smul]
      exact G.topCoeff_X_smul _ _

/-- **A minus family of level `K + 1` with one component gives a top cycle of level `K`.** -/
theorem HasMinusFamily.hasTopCycle {μ : Fin 1 → Fin n} {cl : Fin 1 → ℕ} {L : ℤ}
    (h : G.HasMinusFamily μ cl L) : G.HasTopCycle (L - 1) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨h1, h2, h3⟩ := hv.sum_isTopCycle (Nat.lt_succ_self _)
  refine ⟨_, Submodule.sum_mem _ fun j _ => ?_, h2, h1, h3⟩
  convert (X_pow_smul_mem (μ 0) j (hv.level j {0}) (hv.degree j {0})).1 using 2
  simp only [Finset.card_singleton]
  push_cast
  ring

/-- A cycle of grading zero with coefficient one at the top state is the one non-zero member of a
minus family of the level one higher. -/
theorem exists_isMinusFamily_of_cycle {K : ℤ}
    {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} (hzl : z ∈ G.totalLevel K)
    (hzd : z ∈ G.maslovPiece (ZMod 2) 0) (hz : G.differential (ZMod 2) (fun _ => 1) z = 0)
    (hz1 : G.topCoeff z = 1) (μ : Fin 1 → Fin n) (cl : Fin 1 → ℕ) :
    ∃ v, G.IsMinusFamily μ cl (K + 1) v ∧ v 0 {0} = z ∧
      ∀ k T, k ≠ 0 ∨ T ≠ {0} → v k T = 0 := by
  have hT : ∀ T : Finset (Fin 1), T = ∅ ∨ T = {0} := fun T => by
    rcases T.eq_empty_or_nonempty with h | ⟨t, ht⟩
    · exact Or.inl h
    · exact Or.inr (Finset.eq_singleton_iff_unique_mem.2
        ⟨Subsingleton.elim t 0 ▸ ht, fun u _ => Subsingleton.elim u 0⟩)
  have hne : (∅ : Finset (Fin 1)) ≠ {0} := (Finset.singleton_ne_empty 0).symm
  have hc : (numClusters cl : ℤ) = 1 := by simp [numClusters]
  refine ⟨fun k T => if k = 0 ∧ T = {0} then z else 0, ⟨⟨fun T => ?_, fun T => ?_, fun T => ?_,
    fun T => ?_⟩, fun k T => ?_, fun k T => ?_, fun k T => ?_⟩, if_pos ⟨rfl, rfl⟩,
    fun k T h => if_neg fun h' => h.elim (· h'.1) (· h'.2)⟩
  all_goals rcases hT T with rfl | rfl
  all_goals simp only [familySum, Finset.sum_empty, Finset.sum_singleton, Finset.erase_singleton,
    isTransversal_fin_one_iff, and_true, and_false, hne, if_false, if_true, map_zero, hz,
    smul_zero, add_zero, Nat.succ_ne_zero, Finset.card_empty, Finset.card_singleton, zero_mem,
    hc, hz1, not_true, IsEmpty.forall_iff, not_false_eq_true, forall_const]
  · simpa using hzl
  · simpa using hzd
  all_goals split_ifs with hk
  all_goals first
    | exact zero_mem _
    | (subst hk; simpa using hzl)
    | (subst hk; simpa using hzd)

/-- **A top cycle of level `K` gives a minus family of level `K + 1`.** -/
theorem HasTopCycle.hasMinusFamily {K : ℤ} (h : G.HasTopCycle K) (μ : Fin 1 → Fin n)
    (cl : Fin 1 → ℕ) : G.HasMinusFamily μ cl (K + 1) := by
  obtain ⟨z, hzl, hzd, hz, hz1⟩ := h
  obtain ⟨v, hv, -⟩ := exists_isMinusFamily_of_cycle hzl hzd hz hz1 μ cl
  exact ⟨v, hv⟩

/-- **The diagram of size two has a top cycle of level zero.** -/
theorem unknotTwo_hasTopCycle_zero : unknotTwo.HasTopCycle 0 := by
  have hd : unknotTwo.differential (ZMod 2) (fun _ => 1) (Finsupp.single (Equiv.swap 0 1) 1) = 0 :=
    unknotTwo_differential_single_swap 1
  have hne : ∀ e f, Finsupp.single (Equiv.swap 0 1) 1 -
      unknotTwo.differential (ZMod 2) (fun _ => 1) e ≠
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) • f := fun e f hef => by
    have h := map_dvd MvPolynomial.constantCoeff
      (X_dvd_apply_of_eq_X_smul hef (Equiv.swap 0 1))
    rw [Finsupp.sub_apply, Finsupp.single_eq_same, map_sub,
      unknotTwo_constantCoeff_differential_swap, MvPolynomial.constantCoeff_X, map_one, sub_zero,
      zero_dvd_iff] at h
    exact one_ne_zero h
  have h1 := topCoeff_eq_one_of_hatClass (m := 0) unknotTwo 0 (hd.trans (smul_zero _).symm) hne
  have hts : Equiv.swap (0 : Fin 2) 1 = unknotTwo.topState := by
    by_contra hts
    rw [topCoeff_apply, Finsupp.single_eq_of_ne (Ne.symm hts), map_zero] at h1
    exact zero_ne_one h1
  refine ⟨_, (mem_alexanderFiltration_iff_mem_totalLevel (m := 0) unknotTwo (by decide)).1
      (Submodule.subset_span ⟨Equiv.swap 0 1, 0, fun comp => ?_, by simp⟩), ?_, hd, h1⟩
  · rw [unknotTwo_alexander_swap]
    simp
  · exact Submodule.subset_span ⟨Equiv.swap 0 1, 0,
      by simp [hts, maslov_topState (m := 1) unknotTwo], by simp⟩

/-- The total Alexander grading of the transposition of the diagram of size two is zero. -/
theorem unknotTwo_totalAlexander_swap : unknotTwo.totalAlexander (Equiv.swap 0 1) = 0 := by
  have h : ((unknotTwo.totalAlexander (Equiv.swap 0 1) : ℤ) : ℚ) = 0 := by
    rw [totalAlexander_cast]
    exact Finset.sum_eq_zero fun c _ => unknotTwo_alexander_swap c
  exact_mod_cast h

end Diagram

end Grid
