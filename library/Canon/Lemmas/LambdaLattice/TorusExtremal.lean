import Canon.LambdaLattice.StronglyAmenable
import Canon.Lemmas.LambdaLattice.Torus
import Canon.Lemmas.LambdaLattice.Extremal

/-!
# The trace of the torus λ-lattice is extremal on its cores

The unitaries `1 - 2 e k` lie in the Temperley-Lieb algebras, hence in the torus-invariant parts.
Conjugation by their products moves the algebra of an interval of sites to the algebra of the
shifted interval. So every element of a core of the torus lattice has conjugates, by unitaries
of the core, that sit on pairwise disjoint intervals of sites; these are independent for the
trace, and the mixing criterion `LambdaLattice.isExtremalOn_of_forall_exists_orthogonal` applies.
-/

open TensorTower

namespace TensorTower

/-- For `k ≥ 1` the unitary `1 - 2 e k` is one minus the sum `∑ E_{pq} ⊗ E_{pq}` over the matrix
units of the sites `k - 1` and `k`. -/
theorem twist_eq_one_sub_pairSum {k : ℕ} (hk : 1 ≤ k) : twist k = 1 - pairSum (k - 1) k := by
  unfold twist
  rw [jones_of_pos hk, jonesAt, sub_sub, ← add_smul]
  norm_num

/-- For `k ≥ 1` the unitary `1 - 2 e k` lies in the algebra of the sites `k - 1` and `k`. -/
theorem twist_mem_loc {k : ℕ} (hk : 1 ≤ k) : twist k ∈ loc 2 {k - 1, k} := by
  unfold twist
  rw [jones_of_pos hk]
  exact sub_mem (sub_mem (one_mem _) (jonesAt_mem_loc _ _)) (jonesAt_mem_loc _ _)

/-- Conjugation by `1 - ∑ E_{pq} ⊗ E_{pq}`, the sum over the matrix units of two sites `a ≠ b` of
the tensor power of `M_2(ℂ)`, moves the matrix unit `E₀₁` of the site `a` to minus the matrix unit
`E₁₀` of the site `b`. -/
theorem one_sub_pairSum_mul_siteUnit_mul {a b : ℕ} (hab : a ≠ b) :
    (1 - pairSum (n := 2) a b) * siteUnit a 0 1 * (1 - pairSum a b) = -siteUnit b 1 0 := by
  have h1 : pairSum (n := 2) a b * siteUnit a 0 1 * pairSum a b = 0 := by
    rw [pairSum_mul_siteUnit_mul_pairSum hab, if_neg (by decide)]
  have h2 : siteUnit (n := 2) a 0 1 * pairSum a b =
      siteUnit a 0 0 * siteUnit b 1 0 + siteUnit a 0 1 * siteUnit b 1 1 := by
    rw [siteUnit_mul_pairSum, Fin.sum_univ_two]
  have h3 : pairSum (n := 2) a b * siteUnit a 0 1 =
      siteUnit a 0 1 * siteUnit b 0 0 + siteUnit a 1 1 * siteUnit b 1 0 := by
    have h := congrArg star (siteUnit_mul_pairSum (n := 2) a b 1 0)
    rw [star_mul, star_pairSum hab, star_siteUnit, Fin.sum_univ_two, star_add, star_mul,
      star_mul, star_siteUnit, star_siteUnit, star_siteUnit, star_siteUnit] at h
    rw [h, siteUnit_commute_siteUnit hab 0 1 0 0, siteUnit_commute_siteUnit hab 1 1 1 0]
  have hA : siteUnit (n := 2) a 0 0 + siteUnit a 1 1 = 1 := by
    rw [← sum_siteUnit_diag a, Fin.sum_univ_two]
  have hB : siteUnit (n := 2) b 0 0 + siteUnit b 1 1 = 1 := by
    rw [← sum_siteUnit_diag b, Fin.sum_univ_two]
  have e : (1 - pairSum (n := 2) a b) * siteUnit a 0 1 * (1 - pairSum a b) =
      siteUnit a 0 1 - pairSum a b * siteUnit a 0 1 - siteUnit a 0 1 * pairSum a b +
        pairSum a b * siteUnit a 0 1 * pairSum a b := by
    noncomm_ring
  rw [e, h1, h2, h3, add_zero]
  have e2 : siteUnit (n := 2) a 0 1 -
      (siteUnit a 0 1 * siteUnit b 0 0 + siteUnit a 1 1 * siteUnit b 1 0) -
      (siteUnit a 0 0 * siteUnit b 1 0 + siteUnit a 0 1 * siteUnit b 1 1) =
      siteUnit a 0 1 * (1 - (siteUnit b 0 0 + siteUnit b 1 1)) -
        (siteUnit a 0 0 + siteUnit a 1 1) * siteUnit b 1 0 := by
    noncomm_ring
  rw [e2, hA, hB, sub_self, mul_zero, one_mul, zero_sub]

/-- Conjugation by `1 - 2 e k` moves the matrix units of the site `k - 1` into the algebra of the
site `k`. -/
theorem twist_mul_siteUnit_mul_twist_mem {k : ℕ} (hk : 1 ≤ k) (p q : Fin 2) :
    twist k * siteUnit (k - 1) p q * twist k ∈ loc 2 {k} := by
  have hab : k - 1 ≠ k := by omega
  have h01 : twist k * siteUnit (k - 1) 0 1 * twist k ∈ loc 2 {k} := by
    rw [twist_eq_one_sub_pairSum hk, one_sub_pairSum_mul_siteUnit_mul hab]
    exact neg_mem (siteUnit_mem_loc k 1 0)
  have h10 : twist k * siteUnit (k - 1) 1 0 * twist k ∈ loc 2 {k} := by
    have h := star_mem h01
    rwa [star_mul, star_mul, star_twist hk, star_siteUnit, ← mul_assoc] at h
  have hmul : ∀ x y : TensorTower 2, twist k * (x * y) * twist k =
      twist k * x * twist k * (twist k * y * twist k) := by
    intro x y
    calc twist k * (x * y) * twist k = twist k * x * 1 * y * twist k := by
          simp only [mul_assoc, one_mul]
      _ = twist k * x * twist k * (twist k * y * twist k) := by
          rw [← twist_mul_twist hk]
          simp only [mul_assoc]
  have h00 : twist k * siteUnit (k - 1) 0 0 * twist k ∈ loc 2 {k} := by
    rw [← siteUnit_mul_siteUnit_same (k - 1) 0 1 0, hmul]
    exact mul_mem h01 h10
  have h11 : twist k * siteUnit (k - 1) 1 1 * twist k ∈ loc 2 {k} := by
    rw [← siteUnit_mul_siteUnit_same (k - 1) 1 0 1, hmul]
    exact mul_mem h10 h01
  fin_cases p <;> fin_cases q
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- Conjugation by the cyclic permutation of the sites `i, …, i + l` moves the matrix units of a
site `a` with `i ≤ a < i + l` into the algebra of the site `a + 1`. -/
theorem cycle_mul_siteUnit_mul_star_cycle_mem (i l : ℕ) {a : ℕ} (h1 : i ≤ a)
    (h2 : a + 1 ≤ i + l) (p q : Fin 2) :
    cycle i l * siteUnit a p q * star (cycle i l) ∈ loc 2 {a + 1} := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [cycle_succ, star_mul, star_twist (by omega)]
    have e : cycle i l * twist (i + l + 1) * siteUnit a p q *
        (twist (i + l + 1) * star (cycle i l)) =
        cycle i l * (twist (i + l + 1) * siteUnit a p q * twist (i + l + 1)) *
          star (cycle i l) := by
      simp only [mul_assoc]
    rw [e]
    rcases Nat.lt_or_ge a (i + l) with hlt | hge
    · -- the last transposition commutes with the site `a`
      have hc : twist (i + l + 1) * siteUnit a p q = siteUnit a p q * twist (i + l + 1) :=
        commute_of_mem_loc (Finset.disjoint_singleton_right.2
          (by rw [Finset.mem_insert, Finset.mem_singleton]; omega))
          (twist_mem_loc (by omega)) (siteUnit_mem_loc a p q)
      rw [hc, mul_assoc (siteUnit a p q), twist_mul_twist (by omega), mul_one]
      exact ih (by omega)
    · -- the last transposition moves the site `a = i + l` to the site `i + l + 1`, on which the
      -- cyclic permutation of the sites `i, …, i + l` acts trivially
      have ha : a = i + l := by omega
      subst ha
      have hw := twist_mul_siteUnit_mul_twist_mem (k := i + l + 1) (by omega) p q
      rw [Nat.add_sub_cancel] at hw
      have hc : cycle i l * (twist (i + l + 1) * siteUnit (i + l) p q * twist (i + l + 1)) =
          twist (i + l + 1) * siteUnit (i + l) p q * twist (i + l + 1) * cycle i l :=
        commute_of_mem_loc (Finset.disjoint_singleton_right.2
          (by rw [Finset.mem_Ico]; omega))
          (tl_le_interval _ _ (cycle_mem_tl i l le_rfl)) hw
      rw [hc, mul_assoc, cycle_mul_star_cycle, mul_one]
      exact hw

/-- Conjugation by the cyclic permutation of the sites `i, …, i + l` moves the algebra of a set
of sites in `[i, i + l)` into the algebra of the shifted set of sites. -/
theorem cycle_mul_mul_star_cycle_mem_loc (i l : ℕ) (T : Finset ℕ)
    (hT : T ⊆ Finset.Ico i (i + l)) {x : TensorTower 2} (hx : x ∈ loc 2 T) :
    cycle i l * x * star (cycle i l) ∈ loc 2 (T.map succEmb) := by
  induction T using Finset.induction_on generalizing x with
  | empty =>
    rw [loc_empty, StarSubalgebra.mem_bot] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      cycle_mul_star_cycle, ← Algebra.algebraMap_eq_smul_one]
    exact algebraMap_mem _ c
  | insert a T ha ih =>
    obtain ⟨y, hy, rfl⟩ := exists_eq_sum_mul_siteUnit (Finset.mem_insert_self a T) hx
    have hmul : ∀ u w : TensorTower 2, cycle i l * (u * w) * star (cycle i l) =
        cycle i l * u * star (cycle i l) * (cycle i l * w * star (cycle i l)) := by
      intro u w
      calc cycle i l * (u * w) * star (cycle i l)
          = cycle i l * u * 1 * w * star (cycle i l) := by simp only [mul_assoc, one_mul]
        _ = cycle i l * u * star (cycle i l) * (cycle i l * w * star (cycle i l)) := by
            rw [← star_cycle_mul_cycle i l]
            simp only [mul_assoc]
    have haI := hT (Finset.mem_insert_self a T)
    rw [Finset.mem_Ico] at haI
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_mem fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_mem fun m _ => ?_
    rw [hmul]
    refine mul_mem (loc_mono ?_ (ih (fun b hb => hT (Finset.mem_insert_of_mem hb)) ?_))
      (loc_mono ?_ (cycle_mul_siteUnit_mul_star_cycle_mem i l haI.1 (by omega) k m))
    · exact Finset.map_subset_map.2 (Finset.subset_insert a T)
    · have h := hy k m
      rwa [Finset.erase_insert ha] at h
    · rw [Finset.singleton_subset_iff, Finset.mem_map]
      exact ⟨a, Finset.mem_insert_self a T, rfl⟩

/-- The algebra of an interval of sites is moved into the algebra of the interval shifted by `s`
by a unitary of a Temperley-Lieb algebra with the same left end `i`: a product of cyclic
permutations of sites. -/
theorem exists_unitary_mul_mul_star_mem_interval (i j s : ℕ) :
    ∃ v : TensorTower 2, v ∈ tl 2 i (i + j + s + 1) ∧ star v * v = 1 ∧ v * star v = 1 ∧
      ∀ y ∈ interval 2 i j, v * y * star v ∈ interval 2 (i + s) (j + s) := by
  induction s with
  | zero => exact ⟨1, one_mem _, by simp, by simp, fun y hy => by simpa using hy⟩
  | succ s ih =>
    obtain ⟨v, hv, hv1, hv2, hvy⟩ := ih
    refine ⟨cycle i (j + s) * v, mul_mem (cycle_mem_tl i (j + s) (by omega))
      (tl_mono _ _ _ _ le_rfl (by omega) hv), ?_, ?_, fun y hy => ?_⟩
    · rw [star_mul, mul_assoc, ← mul_assoc (star (cycle i (j + s))), star_cycle_mul_cycle,
        one_mul, hv1]
    · rw [star_mul, mul_assoc, ← mul_assoc v, hv2, one_mul, cycle_mul_star_cycle]
    · have h1 := cycle_mul_mul_star_cycle_mem_loc i (j + s) (Finset.Ico (i + s) (j + s))
        (fun a ha => by rw [Finset.mem_Ico] at ha ⊢; omega) (hvy y hy)
      have e : cycle i (j + s) * v * y * star (cycle i (j + s) * v) =
          cycle i (j + s) * (v * y * star v) * star (cycle i (j + s)) := by
        rw [star_mul]
        simp only [mul_assoc]
      rw [e]
      refine loc_mono ?_ h1
      intro a ha
      rw [Finset.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      rw [Finset.mem_Ico] at hb ⊢
      show i + (s + 1) ≤ b + 1 ∧ b + 1 < j + (s + 1)
      omega

end TensorTower

namespace LambdaLattice

/-- The core of index `i` of the torus lattice is the union over `j` of the torus-invariant parts
of the algebras of the sites `i, …, j - 1`. -/
theorem torusLattice_mem_core_iff (i : ℕ) (x : torusTop) :
    x ∈ torusLattice.core i ↔ ∃ j, x.1 ∈ torus i j := by
  have hd : Directed (· ≤ ·) fun j => torusLattice.alg i j := by
    intro j k
    exact ⟨max j k, torusLattice.alg_mono i j i _ le_rfl (le_max_left j k),
      torusLattice.alg_mono i k i _ le_rfl (le_max_right j k)⟩
  unfold core
  rw [← SetLike.mem_coe, StarSubalgebra.coe_iSup_of_directed hd, Set.mem_iUnion]
  rfl

/-- **The core of the torus lattice is ergodic.** The trace of the torus λ-lattice is extremal on
the union over `j` of the algebras `A i j`. -/
theorem torusLattice_isExtremalOn_core (i : ℕ) :
    torusLattice.IsExtremalOn (torusLattice.core i) := by
  refine isExtremalOn_of_forall_exists_orthogonal _ _ fun y hy hy0 => ?_
  obtain ⟨j, hj⟩ := (torusLattice_mem_core_iff i y).1 hy
  have hj' : y.1 ∈ interval 2 i j := torus_le_interval i j hj
  have hy0' : TensorTower.tr y.1 = 0 := hy0
  choose V hVmem hV1 hV2 hVy using fun s => exists_unitary_mul_mul_star_mem_interval i j s
  have htrV : ∀ s, TensorTower.tr (V s * y.1 * star (V s)) = 0 := by
    intro s
    rw [TensorTower.tr_mul_comm, ← mul_assoc, hV1, one_mul, hy0']
  refine ⟨fun n => ⟨V (n * (j + 1)), torus_le_torusTop _ _ (tl_le_torus _ _ (hVmem _))⟩,
    fun n => (torusLattice_mem_core_iff i _).2 ⟨_, tl_le_torus _ _ (hVmem (n * (j + 1)))⟩,
    fun n => Subtype.ext (hV1 _), fun n m hnm => ?_⟩
  rw [torusLattice_tr]
  simp only [MulMemClass.coe_mul, StarMemClass.coe_star]
  rcases Nat.lt_or_gt_of_ne hnm with h | h
  · have h1 : (n + 1) * (j + 1) ≤ m * (j + 1) := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at h1
    rw [TensorTower.tr_mul_of_mem_interval (by omega) (star_mem (hVy _ y.1 hj'))
      (hVy _ y.1 hj'), htrV, mul_zero]
  · have h1 : (m + 1) * (j + 1) ≤ n * (j + 1) := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at h1
    rw [TensorTower.tr_mul_comm,
      TensorTower.tr_mul_of_mem_interval (by omega) (hVy _ y.1 hj')
        (star_mem (hVy _ y.1 hj')), htrV, zero_mul]

end LambdaLattice
