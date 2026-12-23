import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Position

/-!
# Recognising a principal graph of index four from its closed walks

The closed walks at the base of an extended or infinite Dynkin diagram are those at the end of a
half-line up to the length `2 p` of a walk to the first branch and back, and there are more of
length `2 (p + 1)`. The number `p` is `0` for the cycles and the two-sided path, `1` for the
diagrams of type `D`, and `2`, `3`, `5` for `E₆`, `E₇`, `E₈`; the one-sided path has no branch.

## Main results

* `FurtherTheorems.IndexFour.IsMarkedDiagram.cases_of_branchesAt`: a diagram is fixed by the place of
  its first branch, up to its type.
-/

open PointedGraph Subfactor

namespace FurtherTheorems.IndexFour

variable {V W : Type*} {Γ : PointedGraph V} {D : PointedGraph W}

/-- A graph contains at least as many walks as a subgraph. -/
theorem walkCount_le_of_embedding [Fintype W] (hfin : ∀ v, {w | Γ.adj v w ≠ 0}.Finite) (f : W ↪ V)
    (hf : ∀ a b, D.adj a b ≤ Γ.adj (f a) (f b)) (hbase : f D.base = Γ.base) :
    ∀ (n : ℕ) (a : W), D.walkCount n a ≤ Γ.walkCount n (f a) := by
  classical
  intro n
  induction n with
  | zero =>
    intro a
    rw [walkCount_zero, walkCount_zero, ← hbase]
    exact (if_congr f.injective.eq_iff.symm rfl rfl).le
  | succ n ih =>
    intro a
    rw [D.walkCount_succ_eq_sum n a Finset.univ fun w _ => Finset.mem_univ w,
      Γ.walkCount_succ_eq_sum n (f a) ((hfin (f a)).toFinset ∪ Finset.univ.map f) fun w hw =>
        Finset.mem_union_left _ ((hfin (f a)).mem_toFinset.2 hw)]
    calc _ ≤ ∑ b, Γ.walkCount n (f b) * Γ.adj (f a) (f b) :=
          Finset.sum_le_sum fun b _ => Nat.mul_le_mul (ih b) (hf a b)
      _ = ∑ w ∈ Finset.univ.map f, Γ.walkCount n w * Γ.adj (f a) w := by rw [Finset.sum_map]
      _ ≤ _ := Finset.sum_le_sum_of_subset Finset.subset_union_right

/-- The graph branches first at distance `p` from the base, as far as closed walks can tell: up to
the length `2 p` there are as many closed walks at the base as at the end of a half-line, and there
are more of length `2 (p + 1)`. -/
def BranchesAt (Γ : PointedGraph V) (p : ℕ) : Prop :=
  (∀ j ≤ p, Γ.walkCount (2 * j) Γ.base = stemClosed j) ∧
    stemClosed (p + 1) < Γ.walkCount (2 * (p + 1)) Γ.base

/-- The distance of the first branch is unique. -/
theorem BranchesAt.unique {p q : ℕ} (hp : BranchesAt Γ p) (hq : BranchesAt Γ q) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact absurd (hq.1 (p + 1) h) hp.2.ne'
  · exact h
  · exact absurd (hp.1 (q + 1) h) hq.2.ne'

/-- The distance of the first branch is kept by isomorphisms. -/
theorem BranchesAt.of_isomorphic {p : ℕ} (h : BranchesAt D p) (hiso : Γ.Isomorphic D) :
    BranchesAt Γ p := by
  obtain ⟨e, he, hadj⟩ := hiso
  have hw : ∀ n, Γ.walkCount n Γ.base = D.walkCount n D.base := fun n => by
    rw [← he, Γ.walkCount_congr D e he hadj]
  exact ⟨fun j hj => (hw _).trans (h.1 j hj), (hw _).symm ▸ h.2⟩

/-- A tree with three arms branches at the end of its first arm. -/
theorem branchesAt_threeArm {p q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    BranchesAt (threeArmTree p q r) p :=
  ⟨fun _ hj => walkCount_threeArm_two_mul hj, by rw [walkCount_threeArm_branch hq hr]; omega⟩

/-- A graph that contains a tree with three arms has the closed walks of the branch. -/
theorem lt_walkCount_of_injective (hfin : ∀ v, {w | Γ.adj v w ≠ 0}.Finite) {p : ℕ}
    (f : Fin (p + 1 + 1 + 1) → V) (hinj : Function.Injective f)
    (hf : ∀ a b : Fin (p + 1 + 1 + 1), ArmRel p 1 a b → Γ.adj (f a) (f b) ≠ 0)
    (hbase : f 0 = Γ.base) : stemClosed (p + 1) < Γ.walkCount (2 * (p + 1)) Γ.base := by
  have h := walkCount_le_of_embedding (D := threeArmTree p 1 1) hfin ⟨f, hinj⟩ (fun a b => by
    rw [threeArmTree_adj]
    split_ifs with h
    · exact Nat.one_le_iff_ne_zero.2 (hf a b h)
    · exact Nat.zero_le _) hbase (2 * (p + 1)) 0
  change _ ≤ Γ.walkCount _ (f 0) at h
  rw [hbase] at h
  exact (branchesAt_threeArm (p := p) le_rfl le_rfl).2.trans_le h

/-- The closed walks of length zero. -/
theorem walkCount_zero_eq : Γ.walkCount (2 * 0) Γ.base = stemClosed 0 := by
  rw [mul_zero, walkCount_zero_base]
  decide

/-- The cycles branch at the base. -/
theorem branchesAt_affineDynkinA {n : ℕ} (hn : 1 ≤ n) : BranchesAt (affineDynkinA n) 0 := by
  refine ⟨fun j hj => by rw [Nat.le_zero.1 hj, walkCount_zero_eq], ?_⟩
  obtain rfl | h2 : n = 1 ∨ 2 ≤ n := by omega
  · rw [zero_add, walkCount_two_mul]
    simp only [walkCount_one]
    decide
  · have hl : (Fin.last n) + 1 = 0 := Fin.last_add_one n
    have hv : ∀ a : Fin 3, ((![0, 1, Fin.last n] : Fin 3 → Fin (n + 1)) a).val =
        (![0, 1, n] : Fin 3 → ℕ) a := fun a => by
      fin_cases a
      · rfl
      · exact Nat.mod_eq_of_lt (show 1 < n + 1 by omega)
      · rfl
    refine lt_walkCount_of_injective (fun v => Set.toFinite _) ![0, 1, Fin.last n] ?_ ?_ rfl
    · intro a b h
      have h' := congrArg Fin.val h
      rw [hv, hv] at h'
      fin_cases a <;> fin_cases b <;> simp at h' ⊢ <;> omega
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [ArmRel, affineDynkinA, hl]

/-- The two-sided path branches at the base. -/
theorem branchesAt_dynkinAInftyInfty : BranchesAt dynkinAInftyInfty 0 := by
  refine ⟨fun j hj => by rw [Nat.le_zero.1 hj, walkCount_zero_eq], ?_⟩
  refine lt_walkCount_of_injective (fun v => (Set.toFinite {v - 1, v + 1}).subset fun w hw => ?_)
    ![0, 1, -1] (by decide) ?_ rfl
  · by_contra h
    refine hw (SmallNormGraph.ofSimpleGraph_adj_eq _ _ zero_le_one (iff_of_false ?_ zero_ne_one))
    rw [SimpleGraph.fromRel_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    omega
  · intro a b h
    refine adj_fromRel_ne_zero _ _ ?_
    revert h
    fin_cases a <;> fin_cases b <;> simp [ArmRel]

/-- The extended diagrams of type `D` branch next to the base. -/
theorem branchesAt_affineDynkinD {n : ℕ} (hn : 4 ≤ n) : BranchesAt (affineDynkinD n) 1 := by
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact walkCount_zero_eq
    · exact (isEnd_affineDynkinD hn).walkCount_two.trans (by decide)
  · let f : Fin 4 → Fin (n + 1) := fun a => ⟨![0, 1, 2, n] a, by fin_cases a <;> simp <;> omega⟩
    refine lt_walkCount_of_injective (fun v => Set.toFinite _) f ?_ ?_ rfl
    · intro a b h
      have h' := congrArg Fin.val h
      simp only [f] at h'
      fin_cases a <;> fin_cases b <;> simp at h' ⊢ <;> omega
    · intro a b h
      refine adj_fromRel_ne_zero _ _ ?_
      rw [ne_eq, Fin.ext_iff]
      simp only [f]
      revert h
      fin_cases a <;> fin_cases b <;> simp [ArmRel] <;> omega

/-- The infinite diagram of type `D` branches next to the base. -/
theorem branchesAt_dynkinDInfty : BranchesAt dynkinDInfty 1 := by
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact walkCount_zero_eq
    · exact isEnd_dynkinDInfty.walkCount_two.trans (by decide)
  · refine lt_walkCount_of_injective (fun v => (Set.finite_Iic (v + 2)).subset fun w hw => ?_)
      ![0, 2, 1, 3] (by decide) ?_ rfl
    · by_contra h
      refine hw (SmallNormGraph.ofSimpleGraph_adj_eq _ _ zero_le_one (iff_of_false ?_ zero_ne_one))
      rw [SimpleGraph.fromRel_adj]
      simp only [Set.mem_Iic] at h
      omega
    · intro a b h
      refine adj_fromRel_ne_zero _ _ ?_
      revert h
      fin_cases a <;> fin_cases b <;> simp [ArmRel]

/-- The walks on the one-sided path. -/
theorem walkCount_dynkinAInfty : ∀ j v, dynkinAInfty.walkCount j v = stemWalk j v := by
  intro j
  induction j with
  | zero =>
    intro v
    rw [walkCount_zero]
    rfl
  | succ j ih =>
    have hadj : ∀ v w : ℕ, dynkinAInfty.adj v w = if v + 1 = w ∨ w + 1 = v then 1 else 0 :=
      fun v w => SmallNormGraph.ofSimpleGraph_adj_eq _ _ (by split_ifs <;> omega) (by
        rw [SimpleGraph.fromRel_adj]
        split_ifs with h
        · exact iff_of_true ⟨by omega, h⟩ rfl
        · exact iff_of_false (fun h' => h h'.2) not_false)
    intro v
    rcases v with _ | v
    · rw [dynkinAInfty.walkCount_succ_eq_sum j 0 {1} fun w hw => by
        rw [hadj] at hw
        rw [Finset.mem_singleton]
        by_contra hne
        exact hw (if_neg (by omega)), Finset.sum_singleton, ih, hadj]
      simp [stemWalk]
    · rw [dynkinAInfty.walkCount_succ_eq_sum j (v + 1) {v, v + 2} fun w hw => by
        rw [hadj] at hw
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        exact hw (if_neg (by omega)), Finset.sum_pair (by omega), ih, ih, hadj, hadj]
      simp [stemWalk]

/-- The closed walks at the end of the one-sided path. -/
theorem walkCount_dynkinAInfty_two_mul (j : ℕ) :
    dynkinAInfty.walkCount (2 * j) dynkinAInfty.base = stemClosed j := by
  have h := walkCount_threeArm_of_le (p := 2 * j) (q := 0) (r := 0) le_rfl 0
  have h2 := walkCount_threeArm_two_mul (p := 2 * j) (q := 0) (r := 0) (j := j) (by omega)
  rw [walkCount_dynkinAInfty, ← h2]
  exact ((if_pos (Nat.zero_le _)).symm.trans h.symm)

/-- The one-sided path has no branch. -/
theorem not_branchesAt_dynkinAInfty (p : ℕ) : ¬ BranchesAt dynkinAInfty p := fun h =>
  h.2.ne' (walkCount_dynkinAInfty_two_mul _)

/-! ### The diagram from its first branch -/

variable (hΓ : IsMarkedDiagram Γ)

include hΓ

/-- The diagrams by the place of the first branch. -/
theorem IsMarkedDiagram.cases_of_branchesAt {p : ℕ} (hp : BranchesAt Γ p) :
    (p = 0 ∧ ((∃ n, 1 ≤ n ∧ Γ.Isomorphic (affineDynkinA n)) ∨ Γ.Isomorphic dynkinAInftyInfty)) ∨
      (p = 1 ∧ ((∃ n, 4 ≤ n ∧ Γ.Isomorphic (affineDynkinD n)) ∨ Γ.Isomorphic dynkinDInfty)) ∨
      (p = 2 ∧ Γ.Isomorphic affineDynkinE6) ∨ (p = 3 ∧ Γ.Isomorphic affineDynkinE7) ∨
      (p = 5 ∧ Γ.Isomorphic affineDynkinE8) := by
  rcases hΓ with ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | h | h | h | h | h | h
  · exact .inl ⟨hp.unique ((branchesAt_affineDynkinA hn).of_isomorphic h), .inl ⟨n, hn, h⟩⟩
  · exact .inr (.inl ⟨hp.unique ((branchesAt_affineDynkinD hn).of_isomorphic h), .inl ⟨n, hn, h⟩⟩)
  · exact .inr (.inr (.inl ⟨hp.unique ((branchesAt_threeArm (by omega) (by omega)).of_isomorphic h),
      h⟩))
  · exact .inr (.inr (.inr (.inl ⟨hp.unique
      ((branchesAt_threeArm (by omega) (by omega)).of_isomorphic h), h⟩)))
  · exact .inr (.inr (.inr (.inr ⟨hp.unique
      ((branchesAt_threeArm (by omega) (by omega)).of_isomorphic h), h⟩)))
  · exact absurd (hp.of_isomorphic (isomorphic_symm h)) (not_branchesAt_dynkinAInfty p)
  · exact .inl ⟨hp.unique (branchesAt_dynkinAInftyInfty.of_isomorphic h), .inr h⟩
  · exact .inr (.inl ⟨hp.unique (branchesAt_dynkinDInfty.of_isomorphic h), .inr h⟩)

end FurtherTheorems.IndexFour
