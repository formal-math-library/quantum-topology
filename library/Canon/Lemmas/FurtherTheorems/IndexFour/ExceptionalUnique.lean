import Canon.Lemmas.Checks.LambdaLattice.Loops
import Canon.Lemmas.Checks.LambdaLattice.TemperleyLiebJones
import Canon.Lemmas.Checks.PrincipalGraph.AffineExceptional
import Canon.Lemmas.LambdaLattice.CommutingSquaresTracial
import Canon.Lemmas.FurtherTheorems.IndexFour.TwinForkLattice
import Canon.Lemmas.SmallIndexSubfactors.TemperleyLiebJones
import Canon.Lemmas.Subfactor.Chirality.ForkWalks

/-!
# One λ-lattice of index four for each of `E₆`, `E₇`, `E₈`, `A∞` and `D∞`

The closed walks on the extended diagrams `E₇` and `E₈` and on the infinite diagram `D∞` are those
of a chain that forks with a leaf, at the depths `4`, `6` and `2`. The extended diagram `E₆` forks
at the depth `3` into two branches of the same weight. The closed walks on `A∞` are the Catalan
numbers.

## Main results

* `FurtherTheorems.IndexFour.isomorphic_affineDynkinE6`, `isomorphic_affineDynkinE7`,
  `isomorphic_affineDynkinE8`, `isomorphic_dynkinAInfty`, `isomorphic_dynkinDInfty`: standard
  λ-lattices of modulus two with one of these principal graphs are isomorphic.
-/

open Module LambdaLattice PointedGraph

namespace FurtherTheorems.IndexFour

/-- The edge counts of the infinite diagram of type `D`. -/
theorem adj_dynkinDInfty (i j : ℕ) : dynkinDInfty.adj i j =
    if i = 0 ∧ j = 2 ∨ j = 0 ∧ i = 2 ∨ 1 ≤ i ∧ i + 1 = j ∨ 1 ≤ j ∧ j + 1 = i then 1 else 0 := by
  simp only [dynkinDInfty, ofSimpleGraph, SimpleGraph.adjMatrix_apply, SimpleGraph.fromRel_adj]
  split_ifs <;> omega

/-- One step of a walk on the infinite diagram of type `D`. -/
theorem walkCount_dynkinDInfty_succ (k v : ℕ) : dynkinDInfty.walkCount (k + 1) v =
    if v ≤ 1 then dynkinDInfty.walkCount k 2 else
      (if v = 2 then dynkinDInfty.walkCount k 0 else 0) +
        dynkinDInfty.walkCount k (v - 1) + dynkinDInfty.walkCount k (v + 1) := by
  split_ifs with h1 h2
  · rw [walkCount_succ_eq_sum _ _ _ {2} fun w hw => by
      rw [adj_dynkinDInfty] at hw
      have := of_not_not fun h => hw (if_neg h)
      rw [Finset.mem_singleton]
      omega]
    rw [Finset.sum_singleton, adj_dynkinDInfty, if_pos (by omega), mul_one]
  · subst h2
    rw [walkCount_succ_eq_sum _ _ _ {0, 1, 3} fun w hw => by
      rw [adj_dynkinDInfty] at hw
      have := of_not_not fun h => hw (if_neg h)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega]
    simp [adj_dynkinDInfty, add_assoc]
  · rw [walkCount_succ_eq_sum _ _ _ {v - 1, v + 1} fun w hw => by
      rw [adj_dynkinDInfty] at hw
      have := of_not_not fun h => hw (if_neg h)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega]
    rw [Finset.sum_pair (by omega), adj_dynkinDInfty, adj_dynkinDInfty, if_pos (by omega),
      if_pos (by omega), mul_one, mul_one, zero_add]

/-- The first closed walks on the infinite diagram of type `D`. -/
theorem walkCount_dynkinDInfty :
    dynkinDInfty.walkCount 2 0 = 1 ∧ dynkinDInfty.walkCount 4 0 = 3 ∧
      dynkinDInfty.walkCount 6 0 = 10 := by
  have h0 : ∀ v, dynkinDInfty.walkCount 0 v = if v = 0 then 1 else 0 := fun v =>
    dynkinDInfty.walkCount_zero v
  simp [walkCount_dynkinDInfty_succ, h0]

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- The dimensions of a λ-lattice are the numbers of closed walks on its principal graph. -/
theorem finrank_alg_eq_walkCount {V : Type*} {Γ : PointedGraph V}
    (h : Γ.Isomorphic L.principalGraph) (k : ℕ) :
    finrank ℂ (L.alg 0 k) = Γ.walkCount (2 * k) Γ.base := by
  obtain ⟨e, he, hadj⟩ := h
  rw [Checks.finrank_alg_eq_walkCount, ← he, Γ.walkCount_congr _ e he hadj]

/-- A tree with three arms gives the dimensions of a fork. -/
theorem hasFork_threeArmTree {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hd : L.modulus = 2) (h : (threeArmTree p q r).Isomorphic L.principalGraph) :
    HasFork L (p + 1) where
  two_le := by omega
  modulus_eq := hd
  finrank_lt k hk := (finrank_alg_eq_walkCount h k).trans
    (Subfactor.walkCount_threeArm_eq_catalan (by omega))
  finrank_self := (finrank_alg_eq_walkCount h _).trans (Subfactor.walkCount_threeArm_fork hq hr)

/-- The extended diagram `E₆` forks into two branches of the same weight. -/
theorem isTwinFork_affineDynkinE6 (hst : L.IsStandard) (hd : L.modulus = 2)
    (h : affineDynkinE6.Isomorphic L.principalGraph) : IsTwinFork L := by
  have hfork : HasFork L 3 := hasFork_threeArmTree one_le_two one_le_two one_le_two hd h
  have hG := hfork.isGraded hst
  refine ⟨hfork, hst, ((finrank_alg_eq_walkCount h 4).trans (Subfactor.walkCount_threeArm_fork_succ
    one_le_two one_le_two one_le_two)).le, ?_⟩
  obtain ⟨e, he, hadj⟩ := h
  have hw : ∀ v, L.wgraph.wt (e v) = ![1, 2, 3, 2, 1, 2, 1] v := fun v => by
    have h1 := (Checks.AffineDynkinE6.eigenvalue_eq_two (f := fun v => L.wgraph.wt (e v))
      (fun v => hG.wt_pos _) fun v => by
        have := hG.eigen (e v) (Finset.univ.map e.toEmbedding) fun w _ => by simp
        rw [Finset.sum_map] at this
        rw [← this]
        exact Finset.sum_congr rfl fun w _ => by rw [← hadj]; rfl).2 v
    have h0 : L.wgraph.wt (e 0) = 1 := (congrArg L.wgraph.wt he).trans hG.wt_base
    rwa [h0, mul_one] at h1
  obtain ⟨c, hc⟩ := hfork.isChain hst
  obtain ⟨P, Q, hf⟩ := exists_isFork hG hc (hfork.sum_adj_sq_eq hst hc)
  have hsum := (wt_add_wt_of_isFork hG hf).1
  -- the vertex of weight three is the end of the chain
  have hlt : ∀ v, L.wgraph.depth v = 3 → L.wgraph.wt v ≤ 2 := fun v hv => by
    have hthree : ∀ w, 2 < L.wgraph.wt w → w = e 2 := fun w hw2 => by
      obtain ⟨i, rfl⟩ := e.surjective w
      rw [hw] at hw2
      fin_cases i <;> first | rfl | (norm_num at hw2)
    by_contra hcon
    have e1 := hthree v (not_le.1 hcon)
    have e2 := hthree (c 2) (by rw [wt_chain_eq hG hc (by omega)]; norm_num)
    have := (hc.1 2 (by omega)).1
    rw [e2, ← e1, hv] at this
    omega
  intro v hv
  have hP := hlt P hf.depth_left
  have hQ := hlt Q hf.depth_right
  norm_num at hsum
  change L.wgraph.wt v = 2
  rcases (hf.depth_iff v).1 hv with rfl | rfl
  · exact le_antisymm hP (by linarith)
  · exact le_antisymm hQ (by linarith)

/-- A tree with three arms, one of them of one edge, gives the dimensions of a fork with a leaf. -/
theorem isLeafFork_threeArmTree {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : L.modulus = 2)
    (h : (threeArmTree p q 1).Isomorphic L.principalGraph) : IsLeafFork L (p + 1) where
  toHasFork := hasFork_threeArmTree hp hq le_rfl hd h
  finrank_succ := by
    rw [finrank_alg_eq_walkCount h]
    refine (Subfactor.walkCount_threeArm_fork_succ hp hq le_rfl).trans_le ?_
    rw [if_neg (show ¬2 ≤ 1 by omega), Nat.add_assoc]
    gcongr
    split_ifs <;> omega

/-- **Uniqueness for `E₆`.** -/
theorem isomorphic_affineDynkinE6 (hst : L.IsStandard) (hst' : L'.IsStandard)
    (hd : L.modulus = 2) (hd' : L'.modulus = 2) (h : affineDynkinE6.Isomorphic L.principalGraph)
    (h' : affineDynkinE6.Isomorphic L'.principalGraph) : L.Isomorphic L' :=
  (isTwinFork_affineDynkinE6 hst hd h).isomorphic (isTwinFork_affineDynkinE6 hst' hd' h')

/-- **Uniqueness for `E₇`.** -/
theorem isomorphic_affineDynkinE7 (hst : L.IsStandard) (hst' : L'.IsStandard)
    (hd : L.modulus = 2) (hd' : L'.modulus = 2) (h : affineDynkinE7.Isomorphic L.principalGraph)
    (h' : affineDynkinE7.Isomorphic L'.principalGraph) : L.Isomorphic L' :=
  (isLeafFork_threeArmTree (by omega) (by omega) hd h).isomorphic_of_isStandard
    (isLeafFork_threeArmTree (by omega) (by omega) hd' h') hst hst' (by omega) (by omega)

/-- **Uniqueness for `E₈`.** -/
theorem isomorphic_affineDynkinE8 (hst : L.IsStandard) (hst' : L'.IsStandard)
    (hd : L.modulus = 2) (hd' : L'.modulus = 2) (h : affineDynkinE8.Isomorphic L.principalGraph)
    (h' : affineDynkinE8.Isomorphic L'.principalGraph) : L.Isomorphic L' :=
  (isLeafFork_threeArmTree (by omega) (by omega) hd h).isomorphic_of_isStandard
    (isLeafFork_threeArmTree (by omega) (by omega) hd' h') hst hst' (by omega) (by omega)

/-- **Uniqueness for `A∞`.** -/
theorem isomorphic_dynkinAInfty (hd : L.modulus = 2) (hd' : L'.modulus = 2)
    (h : dynkinAInfty.Isomorphic L.principalGraph)
    (h' : dynkinAInfty.Isomorphic L'.principalGraph) : L.Isomorphic L' :=
  isomorphic_toCommutingSquareLattice_iff.1 (_root_.Checks.TemperleyLiebJones.isomorphic
    ((SmallIndexSubfactors.isTemperleyLiebJones_iff_finrank L hd.ge).2 fun k =>
      (finrank_alg_eq_walkCount h k).trans
        (SmallIndexSubfactors.walkCount_dynkinAInfty_two_mul k))
    ((SmallIndexSubfactors.isTemperleyLiebJones_iff_finrank L' hd'.ge).2 fun k =>
      (finrank_alg_eq_walkCount h' k).trans
        (SmallIndexSubfactors.walkCount_dynkinAInfty_two_mul k)) (hd.trans hd'.symm))

/-- An infinite principal graph has vertices of every depth. -/
theorem exists_fst_eq [Infinite L.PrincipalVertex] (hst : L.IsStandard) (k : ℕ) :
    ∃ v : L.PrincipalVertex, v.1 = k := by
  by_contra hcon
  push Not at hcon
  have hlt : ∀ m, ∀ v : L.PrincipalVertex, v.1 = m → m < k := by
    intro m
    induction m with
    | zero => exact fun v hv => Nat.pos_of_ne_zero fun hk => hcon v (hv.trans hk.symm)
    | succ m ih =>
      intro v hv
      obtain ⟨u, hu, -⟩ := (L.isGraded_wgraph hst).exists_parent v (by change v.1 ≠ 0; omega)
      change u.1 + 1 = v.1 at hu
      exact lt_of_le_of_ne (ih u (by omega)) fun hk => hcon v (hv.trans hk)
  refine Set.infinite_univ (α := L.PrincipalVertex)
    (((Set.finite_Iio k).biUnion fun m _ => L.finite_setOf_fst_eq m).subset fun v _ => ?_)
  exact Set.mem_biUnion (hlt _ v rfl) rfl

/-- The infinite diagram of type `D` gives the dimensions of a fork with a leaf at the depth two. -/
theorem isLeafFork_dynkinDInfty (hd : L.modulus = 2)
    (h : dynkinDInfty.Isomorphic L.principalGraph) : IsLeafFork L 2 := by
  obtain ⟨h2, h4, h6⟩ := walkCount_dynkinDInfty
  have hw := finrank_alg_eq_walkCount h
  refine ⟨⟨le_rfl, hd, fun k hk => ?_, (hw 2).trans (h4.trans (by rw [catalan_two]))⟩,
    ((hw 3).trans h6).le.trans (by rw [catalan_three])⟩
  interval_cases k
  · rw [hw, mul_zero, walkCount_zero_base, catalan_zero]
  · rw [catalan_one]
    exact (hw 1).trans h2

/-- **Uniqueness for `D∞`.** -/
theorem isomorphic_dynkinDInfty (hst : L.IsStandard) (hst' : L'.IsStandard)
    (hd : L.modulus = 2) (hd' : L'.modulus = 2) (h : dynkinDInfty.Isomorphic L.principalGraph)
    (h' : dynkinDInfty.Isomorphic L'.principalGraph) : L.Isomorphic L' := by
  have := h.choose.infinite_iff.1 inferInstance
  have := h'.choose.infinite_iff.1 inferInstance
  exact (isLeafFork_dynkinDInfty hd h).isomorphic_of_isStandard (isLeafFork_dynkinDInfty hd' h')
    hst hst' (fun _ => exists_fst_eq hst) fun _ => exists_fst_eq hst'

end FurtherTheorems.IndexFour
