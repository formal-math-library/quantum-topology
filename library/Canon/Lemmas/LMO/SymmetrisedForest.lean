import Canon.Lemmas.LMO.ForestSymm
import Canon.Lemmas.LMO.Trees

/-!
# The elements `T_m^n` under symmetrisation of their legs

A tree with an internal vertex has two legs at one vertex, and by AS the exchange of these legs
changes its sign. So a linear map which does not see the names of the legs kills all such trees,
and of an element `T_m^n` it sees only the forests of struts: it kills `T_m^n` for `m ≠ 2n`. This is
a step in the proof of Lemma 1.1 of Bar-Natan, Garoufalidis, Rozansky and Thurston, The Århus
integral of rational homology 3-spheres III.

## Main results

* `Jacobi.Diagram.cls_relabelLegs_swap`: AS for two legs at one vertex.
* `LMO.apply_forest_eq_zero_of_ne`: a leg-symmetric linear map kills `T_m^n` for `m ≠ 2n`.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V L : Type*}

/-- Exchanging the two half-edges which lead to two legs at one vertex is the same as exchanging
the names of these legs. -/
theorem conj_swap_eq_relabelLegs_swap [DecidableEq V] [DecidableEq L] (D : Diagram V L) {v : V}
    {i j : Fin 3} {a b : L} (ha : D.pair (Sum.inl (v, i)) = Sum.inr a)
    (hb : D.pair (Sum.inl (v, j)) = Sum.inr b) :
    D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) =
      D.relabelLegs (Equiv.swap a b) := by
  have ha' : D.pair (Sum.inr a) = Sum.inl (v, i) := by rw [← ha, D.pair_pair]
  have hb' : D.pair (Sum.inr b) = Sum.inl (v, j) := by rw [← hb, D.pair_pair]
  have hl : legEquiv V (Equiv.swap a b) =
      Equiv.swap (Sum.inr a : HalfEdge V L) (Sum.inr b) := by
    ext (x | l)
    · simp [legEquiv, Equiv.swap_apply_of_ne_of_ne]
    · simp only [legEquiv, Equiv.sumCongr_apply, Sum.map_inr, Equiv.swap_apply_def,
        Sum.inr.injEq]
      split_ifs <;> rfl
  have key : ∀ x, D.pair (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x) =
      Equiv.swap (Sum.inr a) (Sum.inr b) (D.pair x) := by
    intro x
    rw [D.pair_injective.map_swap, ha, hb]
  have key' : ∀ x, D.pair (Equiv.swap (Sum.inr a) (Sum.inr b) x) =
      Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (D.pair x) := by
    intro x
    rw [D.pair_injective.map_swap, ha', hb']
  refine Diagram.ext fun y => ?_
  simp only [conj, relabelLegs, hl, map_pair, Equiv.symm_swap]
  rw [key, key']
  rcases D.pair y with x | l <;> simp only [Equiv.swap_apply_def] <;> split_ifs <;> simp_all

variable (R : Type*) [CommRing R]

/-- AS for two legs at one vertex: exchanging their names changes the sign of the class. -/
theorem cls_relabelLegs_swap [Fintype V] [DecidableEq V] [DecidableEq L] (D : Diagram V L) {v : V}
    {i j : Fin 3} {a b : L} (hij : i ≠ j) (ha : D.pair (Sum.inl (v, i)) = Sum.inr a)
    (hb : D.pair (Sum.inl (v, j)) = Sum.inr b) :
    Space.relabelLegs R (Equiv.swap a b) (D.cls R) = - D.cls R := by
  rw [Space.relabelLegs_cls, ← conj_swap_eq_relabelLegs_swap D ha hb, cls_swap_slots D v hij]

end Diagram

end Jacobi

namespace LMO

open Jacobi tree forest

variable (R : Type*) [CommRing R] [Algebra ℚ R] {M : Type*} [AddCommGroup M] [Module R M]

omit [Algebra ℚ R] in
/-- The first hanging leg of a comb is at the same vertex as its first leg. -/
theorem relabelLegs_swap_comb {k : ℕ} (τ : Equiv.Perm (Fin (k + 1))) :
    Space.relabelLegs R (Equiv.swap 0 (τ 0).castSucc.succ) ((comb τ).cls R) =
      - (comb τ).cls R := by
  refine Diagram.cls_relabelLegs_swap R (comb τ) (v := 0) (i := 0) (j := 1) (by decide) ?_ ?_
  · change combFun τ (Sum.inl (0, 0)) = _
    rw [combFun_inl_zero, dif_pos (by simp)]
  · rfl

/-- A linear map which does not see the names of the legs kills `T_m` for `m ≥ 3`. -/
theorem apply_treeOn_eq_zero {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    (Φ : Space R α →ₗ[R] M)
    (hΦ : ∀ (σ : Equiv.Perm α) (x : Space R α), Φ (Space.relabelLegs R σ x) = Φ x)
    (h : 3 ≤ Fintype.card α) : Φ (treeOn R α) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card α = k + 1 + 2 := ⟨Fintype.card α - 3, by omega⟩
  rw [treeOn_eq R α (k + 1) hk, tree, map_sum, map_sum]
  refine Finset.sum_eq_zero fun τ _ => ?_
  set e := (Fintype.orderIsoFinOfCardEq α hk).toEquiv
  set x := (comb τ).cls R
  set s := Equiv.swap (0 : Fin (k + 1 + 2)) (τ 0).castSucc.succ
  have hneg : Φ (Space.relabelLegs R e x) = - Φ (Space.relabelLegs R e x) := by
    have h' : Space.relabelLegs R (e.symm.trans (s.trans e)) (Space.relabelLegs R e x) =
        - Space.relabelLegs R e x := by
      rw [relabelLegs_relabelLegs,
        show e.trans (e.symm.trans (s.trans e)) = s.trans e by ext a; simp,
        ← relabelLegs_relabelLegs, relabelLegs_swap_comb, map_neg]
    calc Φ (Space.relabelLegs R e x)
        = Φ (Space.relabelLegs R (e.symm.trans (s.trans e)) (Space.relabelLegs R e x)) :=
          (hΦ _ _).symm
      _ = - Φ (Space.relabelLegs R e x) := by rw [h', map_neg]
  have h2 : (2 : R) • Φ (Space.relabelLegs R e x) = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact hneg
  have hu : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (algebraMap ℚ R)
  rw [map_smul, map_smul, hu.smul_eq_zero.1 h2, smul_zero]

/-- A linear map on the graphs with legs `α`, read on the graphs with legs in `B` by adding a
fixed graph with the other legs. -/
def unionPullback {α : Type} [Fintype α] [DecidableEq α] (Φ : Space R α →ₗ[R] M) (B : Finset α)
    (y : Space R {a // a ∉ B}) : Space R {a // a ∈ B} →ₗ[R] M :=
  (Φ ∘ₗ Space.relabelLegs R (Equiv.sumCompl (· ∈ B))) ∘ₗ (Space.union R).flip y

omit [Algebra ℚ R] in
/-- For a map blind to the names of legs, relabelling the legs in `B` does not change the pullback.
-/
theorem unionPullback_relabelLegs {α : Type} [Fintype α] [DecidableEq α]
    (Φ : Space R α →ₗ[R] M)
    (hΦ : ∀ (σ : Equiv.Perm α) (x : Space R α), Φ (Space.relabelLegs R σ x) = Φ x)
    (B : Finset α) (y : Space R {a // a ∉ B}) (σ : Equiv.Perm {a // a ∈ B})
    (x : Space R {a // a ∈ B}) :
    unionPullback R Φ B y (Space.relabelLegs R σ x) = unionPullback R Φ B y x := by
  change Φ (Space.relabelLegs R _ (Space.union R (Space.relabelLegs R σ x) y)) =
    Φ (Space.relabelLegs R _ (Space.union R x y))
  rw [Space.union_relabelLegs_left, relabelLegs_relabelLegs,
    show (Equiv.sumCongr σ (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ B)) =
      (Equiv.sumCompl (· ∈ B)).trans (Equiv.Perm.ofSubtype σ) by
      ext (a | a)
      · simp [Equiv.Perm.ofSubtype_apply_coe]
      · simp [Equiv.Perm.ofSubtype_apply_of_not_mem _ a.2],
    ← relabelLegs_relabelLegs, hΦ]

/-- A term of `T_m^(n+1)` whose first group has three or more legs dies under a linear map which
does not see the names of the legs. -/
theorem apply_union_treeOn_eq_zero {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    (Φ : Space R α →ₗ[R] M)
    (hΦ : ∀ (σ : Equiv.Perm α) (x : Space R α), Φ (Space.relabelLegs R σ x) = Φ x)
    (B : Finset α) (hB : 3 ≤ B.card) (y : Space R {a // a ∉ B}) :
    Φ (Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
      (Space.union R (treeOn R {a // a ∈ B}) y)) = 0 :=
  apply_treeOn_eq_zero R (unionPullback R Φ B y) (unionPullback_relabelLegs R Φ hΦ B y)
    (by rw [Fintype.card_coe]; exact hB)

/-- A linear map on the graphs with legs `α`, read on the graphs with legs outside `B` by adding
a fixed graph with legs in `B`. -/
def unionPullbackRight {α : Type} [Fintype α] [DecidableEq α] (Φ : Space R α →ₗ[R] M)
    (B : Finset α) (x : Space R {a // a ∈ B}) : Space R {a // a ∉ B} →ₗ[R] M :=
  (Φ ∘ₗ Space.relabelLegs R (Equiv.sumCompl (· ∈ B))) ∘ₗ Space.union R x

omit [Algebra ℚ R] in
/-- For a map blind to the names of legs, relabelling the legs outside `B` does not change the
pullback. -/
theorem unionPullbackRight_relabelLegs {α : Type} [Fintype α] [DecidableEq α]
    (Φ : Space R α →ₗ[R] M)
    (hΦ : ∀ (σ : Equiv.Perm α) (x : Space R α), Φ (Space.relabelLegs R σ x) = Φ x)
    (B : Finset α) (x : Space R {a // a ∈ B}) (σ : Equiv.Perm {a // a ∉ B})
    (y : Space R {a // a ∉ B}) :
    unionPullbackRight R Φ B x (Space.relabelLegs R σ y) = unionPullbackRight R Φ B x y := by
  change Φ (Space.relabelLegs R _ (Space.union R x (Space.relabelLegs R σ y))) =
    Φ (Space.relabelLegs R _ (Space.union R x y))
  conv_lhs => rw [← relabelLegs_refl (R := R) x, Space.union_relabelLegs]
  rw [relabelLegs_relabelLegs,
    show (Equiv.sumCongr (Equiv.refl _) σ).trans (Equiv.sumCompl (· ∈ B)) =
      (Equiv.sumCompl (· ∈ B)).trans (Equiv.Perm.ofSubtype σ) by
      ext (a | a)
      · change (a : α) = Equiv.Perm.ofSubtype σ (a : α)
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem (f := σ) (show ¬ ((a : α) ∉ B) from fun h' => h' a.2)]
      · simp [Equiv.Perm.ofSubtype_apply_coe],
    ← relabelLegs_relabelLegs, hΦ]

/-- A linear map which does not see the names of the legs kills `T_m^n` unless `m = 2n`: the
trees with a vertex die, and `n` struts have `2n` ends. -/
theorem apply_forest_eq_zero_of_ne (n : ℕ) :
    ∀ (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] (Φ : Space R α →ₗ[R] M),
      (∀ (σ : Equiv.Perm α) (x : Space R α), Φ (Space.relabelLegs R σ x) = Φ x) →
      Fintype.card α ≠ 2 * n → Φ (forest R n α) = 0 := by
  induction n with
  | zero =>
    intro α _ _ _ Φ _ h
    rw [forest, dif_neg (by simpa using h), map_zero]
  | succ n ih =>
    intro α _ _ _ Φ hΦ h
    rw [forest, map_sum]
    refine Finset.sum_eq_zero fun B hB => ?_
    have hB2 : 2 ≤ B.card := (Finset.mem_filter.mp hB).2.1
    rcases hB2.eq_or_lt with h2 | h3
    · refine ih {a // a ∉ B} (unionPullbackRight R Φ B (treeOn R {a // a ∈ B}))
        (unionPullbackRight_relabelLegs R Φ hΦ B _) ?_
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
      have := B.card_le_univ
      omega
    · exact apply_union_treeOn_eq_zero R Φ hΦ B h3 _

end LMO

end
