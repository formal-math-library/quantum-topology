import Canon.Lemmas.LMO.TreeClosure
import Canon.Lemmas.LMO.ForestSymm

/-!
# The element `T_5^2` of Le, Murakami and Ohtsuki

Five legs are divided into two groups of at least two in ten ways: two legs and the three
others. On the two legs `T_2` is the edge joining them, and on the three others `T_3` is one half
of the tripod on them, taken in increasing order. So `T_5^2` is one half of the sum of ten
graphs, an edge and a tripod side by side: this is Figure 14 of the source.

## Main definitions

* `LMO.edgeTripod v hv`: the graph with an edge joining the legs `v 0` and `v 1` and a tripod on
  the legs `v 2`, `v 3`, `v 4`, for a list `v` of the five legs without repetition.

## Main results

* `LMO.forest_two_five_terms`: `T_5^2` is one half of the sum of the ten graphs, listed.
* `LMO.forest_two_five`: the same, the ten graphs being given by the ten bijections `σ` of the
  five legs with `σ 0 < σ 1` and `σ 2 < σ 3 < σ 4`.
-/

noncomputable section

namespace LMO

open Jacobi

open tree forest

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The element `T` on two legs is the edge joining them. -/
theorem treeOn_eq_strut {β : Type} [Fintype β] [LinearOrder β] [DecidableEq β] (e : Fin 2 ≃o β) :
    treeOn R β = Space.relabelLegs R e.toEquiv (strut.cls R) := by
  rw [← relabelLegs_treeOn R e, treeOn_fin R 0, tree_zero, eq_strut (comb 1)]

/-- The element `T` on three legs is one half of the tripod on them, in increasing order. -/
theorem treeOn_eq_tripod {γ : Type} [Fintype γ] [LinearOrder γ] [DecidableEq γ] (e : Fin 3 ≃o γ) :
    treeOn R γ = algebraMap ℚ R (1 / 2) • Space.relabelLegs R e.toEquiv (Diagram.tripod.cls R) := by
  rw [← relabelLegs_treeOn R e, treeOn_fin R 1, tree_one, map_smul]

/-- The points of a finite set `B` of an ordered set, in increasing order, when they are the
values of a strictly increasing function `f` on `Fin n`. -/
def memIso {α : Type} [LinearOrder α] {n : ℕ} (B : Finset α) (f : Fin n → α)
    (hf : StrictMono f) (hB : ∀ a, a ∈ B ↔ ∃ i, f i = a) : Fin n ≃o {a // a ∈ B} :=
  StrictMono.orderIsoOfSurjective (fun i => (⟨f i, (hB _).2 ⟨i, rfl⟩⟩ : {a // a ∈ B}))
    (fun _ _ h => hf h) (fun a => by
      obtain ⟨i, hi⟩ := (hB a.1).1 a.2
      exact ⟨i, Subtype.ext hi⟩)

/-- The points outside a finite set `B` of an ordered set, in increasing order, when they are
the values of a strictly increasing function `f` on `Fin n`. -/
def notMemIso {α : Type} [LinearOrder α] {n : ℕ} (B : Finset α) (f : Fin n → α)
    (hf : StrictMono f) (hB : ∀ a, a ∉ B ↔ ∃ i, f i = a) : Fin n ≃o {a // a ∉ B} :=
  StrictMono.orderIsoOfSurjective (fun i => (⟨f i, (hB _).2 ⟨i, rfl⟩⟩ : {a // a ∉ B}))
    (fun _ _ h => hf h) (fun a => by
      obtain ⟨i, hi⟩ := (hB a.1).1 a.2
      exact ⟨i, Subtype.ext hi⟩)

/-- The term of `T_5^2` for a group `B` of two legs: one half of the graph with an edge on the
two legs of `B` and a tripod on the three others, in increasing order. -/
theorem forest_two_five_term_two (B : Finset (Fin 5)) (E : Fin 2 ⊕ Fin 3 ≃ Fin 5)
    (h₁ : StrictMono (fun i => E (Sum.inl i))) (h₂ : StrictMono (fun j => E (Sum.inr j)))
    (hB : ∀ x, E x ∈ B ↔ x.isLeft) :
    Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (treeOn R {a // a ∈ B}) (forest R 1 {a // a ∉ B})) =
      algebraMap ℚ R (1 / 2) • ((strut.sum Diagram.tripod).relabelLegs E).cls R := by
  have hB₁ : ∀ a, a ∈ B ↔ ∃ i, E (Sum.inl i) = a := fun a => by
    obtain ⟨x, rfl⟩ := E.surjective a
    rw [hB]
    rcases x with i | j
    · exact iff_of_true rfl ⟨i, rfl⟩
    · exact iff_of_false (by simp) (by simp)
  have hB₂ : ∀ a, a ∉ B ↔ ∃ j, E (Sum.inr j) = a := fun a => by
    obtain ⟨x, rfl⟩ := E.surjective a
    rw [hB]
    rcases x with i | j
    · exact iff_of_false (by simp) (by simp)
    · exact iff_of_true (by simp) ⟨j, rfl⟩
  rw [forest_one, treeOn_eq_strut R (memIso B _ h₁ hB₁),
    treeOn_eq_tripod R (notMemIso B _ h₂ hB₂), map_smul, map_smul, Space.union_relabelLegs,
    relabelLegs_relabelLegs, Space.union_cls_cls, Space.relabelLegs_cls]
  congr 3
  ext x
  rcases x with i | j <;> rfl

/-- The term of `T_5^2` for a group `B` of three legs: one half of the graph with a tripod on
the three legs of `B`, in increasing order, and an edge on the two others. -/
theorem forest_two_five_term_three (B : Finset (Fin 5)) (E : Fin 2 ⊕ Fin 3 ≃ Fin 5)
    (h₁ : StrictMono (fun i => E (Sum.inl i))) (h₂ : StrictMono (fun j => E (Sum.inr j)))
    (hB : ∀ x, E x ∈ B ↔ x.isRight) :
    Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (treeOn R {a // a ∈ B}) (forest R 1 {a // a ∉ B})) =
      algebraMap ℚ R (1 / 2) • ((strut.sum Diagram.tripod).relabelLegs E).cls R := by
  have hB₁ : ∀ a, a ∉ B ↔ ∃ i, E (Sum.inl i) = a := fun a => by
    obtain ⟨x, rfl⟩ := E.surjective a
    rw [hB]
    rcases x with i | j
    · exact iff_of_true (by simp) ⟨i, rfl⟩
    · exact iff_of_false (by simp) (by simp)
  have hB₂ : ∀ a, a ∈ B ↔ ∃ j, E (Sum.inr j) = a := fun a => by
    obtain ⟨x, rfl⟩ := E.surjective a
    rw [hB]
    rcases x with i | j
    · exact iff_of_false (by simp) (by simp)
    · exact iff_of_true rfl ⟨j, rfl⟩
  rw [forest_one, treeOn_eq_tripod R (memIso B _ h₂ hB₂),
    treeOn_eq_strut R (notMemIso B _ h₁ hB₁), map_smul, LinearMap.smul_apply, map_smul,
    Space.union_relabelLegs, relabelLegs_relabelLegs, ← Space.union_comm, relabelLegs_relabelLegs,
    Space.union_cls_cls, Space.relabelLegs_cls]
  congr 3
  ext x
  rcases x with i | j <;> rfl

/-- The term of `T_5^2` for a group of more than three of the five legs vanishes. -/
theorem forest_two_five_term_eq_zero (B : Finset (Fin 5)) (hB : 3 < B.card) :
    Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (treeOn R {a // a ∈ B}) (forest R 1 {a // a ∉ B})) = 0 := by
  have h2 : Fintype.card {a // a ∉ B} < 2 * 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    omega
  rw [forest_eq_zero R 1 _ h2, map_zero, map_zero]

/-- The names of the legs of an edge and a tripod side by side that a list `v` of the five legs
without repetition gives: the ends of the edge are named `v 0` and `v 1`, and the legs `0`, `1`,
`2` of the tripod are named `v 2`, `v 3`, `v 4`. -/
def edgeTripod.legs (v : Fin 5 → Fin 5) (hv : Function.Injective v) : Fin 2 ⊕ Fin 3 ≃ Fin 5 :=
  finSumFinEquiv.trans (Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv))

/-- The graph on five legs given by a list `v` of the legs without repetition: an edge joining
the legs `v 0` and `v 1`, and a tripod with the legs `v 2`, `v 3`, `v 4`, in this order
counterclockwise. -/
def edgeTripod (v : Fin 5 → Fin 5) (hv : Function.Injective v) :
    Diagram (Fin 0 ⊕ Fin 1) (Fin 5) :=
  (strut.sum Diagram.tripod).relabelLegs (edgeTripod.legs v hv)

/-- The term of `T_5^2` for the group of the two legs `v 0 < v 1`, the other legs being
`v 2 < v 3 < v 4`. -/
theorem forest_two_five_term_edge (B : Finset (Fin 5)) (v : Fin 5 → Fin 5)
    (hv : Function.Injective v) (h₁ : v 0 < v 1) (h₂ : v 2 < v 3) (h₃ : v 3 < v 4)
    (hB : ∀ i, v i ∈ B ↔ i < 2) :
    Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (treeOn R {a // a ∈ B}) (forest R 1 {a // a ∉ B})) =
      algebraMap ℚ R (1 / 2) • (edgeTripod v hv).cls R := by
  refine forest_two_five_term_two R B (edgeTripod.legs v hv) ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact h₁ | exact absurd hij (by decide)
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact h₂ | exact h₃ | exact h₂.trans h₃ | exact absurd hij (by decide)
  · rintro (i | j)
    · exact (hB _).trans (by fin_cases i <;> decide)
    · exact (hB _).trans (by fin_cases j <;> decide)

/-- The term of `T_5^2` for the group of the three legs `v 2 < v 3 < v 4`, the other legs being
`v 0 < v 1`. -/
theorem forest_two_five_term_tripod (B : Finset (Fin 5)) (v : Fin 5 → Fin 5)
    (hv : Function.Injective v) (h₁ : v 0 < v 1) (h₂ : v 2 < v 3) (h₃ : v 3 < v 4)
    (hB : ∀ i, v i ∈ B ↔ 2 ≤ i) :
    Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (treeOn R {a // a ∈ B}) (forest R 1 {a // a ∉ B})) =
      algebraMap ℚ R (1 / 2) • (edgeTripod v hv).cls R := by
  refine forest_two_five_term_three R B (edgeTripod.legs v hv) ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact h₁ | exact absurd hij (by decide)
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact h₂ | exact h₃ | exact h₂.trans h₃ | exact absurd hij (by decide)
  · rintro (i | j)
    · exact (hB _).trans (by fin_cases i <;> decide)
    · exact (hB _).trans (by fin_cases j <;> decide)

/-- `T_5^2` is one half of the sum of ten graphs: for each choice of two of the five legs, the
edge joining them and the tripod on the three other legs, taken in increasing order. -/
theorem forest_two_five_terms :
    forest R 2 (Fin 5) = algebraMap ℚ R (1 / 2) •
      ((edgeTripod ![0, 1, 2, 3, 4] (by decide)).cls R +
        (edgeTripod ![0, 2, 1, 3, 4] (by decide)).cls R +
        (edgeTripod ![0, 3, 1, 2, 4] (by decide)).cls R +
        (edgeTripod ![0, 4, 1, 2, 3] (by decide)).cls R +
        (edgeTripod ![1, 2, 0, 3, 4] (by decide)).cls R +
        (edgeTripod ![1, 3, 0, 2, 4] (by decide)).cls R +
        (edgeTripod ![1, 4, 0, 2, 3] (by decide)).cls R +
        (edgeTripod ![2, 3, 0, 1, 4] (by decide)).cls R +
        (edgeTripod ![2, 4, 0, 1, 3] (by decide)).cls R +
        (edgeTripod ![3, 4, 0, 1, 2] (by decide)).cls R) := by
  rw [forest]
  refine (Finset.sum_congr (s₂ := {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 3, 4}, {0, 2, 4},
    {0, 2, 3}, {0, 1, 4}, {0, 1, 3}, {0, 1, 2}, {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4},
    {0, 2, 3, 4}, {0, 1, 2, 3, 4}}) (by decide) fun _ _ => rfl).trans ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  refine (show _ = _ from
    (congrArg₂ HAdd.hAdd
      (forest_two_five_term_edge R {0, 1} ![0, 1, 2, 3, 4] (by decide) (by decide) (by decide)
        (by decide) (by decide))
      (congrArg₂ HAdd.hAdd
      (forest_two_five_term_edge R {0, 2} ![0, 2, 1, 3, 4] (by decide) (by decide) (by decide)
        (by decide) (by decide))
      (congrArg₂ HAdd.hAdd
      (forest_two_five_term_edge R {0, 3} ![0, 3, 1, 2, 4] (by decide) (by decide) (by decide)
        (by decide) (by decide))
      (congrArg₂ HAdd.hAdd
      (forest_two_five_term_edge R {0, 4} ![0, 4, 1, 2, 3] (by decide) (by decide) (by decide)
        (by decide) (by decide))
      (congrArg₂ HAdd.hAdd
      (forest_two_five_term_tripod R {0, 3, 4} ![1, 2, 0, 3, 4] (by decide) (by decide) (by decide)
        (by decide) (by decide))
      (congrArg₂ HAdd.hAdd
      (forest_two_five_term_tripod R {0, 2, 4} ![1, 3, 0, 2, 4] (by decide) (by decide) (by decide)
        (by decide) (by decide))
      (congrArg₂ HAdd.hAdd
      (forest_two_five_term_tripod R {0, 2, 3} ![1, 4, 0, 2, 3] (by decide) (by decide) (by decide)
        (by decide) (by decide))
      (congrArg₂ HAdd.hAdd
      (forest_two_five_term_tripod R {0, 1, 4} ![2, 3, 0, 1, 4] (by decide) (by decide) (by decide)
        (by decide) (by decide))
      (congrArg₂ HAdd.hAdd
      (forest_two_five_term_tripod R {0, 1, 3} ![2, 4, 0, 1, 3] (by decide) (by decide) (by decide)
        (by decide) (by decide))
      (congrArg₂ HAdd.hAdd
      (forest_two_five_term_tripod R {0, 1, 2} ![3, 4, 0, 1, 2] (by decide) (by decide) (by decide)
        (by decide) (by decide))
      (congrArg₂ HAdd.hAdd
      (forest_two_five_term_eq_zero R {0, 1, 2, 3} (by decide))
      (congrArg₂ HAdd.hAdd
      (forest_two_five_term_eq_zero R {0, 1, 2, 4} (by decide))
      (congrArg₂ HAdd.hAdd
      (forest_two_five_term_eq_zero R {0, 1, 3, 4} (by decide))
      (congrArg₂ HAdd.hAdd
      (forest_two_five_term_eq_zero R {0, 2, 3, 4} (by decide))
      (forest_two_five_term_eq_zero R {0, 1, 2, 3, 4} (by decide))))))))))))))))).trans ?_
  simp only [add_zero, ← smul_add, add_assoc]

/-- A bijection `σ` of five points with `σ 0 < σ 1` and `σ 2 < σ 3 < σ 4` is one of ten: it is
given by the two points `σ 0 < σ 1`. -/
theorem shuffle_cases (σ : Equiv.Perm (Fin 5)) (h₁ : σ 0 < σ 1) (h₂ : σ 2 < σ 3)
    (h₃ : σ 3 < σ 4) :
    ⇑σ = ![0, 1, 2, 3, 4] ∨ ⇑σ = ![0, 2, 1, 3, 4] ∨ ⇑σ = ![0, 3, 1, 2, 4] ∨
      ⇑σ = ![0, 4, 1, 2, 3] ∨ ⇑σ = ![1, 2, 0, 3, 4] ∨ ⇑σ = ![1, 3, 0, 2, 4] ∨
      ⇑σ = ![1, 4, 0, 2, 3] ∨ ⇑σ = ![2, 3, 0, 1, 4] ∨ ⇑σ = ![2, 4, 0, 1, 3] ∨
      ⇑σ = ![3, 4, 0, 1, 2] := by
  have key : ∀ a b c d e : Fin 5, a < b → c < d → d < e → a ≠ c → a ≠ d → a ≠ e → b ≠ c →
      b ≠ d → b ≠ e →
      (![a, b, c, d, e] : Fin 5 → Fin 5) = ![0, 1, 2, 3, 4] ∨
        ![a, b, c, d, e] = ![0, 2, 1, 3, 4] ∨ ![a, b, c, d, e] = ![0, 3, 1, 2, 4] ∨
        ![a, b, c, d, e] = ![0, 4, 1, 2, 3] ∨ ![a, b, c, d, e] = ![1, 2, 0, 3, 4] ∨
        ![a, b, c, d, e] = ![1, 3, 0, 2, 4] ∨ ![a, b, c, d, e] = ![1, 4, 0, 2, 3] ∨
        ![a, b, c, d, e] = ![2, 3, 0, 1, 4] ∨ ![a, b, c, d, e] = ![2, 4, 0, 1, 3] ∨
        ![a, b, c, d, e] = ![3, 4, 0, 1, 2] := by
    decide
  have hσ : ⇑σ = ![σ 0, σ 1, σ 2, σ 3, σ 4] := by
    funext i
    fin_cases i <;> rfl
  rw [hσ]
  exact key _ _ _ _ _ h₁ h₂ h₃ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide))

/-- The bijection of five points given by a list of them without repetition. -/
def edgeTripod.perm (v : Fin 5 → Fin 5) (hv : Function.Injective v) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)

/-- A bijection of five points whose values are listed by `v` is the bijection given by the list
`v`. -/
theorem edgeTripod.perm_eq {σ : Equiv.Perm (Fin 5)} {v : Fin 5 → Fin 5}
    (hv : Function.Injective v) (h : ⇑σ = v) : σ = edgeTripod.perm v hv :=
  Equiv.ext fun i => congrFun h i

/-- Figure 14 of Le, Murakami and Ohtsuki: `T_5^2` is one half of the sum, over the ten ways of
naming the legs of an edge and a tripod side by side by the points `0, …, 4` in which the two
ends of the edge are named in increasing order and so are the three legs of the tripod, of the
graph so named. -/
theorem forest_two_five :
    forest R 2 (Fin 5) = algebraMap ℚ R (1 / 2) •
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 5))).filter
          (fun σ => σ 0 < σ 1 ∧ σ 2 < σ 3 ∧ σ 3 < σ 4),
        ((strut.sum Diagram.tripod).relabelLegs (finSumFinEquiv.trans σ)).cls R := by
  have hS : (Finset.univ : Finset (Equiv.Perm (Fin 5))).filter
      (fun σ => σ 0 < σ 1 ∧ σ 2 < σ 3 ∧ σ 3 < σ 4) =
      {edgeTripod.perm ![0, 1, 2, 3, 4] (by decide), edgeTripod.perm ![0, 2, 1, 3, 4] (by decide),
        edgeTripod.perm ![0, 3, 1, 2, 4] (by decide), edgeTripod.perm ![0, 4, 1, 2, 3] (by decide),
        edgeTripod.perm ![1, 2, 0, 3, 4] (by decide), edgeTripod.perm ![1, 3, 0, 2, 4] (by decide),
        edgeTripod.perm ![1, 4, 0, 2, 3] (by decide), edgeTripod.perm ![2, 3, 0, 1, 4] (by decide),
        edgeTripod.perm ![2, 4, 0, 1, 3] (by decide),
        edgeTripod.perm ![3, 4, 0, 1, 2] (by decide)} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact (shuffle_cases σ h₁ h₂ h₃).imp (edgeTripod.perm_eq _) <| Or.imp (edgeTripod.perm_eq _) <|
        Or.imp (edgeTripod.perm_eq _) <| Or.imp (edgeTripod.perm_eq _) <|
        Or.imp (edgeTripod.perm_eq _) <| Or.imp (edgeTripod.perm_eq _) <|
        Or.imp (edgeTripod.perm_eq _) <| Or.imp (edgeTripod.perm_eq _) <|
        Or.imp (edgeTripod.perm_eq _) (edgeTripod.perm_eq _)
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  rw [hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, forest_two_five_terms]
  simp only [add_assoc]
  rfl

end LMO

end
