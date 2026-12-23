import Canon.LMO.Tree
import Canon.Jacobi.Contract
import Canon.Jacobi.Truncation
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Perm.Fin

/-!
# Values of the trees of Le, Murakami and Ohtsuki and of contractions

Lemmas for computing with the elements `T_m` and `T_m^n` and with the contraction of legs: the
empty graph is a unit for the union, the elements `T_2`, `T_3`, `T_4`, the element `T_m^1 = T_m`,
the vanishing of `T_m^n` for `m < 2n`, graphs without trivalent vertices given by a matching of
their legs, and the circle obtained by closing a strut.
-/

noncomputable section

namespace LMO

open Jacobi

open tree forest

variable (R : Type*) [CommRing R]


/-- The renaming of half-edges that removes an empty second summand from a disjoint union. -/
theorem sum_nil_map {V β γ α : Type*} [IsEmpty γ] (D : Diagram V β) (e : β ⊕ γ ≃ α) :
    ((D.sum (Diagram.nil (Fin 0) γ)).relabelLegs e).relabel (Equiv.sumEmpty V (Fin 0)) =
      D.relabelLegs ((Equiv.sumEmpty β γ).symm.trans e) := by
  rw [Diagram.relabelLegs, Diagram.relabel, Diagram.map_map, Diagram.relabelLegs]
  ext y
  have hsymm : ((Diagram.legEquiv (V ⊕ Fin 0) e).trans
      (Diagram.vertexEquiv α (Equiv.sumEmpty V (Fin 0)))).symm y =
      Diagram.sumEquiv V (Fin 0) β γ (Sum.inl
        ((Diagram.legEquiv V ((Equiv.sumEmpty β γ).symm.trans e)).symm y)) := by
    rw [Equiv.symm_apply_eq]
    rcases y with ⟨v, i⟩ | a
    · rfl
    · change _ = Sum.inr (e (Sum.inl ((Equiv.sumEmpty β γ) (e.symm a))))
      rcases h : e.symm a with b | c
      · have : a = e (Sum.inl b) := by rw [← h, Equiv.apply_symm_apply]
        rw [this]
        rfl
      · exact isEmptyElim c
  rw [Diagram.map_pair, hsymm, Diagram.sum_pair_inl, Diagram.map_pair]
  rcases D.pair ((Diagram.legEquiv V ((Equiv.sumEmpty β γ).symm.trans e)).symm y) with
    ⟨v, i⟩ | l <;> rfl

/-- The empty graph is a unit for the union, on the right. -/
theorem union_nil_right {β γ α : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq α]
    [IsEmpty γ] (e : β ⊕ γ ≃ α) (x : Space R β) :
    Space.relabelLegs R e (Space.union R x ((Diagram.nil (Fin 0) γ).cls R)) =
      Space.relabelLegs R ((Equiv.sumEmpty β γ).symm.trans e) x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    rw [← Diagram.cls_fin, Space.union_cls_cls, Space.relabelLegs_cls, Space.relabelLegs_cls,
      ← sum_nil_map, Diagram.cls_relabel]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- Renaming the legs twice is renaming them once. -/
theorem relabelLegs_relabelLegs {L M N : Type*} [DecidableEq L] [DecidableEq M] [DecidableEq N]
    (e : L ≃ M) (e' : M ≃ N) (x : Space R L) :
    Space.relabelLegs R e' (Space.relabelLegs R e x) = Space.relabelLegs R (e.trans e') x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    rw [← Diagram.cls_fin, Space.relabelLegs_cls, Space.relabelLegs_cls, Space.relabelLegs_cls]
    congr 1
    apply Diagram.ext
    intro y
    rcases y with ⟨v, i⟩ | l <;> simp [Diagram.relabelLegs, Diagram.legEquiv, Diagram.map_pair]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- Renaming the legs by the identity changes nothing. -/
theorem relabelLegs_refl {L : Type*} [DecidableEq L] (x : Space R L) :
    Space.relabelLegs R (Equiv.refl L) x = x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    rw [← Diagram.cls_fin, Space.relabelLegs_cls]
    congr 1
    apply Diagram.ext
    intro y
    rcases y with ⟨v, i⟩ | l <;> simp [Diagram.relabelLegs, Diagram.legEquiv]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- The tree of the permutation of one point is the tripod. -/
theorem comb_one : comb (1 : Equiv.Perm (Fin 1)) = Diagram.tripod := by
  apply Diagram.ext
  decide

/-- The identity has no descent. -/
theorem descents_one (k : ℕ) : descents (1 : Equiv.Perm (Fin k)) = 0 := by
  unfold descents
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro j - ⟨h, hlt⟩
  simp [Fin.lt_def] at hlt

/-- The transposition of two points has one descent. -/
theorem descents_swap : descents (Equiv.swap (0 : Fin 2) 1) = 1 := by decide

variable [Algebra ℚ R]

/-- `T_2` is the strut, the edge joining its two legs. -/
theorem tree_zero : tree R 0 = (comb (1 : Equiv.Perm (Fin 0))).cls R := by
  unfold tree
  rw [Fintype.sum_unique, Subsingleton.elim (default : Equiv.Perm (Fin 0)) 1, descents_one]
  simp

/-- `T_3` is one half of the tripod. -/
theorem tree_one : tree R 1 = algebraMap ℚ R (1 / 2) • Diagram.tripod.cls R := by
  unfold tree
  rw [Fintype.sum_unique, Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1, descents_one,
    comb_one]
  norm_num

/-- `T_4` is one third of the tree of the identity minus one sixth of the tree of the
transposition. -/
theorem tree_two :
    tree R 2 = algebraMap ℚ R (1 / 3) • (comb (1 : Equiv.Perm (Fin 2))).cls R -
      algebraMap ℚ R (1 / 6) • (comb (Equiv.swap (0 : Fin 2) 1)).cls R := by
  unfold tree
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [h, Finset.sum_pair (by decide), descents_one, descents_swap, sub_eq_add_neg, ← neg_smul,
    ← map_neg]
  norm_num

/-- `T_m^n` vanishes when `m < 2n`: every group needs two legs. -/
theorem forest_eq_zero (n : ℕ) :
    ∀ (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α],
      Fintype.card α < 2 * n → forest R n α = 0 := by
  induction n with
  | zero => intro α _ _ _ h; omega
  | succ n ih =>
    intro α _ _ _ h
    rw [forest]
    refine Finset.sum_eq_zero fun B hB => ?_
    have hB2 : 2 ≤ B.card := (Finset.mem_filter.mp hB).2.1
    have hc : Fintype.card {a // a ∉ B} = Fintype.card α - B.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hle := Finset.card_le_univ B
    rw [ih {a // a ∉ B} (by omega), map_zero, map_zero]

/-- The element `T` on a set of `k + 2` legs is `T_{k+2}` with its legs named in increasing
order. -/
theorem treeOn_eq (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] (k : ℕ)
    (h : Fintype.card α = k + 2) :
    treeOn R α = Space.relabelLegs R (Fintype.orderIsoFinOfCardEq α h).toEquiv (tree R k) := by
  have hk : k = Fintype.card α - 2 := by omega
  subst hk
  unfold treeOn
  rw [dif_pos (by omega)]

/-- The element `T` is carried along an isomorphism of ordered sets of legs. -/
theorem relabelLegs_treeOn {β α : Type} [Fintype β] [LinearOrder β] [DecidableEq β] [Fintype α]
    [LinearOrder α] [DecidableEq α] (e : β ≃o α) :
    Space.relabelLegs R e.toEquiv (treeOn R β) = treeOn R α := by
  have hc : Fintype.card β = Fintype.card α := Fintype.card_congr e.toEquiv
  by_cases h : 2 ≤ Fintype.card β
  · obtain ⟨k, hk⟩ : ∃ k, Fintype.card β = k + 2 := ⟨Fintype.card β - 2, by omega⟩
    rw [treeOn_eq R β k hk, treeOn_eq R α k (hc ▸ hk), relabelLegs_relabelLegs]
    have he : (Fintype.orderIsoFinOfCardEq β hk).trans e =
        Fintype.orderIsoFinOfCardEq α (hc ▸ hk) := Subsingleton.elim _ _
    rw [← he]
    rfl
  · unfold treeOn
    rw [dif_neg h, dif_neg (by omega), map_zero]

/-- The points of a finite ordered set, as the subtype of the points in the whole set. -/
def univIso (α : Type) [Fintype α] [LinearOrder α] :
    {a // a ∈ (Finset.univ : Finset α)} ≃o α where
  toEquiv := Equiv.subtypeUnivEquiv Finset.mem_univ
  map_rel_iff' := Iff.rfl

/-- The term of `T_m^1` in which the single group consists of all the legs. -/
theorem forest_one_term (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] :
    Space.relabelLegs R (Equiv.sumCompl (· ∈ (Finset.univ : Finset α)))
        (Space.union R (treeOn R {a // a ∈ (Finset.univ : Finset α)})
          (forest R 0 {a // a ∉ (Finset.univ : Finset α)})) = treeOn R α := by
  have : IsEmpty {a // a ∉ (Finset.univ : Finset α)} := ⟨fun a => a.2 (Finset.mem_univ _)⟩
  have h0 : Fintype.card {a // a ∉ (Finset.univ : Finset α)} = 0 := Fintype.card_eq_zero
  have hf : forest R 0 {a // a ∉ (Finset.univ : Finset α)} =
      (Diagram.nil (Fin 0) {a // a ∉ (Finset.univ : Finset α)}).cls R := by
    rw [forest, dif_pos h0]
  have he : (Equiv.sumEmpty {a // a ∈ (Finset.univ : Finset α)}
      {a // a ∉ (Finset.univ : Finset α)}).symm.trans
        (Equiv.sumCompl (· ∈ (Finset.univ : Finset α))) = (univIso α).toEquiv :=
    Equiv.ext fun a => rfl
  rw [hf, union_nil_right, he, relabelLegs_treeOn]

/-- With one group, `T_m^1` is `T_m`. -/
theorem forest_one (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] :
    forest R 1 α = treeOn R α := by
  rw [forest]
  by_cases h2 : 2 ≤ Fintype.card α
  · rw [Finset.sum_eq_single_of_mem Finset.univ, forest_one_term]
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rwa [Finset.card_univ],
        fun x => ⟨x, Finset.mem_univ x, le_rfl⟩⟩
    · intro B _ hB
      have hne : Fintype.card {a // a ∉ B} ≠ 0 := by
        obtain ⟨a, ha⟩ : ∃ a, a ∉ B := by
          by_contra hcon
          exact hB (Finset.eq_univ_iff_forall.mpr fun a => by_contra fun ha => hcon ⟨a, ha⟩)
        have : Nonempty {a // a ∉ B} := ⟨⟨a, ha⟩⟩
        exact Fintype.card_ne_zero
      rw [forest, dif_neg hne, map_zero, map_zero]
  · unfold treeOn
    rw [dif_neg h2]
    refine Finset.sum_eq_zero fun B hB => ?_
    have := (Finset.mem_filter.mp hB).2.1
    have := Finset.card_le_univ B
    omega

/-- The graph without trivalent vertices on the legs `0, …, n - 1` in which an edge joins the
leg `i` to the leg `f i`. -/
def chords {n : ℕ} (f : Fin n → Fin n) (hf : ∀ i, f (f i) = i) (hf' : ∀ i, f i ≠ i) :
    Diagram (Fin 0) (Fin n) where
  pair := Function.Involutive.toPerm (Sum.map id f) (by
    rintro (x | i)
    · rfl
    · exact congrArg Sum.inr (hf i))
  pair_pair := by
    rintro (x | i)
    · rfl
    · exact congrArg Sum.inr (hf i)
  pair_ne := by
    rintro (⟨v, _⟩ | i) h
    · exact v.elim0
    · exact hf' i (Sum.inr_injective h)

/-- The strut: one edge joining the legs `0` and `1`. -/
def strut : Diagram (Fin 0) (Fin 2) := chords ![1, 0] (by decide) (by decide)

/-- When every leg is glued, no leg is left. -/
def noLegs {L : Type*} (m : L → L) (h : ∀ l, m l ≠ l) : {l : L // m l = l} ≃ Empty :=
  haveI : IsEmpty {l : L // m l = l} := ⟨fun l => h l.1 l.2⟩
  Equiv.equivEmpty _

/-- A graph with two legs and no trivalent vertex is the strut. -/
theorem eq_strut (D : Diagram (Fin 0) (Fin 2)) : D = strut := by
  have key : ∀ i : Fin 2, D.pair (Sum.inr i) = Sum.inr (![1, 0] i) := by
    intro i
    rcases h : D.pair (Sum.inr i) with ⟨v, _⟩ | j
    · exact v.elim0
    · have hne : j ≠ i := fun hji => D.pair_ne (Sum.inr i) (by rw [h, hji])
      congr 1
      fin_cases i <;> fin_cases j <;> simp_all
  apply Diagram.ext
  rintro (⟨v, _⟩ | i)
  · exact v.elim0
  · rw [key]
    rfl

/-- Gluing the two ends of a strut, the only graph with two legs and no trivalent
vertex, closes one circle. -/
theorem glueLoops_strut (D : Diagram (Fin 0) (Fin 2)) : D.glueLoops ![1, 0] = 1 := by
  rw [eq_strut D]
  decide

omit [Algebra ℚ R] in
/-- Gluing the two ends of a strut gives a circle, which is `δ` times the empty graph. -/
theorem contract_strut (δ : R) :
    Space.relabelLegs R (noLegs ![1, 0] (by decide))
        (Space.contract R δ ![1, 0] (by decide) (Space.of R 0 strut)) = δ • 1 := by
  rw [Space.contract_of, glueLoops_strut, pow_one, map_smul, Space.relabelLegs_cls,
    Space.one_def]
  congr 2
  exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim]

/-- The number of graphs without trivalent vertices in a combination of graphs without legs. -/
def aug : Space R Empty →ₗ[R] R :=
  Space.lift (fun n _ => if n = 0 then 1 else 0) (fun _ _ _ => rfl)
    (fun n _ v _ _ _ => by
      have hn : n ≠ 0 := fun h => (h ▸ v).elim0
      simp [hn])
    (fun n _ v _ _ _ => by
      have hn : n ≠ 0 := fun h => (h ▸ v).elim0
      simp [hn])

omit [Algebra ℚ R] in
/-- The empty graph counts as one. -/
theorem aug_one : aug R 1 = 1 := by
  rw [Space.one_def, Diagram.cls_fin]
  exact Space.lift_of _ _ _ _ 0 _

end LMO

end
