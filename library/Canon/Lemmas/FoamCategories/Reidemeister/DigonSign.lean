/-
The sign of a digon: a step of thickness one with two runs there and back.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.StepCrossings
import Canon.Lemmas.FoamCategories.Reidemeister.StepDual

/-!
# The sign of a digon

A membrane of thickness one closes a digon of two thin edges: the first web runs forward along a
first part of the cycle, with one pigment, and backward along the rest, with another.  The weights
of such a step and of the step back have the product one over the difference of the two pigments,
the one that runs backward first.

* `FoamCat.turnFlow_of_digon`: where the pigments leave the cycle.
* `FoamCat.ncard_upCrossings_digon`: the splits that the step removes.
* `FoamCat.transferWeight_of_digon`: **the product of the two weights.**
-/

open GlFoam Triangulation LinkPoly.FoamEvaluation

namespace FoamCat

/-- The place before a place of a cycle. -/
theorem val_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : Fin n) :
    ((k - 1 : Fin n) : ℕ) = if (k : ℕ) = 0 then n - 1 else (k : ℕ) - 1 := by
  obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  exact (Fin.coe_sub_one k).trans (if_congr Fin.ext_iff rfl rfl)

variable {n : ℕ} [NeZero n] {N m : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ}
  (h : IsCycleStep Γ Γ' 1 P false) (D : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
  (c : Colouring N h.foam) {p q : Fin N} (hm : m + 1 < n)
  (hside : ∀ i k, Γ.pigmentFlow ((h.slab D).bottomPigments c) i (P k) (P (k + 1)) =
    if (k : ℕ) ≤ m then if i = q then 1 else 0 else -if i = p then 1 else 0)
include hm hside

/-- **Where the pigments leave the cycle**: both come in at the first point and leave at the point
where the runs meet. -/
theorem turnFlow_of_digon (i : Fin N) (k : Fin n) :
    turnFlow Γ ((h.slab D).bottomPigments c) P i k =
      if (k : ℕ) = 0 then -((if i = q then 1 else 0) + if i = p then 1 else 0)
      else if (k : ℕ) = m + 1 then (if i = q then 1 else 0) + if i = p then 1 else 0 else 0 := by
  have e := hside i (k - 1)
  rw [sub_add_cancel, val_sub_one h.three_le] at e
  rw [turnFlow, e, hside]
  have := k.isLt
  have := h.three_le
  split_ifs <;> omega

omit hm in
/-- The first web runs forward and then backward. -/
theorem netFlow_of_digon (k : Fin n) :
    Γ.netFlow (P k) (P (k + 1)) = if (k : ℕ) ≤ m then 1 else -1 := by
  rw [← Γ.sum_pigmentFlow _ ((h.slab D).isColouring_bottomPigments c).1]
  simp only [hside]
  split_ifs <;> simp

/-- The membrane has the pigment that runs backward. -/
theorem membrane_of_digon : c.1 h.membraneFacet = {p} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (h.card_membrane c)
  let k : Fin n := ⟨m + 1, hm⟩
  have hk : ¬ (k : ℕ) ≤ m := by simp [k]
  have e := h.netFlow_side k
  rw [netFlow_of_digon h D c hside, if_neg hk] at e
  have e' := h.pigmentFlow_side D c p k
  rw [pigmentFlow_eq_zero_of_netFlow ((h.slab D).isColouring_topPigments c)
    (e.trans (by norm_num)), hside, if_neg hk, if_pos rfl, ha] at e'
  rw [ha]
  split_ifs at e' with hp
  · rw [Finset.mem_singleton.1 hp]
  · omega

open Classical in
/-- **The splits of the first web** are those of the second and, for one order of the pigments,
the first point of the cycle. -/
theorem ncard_upCrossings_digon (hpq : p ≠ q) (i j : Fin N) :
    (Γ.upCrossings ((h.slab D).bottomPigments c) i j).ncard =
      (Γ'.upCrossings ((h.slab D).topPigments c) i j).ncard + if i = q ∧ j = p then 1 else 0 := by
  have turn := turnFlow_of_digon h D c hm hside
  have hS := membrane_of_digon h D c hm hside
  have net := netFlow_of_digon h D c hside
  have side' := h.pigmentFlow_side D c
  set γ := (h.slab D).bottomPigments c
  set γ' := (h.slab D).topPigments c
  have hγ : Γ.IsColouring γ := (h.slab D).isColouring_bottomPigments c
  have hγ' : Γ'.IsColouring γ' := (h.slab D).isColouring_topPigments c
  have turn' : ∀ x k, turnFlow Γ' γ' P x k = turnFlow Γ γ P x k :=
    turnFlow_step h.injective h.three_le (h.isPigmentStep D c)
  simp only [hS, Finset.mem_singleton, hside] at side'
  have three := h.three_le
  have prev := fun k : Fin n => val_sub_one three k
  -- away from the cycle
  have off : ∀ x, (∀ k, P k ≠ x) → (x ∈ Γ.upCrossings γ i j ↔ x ∈ Γ'.upCrossings γ' i j) := by
    intro x hx
    have flow : ∀ a b, Γ'.pigmentFlow γ' a x b = Γ.pigmentFlow γ a x b := fun a b => by
      have e : Γ'.pigmentFlow γ' a x b =
          Γ.pigmentFlow γ a x b + if a ∈ c.1 h.membraneFacet then polygonTurns P x b else 0 :=
        h.isPigmentStep D c a x b
      rw [e, polygonTurns_eq_zero_of_not_corner hx, ite_self, add_zero]
    have net : ∀ b, Γ'.netFlow b x = Γ.netFlow b x := fun b => by
      rw [← Γ'.sum_pigmentFlow γ' hγ'.1, ← Γ.sum_pigmentFlow γ hγ.1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Γ'.pigmentFlow_swap γ' a x b, flow, ← Γ.pigmentFlow_swap γ a x b]
    simp only [mem_upCrossings_iff_flow, flow, net]
  -- on the cycle the second web has no split
  have none' : ∀ k, P k ∉ Γ'.upCrossings γ' i j := by
    intro k hk
    obtain ⟨a, r, s, -, hr, hs, ht⟩ := mem_upCrossings_iff_flow.1 hk
    obtain ⟨o, ho, hall⟩ := exists_leg h.injective h.three_le hγ' h.symm.valence
      (fun k => (h.joins_side k).symm) k
    have out : ∀ {x t}, Γ'.pigmentFlow γ' x (P k) t = 1 →
        t = if (k : ℕ) ≤ m then P (k + 1) else o := by
      intro x t hx
      obtain ⟨e, he, rfl, -⟩ := exists_segment_of_pigmentFlow hx
      rcases hall e _ (by rw [he]) with h' | h' | h'
      · rw [h', side'] at hx
        split_ifs at hx ⊢ <;> first | exact h' | omega
      · have e₁ := side' x (k - 1)
        rw [sub_add_cancel] at e₁
        rw [h', Γ'.pigmentFlow_swap, e₁] at hx
        split_ifs at hx <;> omega
      · rw [h', ← ho, turn', turn] at hx
        rw [if_neg]
        · exact h'
        · intro hk'
          rw [if_neg (show ¬ (k : ℕ) = m + 1 by omega)] at hx
          split_ifs at hx <;> omega
    rw [out hr, out hs] at ht
    exact not_turnsLeft_self _ _ ht
  -- the first web has one at the first point at most
  have none : ∀ k : Fin n, (k : ℕ) ≠ 0 → P k ∉ Γ.upCrossings γ i j := by
    intro k hk0 hk
    obtain ⟨a, r, s, -, hr, hs, ht⟩ := mem_upCrossings_iff_flow.1 hk
    obtain ⟨o, ho, hall⟩ := exists_leg h.injective h.three_le hγ h.valence h.joins_side k
    have out : ∀ {x t}, Γ.pigmentFlow γ x (P k) t = 1 →
        t = if (k : ℕ) ≤ m then P (k + 1) else if (k : ℕ) = m + 1 then o else P (k - 1) := by
      intro x t hx
      obtain ⟨e, he, rfl, -⟩ := exists_segment_of_pigmentFlow hx
      rcases hall e _ (by rw [he]) with h' | h' | h'
      · rw [h', hside] at hx
        split_ifs at hx ⊢ <;> first | exact h' | omega
      · have e₁ := hside x (k - 1)
        rw [sub_add_cancel, prev, if_neg hk0] at e₁
        rw [h', Γ.pigmentFlow_swap, e₁] at hx
        split_ifs at hx ⊢ <;> first | exact h' | omega
      · rw [h', ← ho, turn, if_neg hk0] at hx
        split_ifs at hx ⊢ <;> first | exact h' | omega
    rw [out hr, out hs] at ht
    exact not_turnsLeft_self _ _ ht
  have first : P 0 ∈ Γ.upCrossings γ i j ↔ i = q ∧ j = p := by
    obtain ⟨o, ho, hall⟩ := exists_leg h.injective h.three_le hγ h.valence h.joins_side 0
    have z : ((0 : Fin n) : ℕ) = 0 := by simp
    have leg : ∀ x, Γ.pigmentFlow γ x (P 0) o =
        -((if x = q then 1 else 0) + if x = p then 1 else 0) := fun x => by
      rw [← ho, turn, if_pos z]
    have forth : ∀ x, Γ.pigmentFlow γ x (P 0) (P (0 + 1)) = if x = q then 1 else 0 := fun x => by
      rw [hside, if_pos (by omega)]
    have back : ∀ x, Γ.pigmentFlow γ x (P 0) (P (0 - 1)) = if x = p then 1 else 0 := fun x => by
      have e := hside x (0 - 1)
      rw [sub_add_cancel, prev, if_pos z, if_neg (by omega)] at e
      rw [Γ.pigmentFlow_swap, e, neg_neg]
    have h₁ : o ≠ P (0 + 1) := fun e => by
      have e₁ := leg q
      rw [e, forth, if_pos rfl] at e₁
      split_ifs at e₁ <;> omega
    have h₂ : o ≠ P (0 - 1) := fun e => by
      have e₁ := leg p
      rw [e, back, if_pos rfl] at e₁
      split_ifs at e₁ <;> omega
    -- the two pigments come in along the leg
    obtain ⟨e, he, he', -⟩ := exists_segment_of_pigmentFlow (Γ := Γ) (γ := γ) (i := q) (p := o)
      (q := P 0) (by rw [Γ.pigmentFlow_swap, leg, if_pos rfl, if_neg hpq.symm]; rfl)
    have order : TurnsLeft (o - P 0) (P (0 - 1) - P 0) (P (0 + 1) - P 0) :=
      (show TurnsLeft _ _ _ from h.outside 0 o h₁ h₂
        (.inl (Γ.joins_of_segment e (by rw [he, he', Sym2.eq_swap])))).rotate.rotate
    constructor
    · intro hk
      obtain ⟨a, r, s, ha, hr, hs, ht⟩ := mem_upCrossings_iff_flow.1 hk
      have out : ∀ {x t}, Γ.pigmentFlow γ x (P 0) t = 1 →
          t = P (0 + 1) ∧ x = q ∨ t = P (0 - 1) ∧ x = p := by
        intro x t hx
        obtain ⟨e, he, rfl, -⟩ := exists_segment_of_pigmentFlow hx
        rcases hall e _ (by rw [he]) with h' | h' | h'
        · rw [h', forth] at hx
          exact .inl ⟨h', by_contra fun hn => by rw [if_neg hn] at hx; omega⟩
        · rw [h', back] at hx
          exact .inr ⟨h', by_contra fun hn => by rw [if_neg hn] at hx; omega⟩
        · rw [h', leg] at hx
          split_ifs at hx <;> omega
      have comes : a = o := by
        obtain ⟨e, rfl, he⟩ := exists_segment_of_netFlow ha
        have swap : Γ.netFlow (Γ.tail e) (P 0) = -Γ.netFlow (P 0) (Γ.tail e) := by
          simp only [PlaneWeb.netFlow]
          ring
        rcases hall e _ (by rw [he, Sym2.eq_swap]) with h' | h' | h'
        · rw [swap, h', net, if_pos (by omega)] at ha
          omega
        · have e₁ := net (0 - 1)
          rw [sub_add_cancel, prev, if_pos z, if_neg (by omega)] at e₁
          rw [h', e₁] at ha
          omega
        · exact h'
      rw [comes] at ht
      rcases out hr with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;> rcases out hs with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · exact absurd ht (not_turnsLeft_self _ _)
      · exact ⟨hi, hj⟩
      · exact absurd ht order.not_swap
      · exact absurd ht (not_turnsLeft_self _ _)
    · rintro ⟨rfl, rfl⟩
      refine mem_upCrossings_iff_flow.2 ⟨o, P (0 + 1), P (0 - 1), ?_, by rw [forth, if_pos rfl],
        by rw [back, if_pos rfl], order⟩
      rw [PlaneWeb.netFlow_eq he he']
      exact_mod_cast Γ.thickness_pos e
  have on : ∀ x, x ∈ Γ.upCrossings γ i j ↔
      x ∈ Γ'.upCrossings γ' i j ∨ (i = q ∧ j = p) ∧ x = P 0 := by
    intro x
    by_cases hx : ∃ k, P k = x
    · obtain ⟨k, rfl⟩ := hx
      rw [or_iff_right (none' k), h.injective.eq_iff]
      by_cases hk : k = 0
      · subst hk
        rw [first, and_iff_left rfl]
      · exact iff_of_false (none k fun e => hk (Fin.ext (by rw [e]; simp))) fun e => hk e.2
    · rw [not_exists] at hx
      rw [off x hx, or_iff_left fun e => hx 0 e.2.symm]
  split_ifs with hij
  · rw [show Γ.upCrossings γ i j = insert (P 0) (Γ'.upCrossings γ' i j) from
      Set.ext fun x => (on x).trans (by rw [Set.mem_insert_iff, and_iff_right hij, or_comm]),
      Set.ncard_insert_of_notMem (none' 0) (finite_upCrossings _ _ _)]
  · rw [show Γ.upCrossings γ i j = Γ'.upCrossings γ' i j from
      Set.ext fun x => (on x).trans (or_iff_left fun e => hij e.1), add_zero]

open Classical in
/-- **The weight of a digon**: the step that closes it and the step back have the weight one over
the difference of the two pigments. -/
theorem transferWeight_of_digon (hpq : p ≠ q) (D' : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
    (c' : Colouring N h.symm.foam)
    (hb' : (h.symm.slab D').bottomPigments c' = (h.slab D).topPigments c)
    (ht' : (h.symm.slab D').topPigments c' = (h.slab D).bottomPigments c)
    (fb : FoamBetween.IsFillable ((h.slab D).bottomPigments c))
    (ft : FoamBetween.IsFillable ((h.slab D).topPigments c)) :
    SlabFoam.transferWeight (h.slab D) c * SlabFoam.transferWeight (h.symm.slab D') c' =
      (diagonal ℤ p q)⁻¹ := by
  have turn := turnFlow_of_digon h D c hm hside
  have hS := membrane_of_digon h D c hm hside
  have net := netFlow_of_digon h D c hside
  have z : ((0 : Fin n) : ℕ) = 0 := by simp
  let u : Fin n := ⟨m + 1, hm⟩
  have hu : (0 : Fin n) ≠ u := fun e => by simpa [u, z] using congrArg Fin.val e
  have at_ends : ∀ k : Fin n, (k : ℕ) = 0 ∨ (k : ℕ) = m + 1 ↔ k ∈ ({0, u} : Finset (Fin n)) :=
    fun k => by
      rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff, z]
  have mono : ∀ i, eulerChar (h.slab D).vertex (c.monochrome i) = 0 := fun i => by
    have e := h.two_mul_eulerChar_monochrome D c i
    rw [hS] at e
    split_ifs at e with hi
    · rw [Finset.mem_singleton.1 hi] at e ⊢
      rw [show (Finset.univ.filter fun k => turnFlow Γ ((h.slab D).bottomPigments c) P p k ≠ 0) =
          {0, u} from Finset.ext fun k => by
            rw [← at_ends, Finset.mem_filter, turn, if_pos rfl, if_neg hpq]
            simp only [Finset.mem_univ, true_and]
            split_ifs <;> simp_all, Finset.card_pair hu] at e
      push_cast at e
      omega
    · omega
  have bi : ∀ i j, i ≠ j → eulerChar (h.slab D).vertex (c.bichrome i j) =
      if i = q ∧ j = p ∨ i = p ∧ j = q then 1 else 0 := fun i j hij => by
    have e := h.two_mul_eulerChar_bichrome D c i j
    simp only [hS, Finset.mem_singleton] at e
    by_cases hp : i = p ↔ j = p
    · rw [if_pos hp] at e
      rw [if_neg]
      · omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hpq (hp.2 rfl).symm
        · exact hpq (hp.1 rfl).symm
    rw [if_neg hp] at e
    by_cases hq : i = q ∧ j = p ∨ i = p ∧ j = q
    · rw [if_pos hq]
      rw [Finset.filter_false_of_mem fun k _ => not_not.2 (by
        rw [turn, turn]
        rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hpq, hpq.symm]), Finset.card_empty] at e
      push_cast at e
      omega
    · have hne : ((if i = q then 1 else 0) + if i = p then 1 else 0 : ℤ) ≠
          (if j = q then 1 else 0) + if j = p then 1 else 0 := by
        by_cases h₁ : i = p <;> by_cases h₂ : j = p <;> by_cases h₃ : i = q <;>
          by_cases h₄ : j = q <;> simp_all
      rw [if_neg hq]
      rw [show (Finset.univ.filter fun k => turnFlow Γ ((h.slab D).bottomPigments c) P i k ≠
          turnFlow Γ ((h.slab D).bottomPigments c) P j k) = {0, u} from Finset.ext fun k => by
            rw [← at_ends, Finset.mem_filter, and_iff_right (Finset.mem_univ k), turn, turn]
            generalize ((if i = q then 1 else 0) + if i = p then 1 else 0 : ℤ) = a at hne ⊢
            generalize ((if j = q then 1 else 0) + if j = p then 1 else 0 : ℤ) = b at hne ⊢
            split_ifs <;> omega,
        Finset.card_pair hu] at e
      push_cast at e
      omega
  have up := ncard_upCrossings_digon h D c hm hside hpq
  have one : (∑ x ∈ pigmentPairs N, (if x.1 = q ∧ x.2 = p then 1 else 0 : ℤ)) =
      if q < p then 1 else 0 := by
    rw [Finset.sum_congr rfl fun x (_ : x ∈ pigmentPairs N) => show
        (if x.1 = q ∧ x.2 = p then 1 else 0 : ℤ) = if x = (q, p) then 1 else 0 by
      simp [Prod.ext_iff], Finset.sum_ite_eq']
    simp [pigmentPairs]
  have hsum : ∑ x ∈ pigmentPairs N,
        (((Γ.upCrossings ((h.slab D).bottomPigments c) x.1 x.2).ncard : ℤ) +
          (Γ'.upCrossings ((h.slab D).topPigments c) x.1 x.2).ncard) =
      2 * (∑ x ∈ pigmentPairs N,
        ((Γ'.upCrossings ((h.slab D).topPigments c) x.1 x.2).ncard : ℤ)) +
          if q < p then 1 else 0 := by
    rw [← one, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [up]
    push_cast
    ring
  have hden : (∏ x ∈ pigmentPairs N, diagonal ℤ x.1 x.2 ^
        eulerChar (h.slab D).vertex (c.bichrome x.1 x.2)) = diagonal ℤ (min p q) (max p q) := by
    have hmem : (min p q, max p q) ∈ pigmentPairs N :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, min_lt_max.2 hpq⟩
    have hmm : min p q = q ∧ max p q = p ∨ min p q = p ∧ max p q = q := by
      rcases le_total p q with h | h
      · exact .inr ⟨min_eq_left h, max_eq_right h⟩
      · exact .inl ⟨min_eq_right h, max_eq_left h⟩
    rw [Finset.prod_eq_single (min p q, max p q) (fun x hx hne => ?_) fun h => absurd hmem h,
      bi _ _ (min_lt_max.2 hpq).ne, if_pos hmm, zpow_one]
    have hlt := (Finset.mem_filter.1 hx).2
    rw [bi _ _ hlt.ne, if_neg, zpow_zero]
    rintro (⟨e₁, e₂⟩ | ⟨e₁, e₂⟩) <;> rw [e₁, e₂] at hlt
    · exact hne (Prod.ext (e₁.trans (min_eq_right hlt.le).symm)
        (e₂.trans (max_eq_left hlt.le).symm))
    · exact hne (Prod.ext (e₁.trans (min_eq_left hlt.le).symm)
        (e₂.trans (max_eq_right hlt.le).symm))
  refine (transferWeight_mul_symm h D D' (h.hasExits_of_bottom ⟨u, ?_⟩ ⟨0, ?_⟩) c c' hb' ht' fb
    ft).trans ?_
  · rw [net, if_neg (by simp [u])]
    norm_num
  · rw [net, if_pos (by omega)]
    norm_num
  rw [hden, hsum]
  simp only [mono, mul_zero, Finset.sum_const_zero, zero_add]
  rw [zpow_add₀ (neg_ne_zero.2 one_ne_zero), (even_two_mul _).neg_one_zpow, one_mul]
  rcases lt_or_gt_of_ne hpq with h | h
  · rw [if_neg h.not_gt, zpow_zero, min_eq_left h.le, max_eq_right h.le, one_div]
  · rw [if_pos h, zpow_one, min_eq_right h.le, max_eq_left h.le, neg_div, one_div, neg_inv,
      inv_inj, LinkPoly.FoamEvaluation.diagonal, LinkPoly.FoamEvaluation.diagonal, ← map_neg,
      neg_sub]

end FoamCat
