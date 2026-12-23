/-
Sample operations of a minimum at any place.
-/
import Canon.BorderedKnot.Minimum.Reduced
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Clear
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.MoveOperations

/-!
# Sample operations of a minimum

What the model of a minimum at `c` does with the shifts, the variables and the exterior generator
at its two legs follows from its laws: an operation balances the weights at the legs, the shifts
`L_{c+1}`, `L_c` carry an occupied interval across the cup, and `R_c`, `R_{c+1}` carry the leftmost
one back.  The structure equation on two shifts across and two shifts back gives the operation on
a shift, a variable and the shift back, and from that follows what an exterior generator does.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `FurtherTheory.MinimumLaws.op_leftShift_leftShift`,
  `FurtherTheory.MinimumLaws.op_rightShift_rightShift`: the shifts across the cup.
* `FurtherTheory.MinimumLaws.op_shift_varU_shift`: turns.
* `FurtherTheory.MinimumLaws.op_varU_genC`: the variable of one leg and the exterior generator of
  the other.
* `FurtherTheory.minimum_op_right_of_cup`: inputs to the right of the cup.
-/

namespace FurtherTheory

open BorderedKnot BorderedKnot.SliceAlgebra BorderedKnot.DAOperations BorderedKnot.MinimaFirst

variable {m k c : ℕ} {S S₂ : Finset ℕ}

/-! ### The terms of the generators of the algebra -/

/-- A term of a finite sum is a term of a summand. -/
theorem exists_coeff_of_sum {ι : Type*} {s : Finset ι} {f : ι → SliceAlgebra m k S}
    {b : PureElement m k S} (h : coeff (∑ i ∈ s, f i) b ≠ 0) : ∃ i ∈ s, coeff (f i) b ≠ 0 := by
  rw [coeff_eq, map_sum, Finsupp.finsetSum_apply] at h
  exact Finset.exists_ne_zero_of_sum_ne_zero h

/-- An element without exterior generators and with one half weight is a move. -/
theorem isMove_of_totalWeight {t : ℕ} {a : PureElement m k S} (hg : a.gens = ∅)
    (hw : ∀ s, (a.totalWeight s : ℤ) = (Pi.single t 1 : ℕ → ℤ) s) : IsMove t a := by
  refine ⟨fun s => ?_, hg⟩
  have := hw s
  simp only [PureElement.totalWeight, hg, Finset.notMem_empty, if_false, add_zero,
    Pi.single_apply] at this
  split_ifs at this ⊢ <;> omega

/-- The terms of a left shift. -/
theorem of_coeff_leftShift {t : ℕ} {a : PureElement m k S}
    (h : coeff (leftShift t : SliceAlgebra m k S) a ≠ 0) :
    IsMove t a ∧ t ∈ a.left.1 ∧ t - 1 ∉ a.left.1 ∧
      a.right.1 = insert (t - 1) (a.left.1.erase t) := by
  obtain ⟨x, -, h⟩ := exists_coeff_of_sum h
  obtain ⟨y, -, h⟩ := exists_coeff_of_sum h
  split_ifs at h with hxy
  · obtain ⟨rfl, rfl, h3, h4⟩ := eq_of_coeff_pureOf h
    obtain ⟨h0, h1, h2, hx⟩ := hxy
    refine ⟨isMove_of_totalWeight h3 h4, by simp [hx], by simp [hx]; omega, ?_⟩
    ext v
    simp only [hx, Finset.mem_insert, Finset.mem_erase]
    grind
  · exact absurd rfl h

/-- The terms of a right shift. -/
theorem of_coeff_rightShift {t : ℕ} {a : PureElement m k S}
    (h : coeff (rightShift t : SliceAlgebra m k S) a ≠ 0) :
    IsMove t a ∧ t - 1 ∈ a.left.1 ∧ t ∉ a.left.1 ∧
      a.right.1 = insert t (a.left.1.erase (t - 1)) := by
  obtain ⟨x, -, h⟩ := exists_coeff_of_sum h
  obtain ⟨y, -, h⟩ := exists_coeff_of_sum h
  split_ifs at h with hxy
  · obtain ⟨rfl, rfl, h3, h4⟩ := eq_of_coeff_pureOf h
    exact ⟨isMove_of_totalWeight h3 h4, hxy.2.1, hxy.2.2.1, hxy.2.2.2⟩
  · exact absurd rfl h

/-- The terms of a variable. -/
theorem of_coeff_varU {t : ℕ} {a : PureElement m k S}
    (h : coeff (varU t : SliceAlgebra m k S) a ≠ 0) :
    a.left = a.right ∧ a.gens = ∅ ∧ ∀ s, a.weight s = if s = t then 2 else 0 := by
  obtain ⟨x, -, h⟩ := exists_coeff_of_sum h
  obtain ⟨h1, h2, h3, h4⟩ := eq_of_coeff_pureOf h
  refine ⟨h1.trans h2.symm, h3, fun s => ?_⟩
  have := h4 s
  simp only [PureElement.totalWeight, h3, Finset.notMem_empty, if_false, add_zero,
    Pi.single_apply] at this
  split_ifs at this ⊢ <;> omega

/-- The terms of an exterior generator. -/
theorem of_coeff_genC {t : ℕ} {a : PureElement m k S}
    (h : coeff (genC t : SliceAlgebra m k S) a ≠ 0) :
    a.left = a.right ∧ a.gens = {t} ∧ ∀ s, a.weight s = 0 := by
  obtain ⟨x, -, h⟩ := exists_coeff_of_sum h
  obtain ⟨h1, h2, h3, h4⟩ := eq_of_coeff_pureOf h
  refine ⟨h1.trans h2.symm, h3, fun s => ?_⟩
  have := h4 s
  simp only [PureElement.totalWeight, h3, Finset.mem_singleton, Pi.single_apply] at this
  split_ifs at this <;> omega

/-- The degree of a move. -/
theorem maslov_of_isMove {t : ℕ} {a : PureElement m k S} (h : IsMove t a)
    (ht : t ∈ Finset.Icc 1 m) : a.maslov = -(if t ∈ S then 1 else 0) := by
  simp only [PureElement.maslov, h.2, h.totalWeight, Finset.card_empty, Nat.cast_zero,
    Nat.cast_ite, Nat.cast_one, Finset.sum_ite_eq', Finset.mem_inter, ht, and_true]
  ring

/-- The degree of an exterior generator. -/
theorem maslov_of_exterior {t : ℕ} {e : PureElement m k S} (hg : e.gens = {t})
    (hw : ∀ s, e.weight s = 0) : e.maslov = -1 := by
  have ht : t ∈ S ∩ Finset.Icc 1 m := e.gens_subset (by simp [hg])
  simp only [PureElement.maslov, PureElement.totalWeight, hg, hw, Finset.card_singleton,
    Finset.mem_singleton, zero_add, Nat.cast_ite, Nat.cast_zero, Finset.sum_ite_eq', ht, if_true]
  norm_num

/-- The exterior generator of a point between two free intervals is closed. -/
theorem differential_exterior_free {t : ℕ} {e : PureElement m k S} (hg : e.gens = {t})
    (hw : ∀ s, e.weight s = 0) (hx : e.left = e.right) (h1 : t - 1 ∉ e.left.1)
    (h2 : t ∉ e.left.1) : differential (basisElem e) = 0 := by
  have ht := Finset.mem_Icc.1 (Finset.mem_inter.1 (e.gens_subset (by simp [hg] : t ∈ e.gens))).2
  rw [differential_basisElem, hg, Finset.sum_singleton, PureElement.deriv,
    if_pos (by simp [hg]), PureElement.ofData, dif_neg, ofOption]
  intro ha
  refine ha.2.2.2.2 (Or.inr ⟨t - 1, t, by omega, ht.2, by simp [h1], by simp [h2], fun s _ _ => ?_⟩)
  obtain rfl : s = t := by omega
  exact ⟨by rw [hx], by simp [SlicePure.raise, hw]⟩

/-- The product of two composable elements whose data add up to those of a third. -/
theorem mul_eq_some {a b p : PureElement m k S} (h : a.right = b.left)
    (hd : Disjoint a.gens b.gens) (hl : a.left = p.left) (hr : b.right = p.right)
    (hw : ∀ t, a.weight t + b.weight t = p.weight t) (hg : a.gens ∪ b.gens = p.gens) :
    PureElement.mul a b = some p := by
  rw [PureElement.mul, if_pos ⟨h, hd⟩, hl, hr, funext hw, hg, PureElement.ofData_self]

/-! ### The structure equation on inputs at the legs -/

section Relation

variable {M : DAOperations (m - 2) (k - 1) S₂ m k S} (hM : M.IsDABimodule)
  (hnil : ∀ x y, M.op x [] y = 0)
include hM hnil

/-- The structure equation on three inputs of which the first and the last alone give zero. -/
theorem relation_three {x y : M.Gen} {a b d : PureElement m k S} (h3 : M.op x [a, b, d] y = 0)
    (ha : ∀ z, M.op x [a] z = 0) (hd : ∀ z, M.op z [d] y = 0) :
    extend (fun q => M.op x [q, b, d] y) (differential (basisElem a)) +
      extend (fun q => M.op x [a, q, d] y) (differential (basisElem b)) +
      extend (fun q => M.op x [a, b, q] y) (differential (basisElem d)) +
      (extend (fun q => M.op x [q, d] y) (ofOption (PureElement.mul a b)) +
        extend (fun q => M.op x [a, q] y) (ofOption (PureElement.mul b d))) = 0 := by
  have hrel := hM.structure_eq x [a, b, d] y
  simp only [relation, h3, map_zero, zero_add, List.length_cons, List.length_nil] at hrel
  rw [Fin.sum_univ_three, Fin.sum_univ_two, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hrel
  simp only [mul_def, mulHom_basisElem] at hrel
  simp only [← mul_def, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_one,
    Fin.val_two, List.take, List.drop, List.nil_append, List.cons_append, List.set, hnil, ha, hd,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at hrel
  exact hrel

/-- Two moves across the cup and two moves back, each pair acting by an idempotent, give the
operation on a move, the variable of the other leg and the move back. -/
theorem op_move_turn_move (hinj : Function.Injective M.right) {x z : M.Gen}
    {r r' l' l w : PureElement m k S}
    (hg : r.gens = ∅ ∧ r'.gens = ∅ ∧ l'.gens = ∅ ∧ l.gens = ∅) (h4 : M.op x [r, r', l', l] x = 0)
    (hr : ∀ z, M.op x [r] z = 0) (hl : ∀ z, M.op z [l] x = 0) (hz : r'.right = M.right z)
    (hrr : PureElement.mul r r' = none) (hw : PureElement.mul r' l' = some w)
    (hll : PureElement.mul l' l = none)
    (h1 : M.op x [r, r'] z = basisElem (PureElement.idem (M.left x)))
    (h2 : M.op z [l', l] x = basisElem (PureElement.idem (M.left z))) :
    M.op x [r, w, l] x = basisElem (PureElement.idem (M.left x)) := by
  have hrel := hM.structure_eq x [r, r', l', l] x
  simp only [relation, h4, map_zero, zero_add, List.length_cons, List.length_nil] at hrel
  rw [Finset.sum_eq_zero (fun j _ => ?_), zero_add, Fin.sum_univ_three,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hrel
  swap
  · fin_cases j <;> simp [differential_basisElem, hg]
  simp only [mul_def, mulHom_basisElem] at hrel
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_one,
    Fin.val_two, hrr, hll, hw, ofOption, map_zero, extend_basisElem, zero_add, add_zero,
    List.take, List.drop, List.nil_append, List.cons_append] at hrel
  simp only [← mul_def, hnil, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    hr, hl] at hrel
  rw [Finset.sum_eq_single z (fun v _ hne => ?_) (by simp)] at hrel
  swap
  · by_cases hv : M.op x [r, r'] v = 0
    · rw [hv, zero_mul]
    · have hc := (hM.incoming x [r, r'] v hv).2.2
      exact absurd (hinj (hc.symm.trans hz)) hne
  have hleft : M.left z = M.left x :=
    (hM.outgoing x [r, r'] z _ (by rw [h1]; exact Finsupp.single_eq_same.trans_ne one_ne_zero)).2
      |>.symm
  rw [h1, h2, hleft, mul_def, mulHom_basisElem, SliceAlgebra.idem_mul, if_pos (by rfl)] at hrel
  exact eq_of_sub_eq_zero (by rw [ZModModule.sub_eq_add]; exact hrel)

/-- If a move, the variable of the other leg and the move back act by an idempotent, so do the
variable of the first leg and the exterior generator of the other, in the two orders together. -/
theorem op_variable_exterior {x : M.Gen} {r l v w e e' f g : PureElement m k S} (hr : r.gens = ∅)
    (hl : l.gens = ∅) (he : differential (basisElem e) = 0)
    (he' : differential (basisElem e') = basisElem w) (hrl : PureElement.mul r l = some v)
    (hre : PureElement.mul r e' = some f) (her : PureElement.mul e r = some f)
    (hle : PureElement.mul l e = some g) (hel : PureElement.mul e' l = some g)
    (h3 : M.op x [r, l, e] x = 0 ∧ M.op x [r, e', l] x = 0 ∧ M.op x [e, r, l] x = 0)
    (h1 : ∀ z, M.op x [r] z = 0 ∧ M.op x [e] z = 0 ∧ M.op z [e] x = 0 ∧ M.op z [l] x = 0)
    (hturn : M.op x [r, w, l] x = basisElem (PureElement.idem (M.left x))) :
    M.op x [v, e] x + M.op x [e, v] x = basisElem (PureElement.idem (M.left x)) := by
  have e1 := relation_three hM hnil h3.1 (fun z => (h1 z).1) fun z => (h1 z).2.2.1
  have e2 := relation_three hM hnil h3.2.1 (fun z => (h1 z).1) fun z => (h1 z).2.2.2
  have e3 := relation_three hM hnil h3.2.2 (fun z => (h1 z).2.1) fun z => (h1 z).2.2.2
  have hdr : differential (basisElem r) = 0 := by simp [differential_basisElem, hr]
  have hdl : differential (basisElem l) = 0 := by simp [differential_basisElem, hl]
  simp only [hdr, hdl, he, he', hrl, hre, her, hle, hel, map_zero, zero_add, add_zero, ofOption,
    extend_basisElem] at e1 e2 e3
  rw [hturn] at e2
  have heq : ∀ {a b : SliceAlgebra (m - 2) (k - 1) S₂}, a + b = 0 → a = b := fun h =>
    eq_of_sub_eq_zero (by rw [ZModModule.sub_eq_add]; exact h)
  rw [heq e1, ← heq e3, heq e2, add_comm]

end Relation

/-! ### The operations at the legs -/

/-- The laws of the model of a minimum at `c` from which its sample operations follow. -/
structure MinimumLaws (c : ℕ) (M : DAOperations (m - 2) (k - 1) S₂ m k S) : Prop where
  one_le : 1 ≤ c
  add_one_le : c + 1 ≤ m
  upward : c ∈ S ↔ c + 1 ∉ S
  isDABimodule : M.IsDABimodule
  isFlat : IsFlatMinimum c M
  hasSwap : HasSwap c M
  hasReverseSwap : HasReverseSwap c M
  maslov_eq : ∀ x, M.maslov x = 0
  isPreferred : ∀ x, IsPreferred m c (M.right x).1
  exists_gen : ∀ s : IdemState m k, IsPreferred m c s.1 → ∃ x, M.right x = s
  right_injective : Function.Injective M.right

/-- The model of a minimum has these laws. -/
theorem minimumLaws (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hm : c + 1 ≤ m)
    (hone : c ∈ S ↔ c + 1 ∉ S) : MinimumLaws c (reducedMinimum m k c S) :=
  have h := minimum_laws (k := k) (fun _ _ _ _ => positiveCrossing_isDABimodule) c hc hm S hS hone
  ⟨hc, hm, hone, h.1, h.2.1, h.2.2,
    minimum_reverseSwap (fun _ _ _ _ => positiveCrossing_isDABimodule) c hc hm S hS hone,
    fun _ => rfl, fun x => x.2, fun s hs => ⟨⟨s, hs⟩, rfl⟩, fun _ _ h => Subtype.ext h⟩

/-- The points `d`, `u` and the intervals `n`, `f` of a minimum at `c`, seen from one side: the leg
and the neighbour of the cup there, and those of the other side. -/
def IsSide (c d u n f : ℕ) : Prop :=
  (d = c ∧ u = c + 1 ∧ n = c - 1 ∧ f = c + 1) ∨ (d = c + 1 ∧ u = c ∧ n = c + 1 ∧ f = c - 1)

/-- The other side. -/
theorem IsSide.symm {d u n f : ℕ} (h : IsSide c d u n f) : IsSide c u d f n := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  exacts [Or.inr ⟨rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩]

/-- The state with one occupied interval moved. -/
def moved (x : IdemState m k) {n f : ℕ} (hn : n ∈ x.1) (hf : f ∉ x.1) (hfm : f ≤ m) :
    IdemState m k :=
  ⟨insert f (x.1.erase n), Finset.mem_powersetCard.2 ⟨fun t ht => Finset.mem_range.2 (by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · omega
      · exact Nat.lt_succ_of_le (x.le t (Finset.mem_of_mem_erase ht))),
    by rw [Finset.card_insert_of_notMem (fun h => hf (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one hn, x.card]⟩⟩

namespace MinimumLaws

variable {M : DAOperations (m - 2) (k - 1) S₂ m k S} (h : MinimumLaws c M)
include h

/-- Inputs whose weights at the legs differ give zero. -/
theorem op_eq_zero_of_weight {x y : M.Gen} {as : List (PureElement m k S)}
    (hw : inputWeight as c ≠ inputWeight as (c + 1)) : M.op x as y = 0 :=
  by_contra fun hne => by
    obtain ⟨v, hv⟩ := exists_coeff_ne_zero hne
    exact hw (h.isFlat x as y v hv).1

/-- Inputs at the legs alone whose degree is not that of an idempotent give zero. -/
theorem op_eq_zero_of_degree {x y : M.Gen} {as : List (PureElement m k S)}
    (hw : ∀ t, t ≠ c → t ≠ c + 1 → inputWeight as t = 0)
    (hd : (as.map PureElement.maslov).sum + as.length ≠ 1) : M.op x as y = 0 :=
  by_contra fun hne => by
    obtain ⟨v, hv⟩ := exists_coeff_ne_zero hne
    have h1 := h.isDABimodule.maslov_op x as y v hv
    obtain rfl := eq_idem_of_flat h.isDABimodule h.isFlat hw hv
    rw [h.maslov_eq, h.maslov_eq, (PureElement.idem_gradings (S := S₂) (M.left x)).1] at h1
    omega

/-- There is no operation without input. -/
theorem op_nil (x y : M.Gen) : M.op x [] y = 0 :=
  h.op_eq_zero_of_degree (fun t _ _ => by simp [inputWeight]) (by simp)

/-- The two moves that carry the leftmost interval from either side of the cup across it. -/
theorem op_move_move {d u n f : ℕ} (hs : IsSide c d u n f) {x z : M.Gen} (hn : n ∈ (M.right x).1)
    (hf : f ∉ (M.right x).1) (hlow : ∀ t, t + 1 < c → t ∉ (M.right x).1)
    (hz : (M.right z).1 = insert f ((M.right x).1.erase n)) {r r' : PureElement m k S}
    (hr : IsMove d r) (hr' : IsMove u r') (h1 : r.left = M.right x)
    (h2 : r.right.1 = insert c ((M.right x).1.erase n)) (h3 : r.right = r'.left)
    (h4 : r'.right = M.right z) :
    M.op x [r, r'] z = basisElem (PureElement.idem (M.left x)) := by
  refine op_eq_idem_of_flat h.isDABimodule h.isFlat (fun t ht ht' => ?_) ?_
  · have := hr.totalWeight t
    have := hr'.totalWeight t
    rcases hs with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> simp_all [inputWeight]
  · rcases hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact h.hasReverseSwap x z hn (h.isPreferred x).2.1 hf hlow hz r r' hr hr' h1 h2 h3 h4
    · exact h.hasSwap x z hn hf hz r r' hr hr' h1 h2 h3 h4

/-- A move towards the cup, the variable of the other leg and the move back. -/
theorem op_move_variable_move {d u n f : ℕ} (hs : IsSide c d u n f) {x : M.Gen}
    (hn : n ∈ (M.right x).1) (hf : f ∉ (M.right x).1) (hlow : ∀ t, t + 1 < c → t ∉ (M.right x).1)
    {r w l : PureElement m k S} (hr : IsMove d r) (hl : IsMove d l)
    (hw : w.gens = ∅ ∧ ∀ s, w.weight s = if s = u then 2 else 0) (h1 : r.left = M.right x)
    (h2 : r.right.1 = insert c ((M.right x).1.erase n)) (h3 : w.left = r.right ∧ w.right = r.right)
    (h4 : l.left = r.right ∧ l.right = M.right x) :
    M.op x [r, w, l] x = basisElem (PureElement.idem (M.left x)) := by
  have hc := (h.isPreferred x).2.1
  have hc1 := h.one_le
  have hm := h.add_one_le
  obtain ⟨hnc, hfc, hnf, hfm, hu, hd, hadj⟩ : n ≠ c ∧ f ≠ c ∧ n ≠ f ∧ f ≤ m ∧ u ∈ Finset.Icc 1 m ∧
      d ∈ Finset.Icc 1 m ∧ (f = u ∧ c + 1 = u ∨ c = u ∧ f + 1 = u) := by
    simp only [Finset.mem_Icc]
    rcases hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega
  obtain ⟨z, hz⟩ := h.exists_gen (moved (M.right x) hn hf hfm) ⟨⟨hc1, hm⟩, by
    simp [moved, hc]; omega, by rcases hs with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp [moved]⟩
  have hzs : (M.right z).1 = insert f ((M.right x).1.erase n) := congrArg Subtype.val hz
  obtain ⟨r', hr'l, hr'r, hr'⟩ := exists_move (S := S) (x := r.right) (y := M.right z) (a := f)
    (b := c) (t := u) (by rw [h2]; simp) (by rw [h2]; simp [hf]; omega)
    (by rw [hzs, h2]; ext t; simp; grind) hadj hu
  obtain ⟨l', hl'l, hl'r, hl'⟩ := exists_move (S := S) (x := M.right z) (y := r.right) (a := c)
    (b := f) (t := u) (by rw [hzs]; simp) (by rw [hzs]; simp [hc]; omega)
    (by rw [hzs, h2]; ext t; simp; grind) (by omega) hu
  have hback : (M.right x).1 = insert n ((M.right z).1.erase f) := by
    rw [hzs]; ext t; simp; grind
  have hrr : PureElement.mul r r' = none := mul_eq_none_of_jump hc1 (by
    rw [h1, hr'r, hzs]
    rcases hs with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
    · exact Or.inr ⟨hn, hf, rfl⟩
    · exact Or.inl ⟨hn, hf, rfl⟩) (by rw [h1]; exact hc)
  have hll : PureElement.mul l' l = none := mul_eq_none_of_jump hc1 (by
    rw [hl'l, h4.2, hback]
    rcases hs with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
    · exact Or.inl ⟨by rw [hzs]; simp, by rw [hzs]; simp, rfl⟩
    · exact Or.inr ⟨by rw [hzs]; simp, by rw [hzs]; simp; omega, rfl⟩)
    (by rw [hl'l, hzs]; simp [hc]; omega)
  have hrl : PureElement.mul r' l' = some w := mul_eq_some (hr'r.trans hl'l.symm)
    (by simp [hr'.2, hl'.2]) (hr'l.trans h3.1.symm) (hl'r.trans h3.2.symm)
    (fun t => by rw [hr'.1, hl'.1, hw.2]; split_ifs <;> rfl) (by simp [hr'.2, hl'.2, hw.1])
  have hwr := hr.totalWeight
  have hwl := hl.totalWeight
  have hwr' := hr'.totalWeight
  have hwl' := hl'.totalWeight
  refine op_move_turn_move h.isDABimodule h.op_nil h.right_injective ⟨hr.2, hr'.2, hl'.2, hl.2⟩ ?_
    (fun _ => h.op_eq_zero_of_weight ?_) (fun _ => h.op_eq_zero_of_weight ?_) hr'r hrr hrl hll
    (h.op_move_move hs hn hf hlow hzs hr hr' h1 h2 hr'l.symm hr'r)
    (h.op_move_move hs.symm (by rw [hzs]; simp) (by rw [hzs]; simp [hnf]) (fun t ht => ?_) hback hl'
      hl hl'l (by rw [hl'r, hzs, h2]; ext t; simp; grind) (hl'r.trans h4.1.symm) h4.2)
  · refine h.op_eq_zero_of_degree (fun t ht ht' => ?_) ?_
    · rcases hs with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;>
        simp [inputWeight, hwr, hwl, hwr', hwl', ht, ht']
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil, maslov_of_isMove hr hd, maslov_of_isMove hl hd, maslov_of_isMove hr' hu,
        maslov_of_isMove hl' hu]
      have hdu : d ∈ S ↔ u ∉ S := by
        rcases hs with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
        exacts [h.upward, iff_not_comm.1 h.upward]
      by_cases hS : u ∈ S <;> simp [hdu, hS]
  · rcases hs with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩ <;> simp [inputWeight, hwr]
  · rcases hs with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩ <;> simp [inputWeight, hwl]
  · have := hlow t ht
    rw [hzs]
    rcases hs with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp [this] <;> omega

/-- The variable of one leg and the exterior generator of the other, where the occupied neighbour of
the cup is on the side of the first. -/
theorem op_variable_exterior {d u n f : ℕ} (hs : IsSide c d u n f) {x : M.Gen}
    (hn : n ∈ (M.right x).1) (hf : f ∉ (M.right x).1) (hlow : ∀ t, t + 1 < c → t ∉ (M.right x).1)
    {v e : PureElement m k S} (hv : v.gens = ∅ ∧ ∀ s, v.weight s = if s = d then 2 else 0)
    (hv' : v.left = M.right x ∧ v.right = M.right x) (he : e.gens = {u} ∧ ∀ s, e.weight s = 0)
    (he' : e.left = M.right x ∧ e.right = M.right x) :
    M.op x [v, e] x + M.op x [e, v] x = basisElem (PureElement.idem (M.left x)) := by
  have hc := (h.isPreferred x).2.1
  have hc1 := h.one_le
  have hm := h.add_one_le
  obtain ⟨hnc, hfc, hu, hd, hadj, huc⟩ : n ≠ c ∧ f ≠ c ∧ u ∈ Finset.Icc 1 m ∧ d ∈ Finset.Icc 1 m ∧
      (c = d ∧ n + 1 = d ∨ n = d ∧ c + 1 = d) ∧ (u = c ∨ u = c + 1) := by
    simp only [Finset.mem_Icc]
    rcases hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega
  have hmem : {u} ⊆ S ∩ Finset.Icc 1 m := he.1 ▸ e.gens_subset
  have huS : u ∈ S := (Finset.mem_inter.1 (hmem (by simp))).1
  have hdS : d ∉ S := by
    rcases hs with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
    exacts [fun h' => h.upward.1 h' huS, h.upward.1 huS]
  -- the state with the interval on the cup
  set X : IdemState m k := moved (M.right x) hn hc (by omega) with hX
  obtain ⟨r, hrl, hrr, hr⟩ := exists_move (S := S) (x := M.right x) (y := X) (a := c) (b := n)
    (t := d) hn hc rfl hadj hd
  obtain ⟨l, hll, hlr, hl⟩ := exists_move (S := S) (x := X) (y := M.right x) (a := n) (b := c)
    (t := d) (by simp [hX, moved]) (by simp [hX, moved]; omega) (by ext t; simp [hX, moved]; grind)
    (by omega) hd
  obtain ⟨w, hwl, hwr, hwg, hww⟩ := exists_variable (S := S) X hu (by
    rcases huc with rfl | rfl <;> simp [hX, moved])
  let e' : PureElement m k S :=
    { PureElement.idem (S := S) X with gens := {u}, gens_subset := hmem }
  let f' : PureElement m k S := { r with gens := {u}, gens_subset := hmem }
  let g' : PureElement m k S := { l with gens := {u}, gens_subset := hmem }
  have hwr' := hr.totalWeight
  have hwl' := hl.totalWeight
  have hdeg : r.maslov = 0 ∧ l.maslov = 0 ∧ e.maslov = -1 ∧ e'.maslov = -1 :=
    ⟨by simp [maslov_of_isMove hr hd, hdS], by simp [maslov_of_isMove hl hd, hdS],
      maslov_of_exterior he.1 he.2, maslov_of_exterior (t := u) rfl fun _ => rfl⟩
  have hzero : ∀ t, t ≠ c → t ≠ c + 1 → r.totalWeight t = 0 ∧ l.totalWeight t = 0 ∧
      e.totalWeight t = 0 ∧ e'.totalWeight t = 0 := fun t ht ht' => by
    have : t ≠ d ∧ t ≠ u := by
      rcases hs with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> exact ⟨‹_›, ‹_›⟩
    exact ⟨by rw [hwr', if_neg this.1], by rw [hwl', if_neg this.1],
      by simp [PureElement.totalWeight, he, this.2],
      by simp [PureElement.totalWeight, this.2, e', PureElement.idem]⟩
  refine FurtherTheory.op_variable_exterior (r := r) (l := l) (w := w) (e' := e') (f := f')
    (g := g') h.isDABimodule h.op_nil hr.2 hl.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_⟩
    (fun z => ⟨?_, ?_, ?_, ?_⟩) ?_
  · exact differential_exterior_free he.1 he.2 (he'.1.trans he'.2.symm)
      (by rw [he'.1]; rcases hs with ⟨-, rfl, -, rfl⟩ | ⟨-, rfl, -, rfl⟩ <;> simpa)
      (by rw [he'.1]; rcases hs with ⟨-, rfl, -, rfl⟩ | ⟨-, rfl, -, rfl⟩ <;> assumption)
  · rw [differential_basisElem, show e'.gens = {u} from rfl, Finset.sum_singleton,
      PureElement.deriv, if_pos (show u ∈ e'.gens by simp [e'])]
    refine congrArg ofOption (Eq.trans ?_ (PureElement.ofData_self w))
    rw [hwl, hwr, hwg, funext hww, show e'.gens.erase u = ∅ by simp [e']]
    congr 1
    funext t
    simp [SlicePure.raise, e', PureElement.idem]
  · exact mul_eq_some (hrr.trans hll.symm) (by simp [hr.2, hl.2]) (hrl.trans hv'.1.symm)
      (hlr.trans hv'.2.symm) (fun t => by rw [hr.1, hl.1, hv.2]; split_ifs <;> rfl)
      (by simp [hr.2, hl.2, hv.1])
  · exact mul_eq_some hrr (by simp [hr.2]) rfl hrr.symm (fun t => rfl) (by simp [hr.2, e', f'])
  · exact mul_eq_some (he'.2.trans hrl.symm) (by simp [hr.2]) (he'.1.trans hrl.symm) rfl
      (fun t => by simp [he.2, f']) (by simp [hr.2, he.1, f'])
  · exact mul_eq_some (hlr.trans he'.1.symm) (by simp [hl.2]) rfl (he'.2.trans hlr.symm)
      (fun t => by simp [he.2, g']) (by simp [hl.2, he.1, g'])
  · exact mul_eq_some hll.symm (by simp [hl.2]) hll.symm rfl
      (fun t => by simp [e', g', PureElement.idem]) (by simp [hl.2, e', g'])
  iterate 3
    exact h.op_eq_zero_of_degree (fun t ht ht' => by simp [inputWeight, hzero t ht ht'])
      (by simp [hdeg])
  · exact h.op_eq_zero_of_weight (by
      rcases hs with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩ <;> simp [inputWeight, hwr'])
  iterate 2
    exact h.op_eq_zero_of_weight (by
      rcases huc with rfl | rfl <;> simp [inputWeight, PureElement.totalWeight, he])
  · exact h.op_eq_zero_of_weight (by
      rcases hs with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩ <;> simp [inputWeight, hwl'])
  · exact h.op_move_variable_move hs hn hf hlow hr hl ⟨hwg, hww⟩ hrl (by rw [hrr]; rfl)
      ⟨hwl.trans hrr.symm, hwr.trans hrr.symm⟩ ⟨hll.trans hrr.symm, hlr⟩

/-- The shifts `L_{c+1}`, `L_c` act by the idempotent. -/
theorem op_leftShift_leftShift {x y : M.Gen} {a b : PureElement m k S}
    (hab : Composable (M.right x) [a, b] (M.right y))
    (ha : coeff (leftShift (c + 1) : SliceAlgebra m k S) a ≠ 0)
    (hb : coeff (leftShift c : SliceAlgebra m k S) b ≠ 0) :
    M.op x [a, b] y = idempotent (M.left x) := by
  have hc1 := h.one_le
  have hc := (h.isPreferred x).2.1
  obtain ⟨ha, a1, -, a3⟩ := of_coeff_leftShift ha
  obtain ⟨hb, b1, b2, b3⟩ := of_coeff_leftShift hb
  obtain ⟨e1, e2, e3⟩ := hab
  rw [Nat.add_sub_cancel, e1] at a3
  rw [e2, a3] at b2 b3
  rw [e1] at a1
  refine op_eq_idem_of_flat h.isDABimodule h.isFlat (fun t ht ht' => ?_)
    (h.hasSwap x y a1 (fun h => b2 ?_) ?_ a b ha hb e1 a3 e2.symm e3)
  · simp [inputWeight, ha.totalWeight, hb.totalWeight, ht, ht']
  · simp [h]
  · rw [← e3, b3, Finset.erase_insert (by simp [hc])]

/-- The shifts `R_c`, `R_{c+1}` act by the idempotent on the leftmost interval. -/
theorem op_rightShift_rightShift {x y : M.Gen} {a b : PureElement m k S}
    (hab : Composable (M.right x) [a, b] (M.right y)) (hlow : ∀ t, t + 1 < c → t ∉ (M.right x).1)
    (ha : coeff (rightShift c : SliceAlgebra m k S) a ≠ 0)
    (hb : coeff (rightShift (c + 1) : SliceAlgebra m k S) b ≠ 0) :
    M.op x [a, b] y = idempotent (M.left x) := by
  have hc1 := h.one_le
  have hc := (h.isPreferred x).2.1
  obtain ⟨ha, a1, -, a3⟩ := of_coeff_rightShift ha
  obtain ⟨hb, b1, b2, b3⟩ := of_coeff_rightShift hb
  obtain ⟨e1, e2, e3⟩ := hab
  rw [e1] at a1 a3
  rw [e2, a3] at b2 b3
  rw [Nat.add_sub_cancel] at b3
  exact h.op_move_move (Or.inl ⟨rfl, rfl, rfl, rfl⟩) a1 (fun h => b2 (by simp [h]; omega)) hlow
    (by rw [← e3, b3, Finset.erase_insert (by simp [hc])]) ha hb e1 a3 e2.symm e3

/-- The shifts `L_{c+1}` and `R_{c+1}` around the variable `U_c` act by the idempotent on the
leftmost interval, and so do `R_c` and `L_c` around `U_{c+1}`. -/
theorem op_shift_varU_shift {x : M.Gen} {a u b : PureElement m k S}
    (hab : Composable (M.right x) [a, u, b] (M.right x))
    (hlow : ∀ t, t + 1 < c → t ∉ (M.right x).1) :
    (c - 1 ∉ (M.right x).1 → coeff (leftShift (c + 1) : SliceAlgebra m k S) a ≠ 0 →
      coeff (varU c : SliceAlgebra m k S) u ≠ 0 →
        coeff (rightShift (c + 1) : SliceAlgebra m k S) b ≠ 0 →
          M.op x [a, u, b] x = idempotent (M.left x)) ∧
      (c + 1 ∉ (M.right x).1 → coeff (rightShift c : SliceAlgebra m k S) a ≠ 0 →
        coeff (varU (c + 1) : SliceAlgebra m k S) u ≠ 0 →
          coeff (leftShift c : SliceAlgebra m k S) b ≠ 0 →
            M.op x [a, u, b] x = idempotent (M.left x)) := by
  obtain ⟨e1, e2, e3, e4⟩ := hab
  refine ⟨fun hf ha hu hb => ?_, fun hf ha hu hb => ?_⟩
  · obtain ⟨ha, a1, -, a3⟩ := of_coeff_leftShift ha
    obtain ⟨u1, u2, u3⟩ := of_coeff_varU hu
    rw [Nat.add_sub_cancel, e1] at a3
    exact h.op_move_variable_move (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (e1 ▸ a1) hf hlow ha
      (of_coeff_rightShift hb).1 ⟨u2, u3⟩ e1 a3 ⟨e2, u1.symm.trans e2⟩
      ⟨e3.trans (u1.symm.trans e2), e4⟩
  · obtain ⟨ha, a1, -, a3⟩ := of_coeff_rightShift ha
    obtain ⟨u1, u2, u3⟩ := of_coeff_varU hu
    rw [e1] at a3
    exact h.op_move_variable_move (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (e1 ▸ a1) hf hlow ha
      (of_coeff_leftShift hb).1 ⟨u2, u3⟩ e1 a3 ⟨e2, u1.symm.trans e2⟩
      ⟨e3.trans (u1.symm.trans e2), e4⟩

/-- The variable of one leg and the exterior generator of the other, in the two orders together, act
by the idempotent on the leftmost interval, if that is on the side of the first leg. -/
theorem op_varU_genC {x : M.Gen} {u e : PureElement m k S}
    (hue : Composable (M.right x) [u, e] (M.right x))
    (hlow : ∀ t, t + 1 < c → t ∉ (M.right x).1) :
    (c + 1 ∉ (M.right x).1 → coeff (varU c : SliceAlgebra m k S) u ≠ 0 →
      coeff (genC (c + 1) : SliceAlgebra m k S) e ≠ 0 →
        M.op x [u, e] x + M.op x [e, u] x = idempotent (M.left x)) ∧
      (c - 1 ∉ (M.right x).1 → coeff (varU (c + 1) : SliceAlgebra m k S) u ≠ 0 →
        coeff (genC c : SliceAlgebra m k S) e ≠ 0 →
          M.op x [u, e] x + M.op x [e, u] x = idempotent (M.left x)) := by
  obtain ⟨e1, e2, e3⟩ := hue
  have hnb := (h.isPreferred x).2.2
  refine ⟨fun hf hu he => ?_, fun hf hu he => ?_⟩ <;> obtain ⟨u1, u2, u3⟩ := of_coeff_varU hu <;>
    obtain ⟨g1, g2, g3⟩ := of_coeff_genC he
  · exact h.op_variable_exterior (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (hnb.resolve_right hf) hf hlow
      ⟨u2, u3⟩ ⟨e1, u1.symm.trans e1⟩ ⟨g2, g3⟩ ⟨g1.trans e3, e3⟩
  · exact h.op_variable_exterior (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (hnb.resolve_left hf) hf hlow
      ⟨u2, u3⟩ ⟨e1, u1.symm.trans e1⟩ ⟨g2, g3⟩ ⟨g1.trans e3, e3⟩

end MinimumLaws

/-! ### Inputs to the right of the cup -/

/-- A minimum puts out an input to the right of its cup moved two places. -/
theorem minimum_op_right_of_cup (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hm : c + 1 ≤ m)
    (hone : c ∈ S ↔ c + 1 ∉ S) {x y : (reducedMinimum m k c S).Gen} {a : PureElement m k S}
    (ha : ∀ t ≤ c + 1, a.totalWeight t = 0)
    (hxy : Composable ((reducedMinimum m k c S).right x) [a] ((reducedMinimum m k c S).right y)) :
    (reducedMinimum m k c S).op x [a] y =
      pureOf ((reducedMinimum m k c S).left x) ((reducedMinimum m k c S).left y)
        (fun t => if t = 0 then 0 else (a.totalWeight (t + 2) : ℤ)) (a.gens.image (· - 2)) := by
  refine ((minimum_readsLow c hc hm S hS hone x y [a]
    (List.forall_mem_singleton.2 ha)).2 a rfl).trans ((if_pos hxy).trans ?_)
  have hgt : ∀ t ∈ a.gens, 2 < t := fun t ht => by
    by_contra hn
    simpa [PureElement.totalWeight, ht] using ha t (by omega)
  rw [show MinimumQuotient.outGens [a] = a.gens.image (· - 2) by
    simp [MinimumQuotient.outGens, Finset.filter_true_of_mem hgt]]
  refine (pureOf_eq _ _ _ _ _ fun t => ?_).symm
  have hmem : t ∈ a.gens.image (· - 2) ↔ t ≠ 0 ∧ t + 2 ∈ a.gens := by
    simp only [Finset.mem_image]
    refine ⟨?_, fun h => ⟨t + 2, h.2, by omega⟩⟩
    rintro ⟨s, hs, rfl⟩
    have := hgt s hs
    exact ⟨by omega, by rwa [Nat.sub_add_cancel this.le]⟩
  simp only [hmem]
  by_cases ht : t = 0 <;> simp [MinimumQuotient.outWeight, PureElement.totalWeight, ht]

end FurtherTheory
