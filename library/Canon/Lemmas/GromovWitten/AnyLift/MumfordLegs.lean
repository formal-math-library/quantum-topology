/-
Mumford's formula for triple Hodge integrals with legs.
-/
import Canon.Lemmas.GromovWitten.AnyLift.FlowTerms
import Canon.Lemmas.GromovWitten.AnyLift.HodgeDerivative
import Canon.Lemmas.GromovWitten.AnyLift.MarksOfParts

/-!
# The derivative of a vertex of localisation in the weights

A vertex of localisation carries flags and marked points.  At a stable vertex a flag is a sum of
marked points, so Mumford's formula passes from marked points to flags.  The terms that this leaves
over are those of the curve that has the flag and one marked point alone.  The formula holds for
the curves without moduli too, both sides being zero.

## Main definitions

* `GromovWitten.AnyLift.labelNumber`: the number of a vertex, as a function of all its labels.
* `GromovWitten.AnyLift.legTerm`: Mumford's formula with flags, without its Bernoulli factor.

## Main results

* `GromovWitten.AnyLift.sum_legTerm`: the formula with one more flag.
* `GromovWitten.AnyLift.derivation_labelNumber`: **the derivative of the number of a vertex.**
-/

noncomputable section

open Finset SplitProduct TopologicalVertex.HodgeSide

namespace SplitProduct

variable {A : Type*} [CommRing A]

/-- Powers of the cardinality go through the split product. -/
theorem splitMul_pow_card {α : Type*} (r : A) (f g : Multiset α → A) (c : Multiset α) :
    splitMul (fun e => r ^ e.card * f e) (fun e => r ^ e.card * g e) c =
      r ^ c.card * splitMul f g c := by
  rw [splitMul, splitMul, ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => ?_)
  rw [← Multiset.mem_antidiagonal.1 hq, Multiset.card_add, pow_add]
  ring

/-- The split product at the image of a multiset. -/
theorem splitMul_map {α β : Type*} (h : α → β) (f g : Multiset β → A) (c : Multiset α) :
    splitMul f g (c.map h) = splitMul (fun e => f (e.map h)) (fun e => g (e.map h)) c := by
  induction c using Multiset.induction_on generalizing f g with
  | empty => simp
  | cons a c ih => simp only [Multiset.map_cons, splitMul_cons, ih]

end SplitProduct

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The number of a vertex with flags and marked points, as a function of all of them. -/
def labelNumber (w : Fin 3 → K) (g : ℕ) (M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) : K :=
  markedVertex g w (M.filterMap Sum.getLeft?) (M.filterMap Sum.getRight?)

/-- The same number without the powers of the product of the weights. -/
def legNumber (w : Fin 3 → K) (g : ℕ) (M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) : K :=
  (∏ i, w i) ^ (1 - M.card : ℤ) * labelNumber w g M

/-- Mumford's formula for `ch_{2p+1}` with flags, without its Bernoulli factor. -/
def legTerm (w : Fin 3 → K) (g p : ℕ) (S : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) : K :=
  legNumber w g (.inr (2 * p + 2) ::ₘ S) -
    (S.map fun x => raiseFactor w (2 * p + 1) x *
      legNumber w g (raiseMark (2 * p + 1) x ::ₘ S.erase x)).sum +
    (1 / 2) * ∑ a ∈ range (2 * p + 1), (-1) ^ a *
      ((if 0 < g then (∏ i, w i) * legNumber w (g - 1) (.inr a ::ₘ .inr (2 * p - a) ::ₘ S) else 0) +
        ∑ g' ∈ range (g + 1), splitMul (fun T => legNumber w g' (.inr a ::ₘ T))
          (fun T => legNumber w (g - g') (.inr (2 * p - a) ::ₘ T)) S)

variable {w : Fin 3 → K}

theorem labelNumber_inl_cons (g : ℕ) (y : Fin 3 × ℕ) (S : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) :
    labelNumber w g (.inl y ::ₘ S) =
      markedVertex g w (y ::ₘ S.filterMap Sum.getLeft?) (S.filterMap Sum.getRight?) := by
  rw [labelNumber, Multiset.filterMap_cons_some Sum.getLeft? (.inl y) S rfl,
    Multiset.filterMap_cons_none (f := Sum.getRight?) (.inl y) S rfl]

theorem labelNumber_inr_cons (g j : ℕ) (S : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) :
    labelNumber w g (.inr j ::ₘ S) =
      markedVertex g w (S.filterMap Sum.getLeft?) (j ::ₘ S.filterMap Sum.getRight?) := by
  rw [labelNumber, Multiset.filterMap_cons_none (f := Sum.getLeft?) (.inr j) S rfl,
    Multiset.filterMap_cons_some Sum.getRight? (.inr j) S rfl]

theorem card_filterMap_getLeft?_add {A B : Type*} (S : Multiset (A ⊕ B)) :
    (S.filterMap Sum.getLeft?).card + (S.filterMap Sum.getRight?).card = S.card := by
  induction S using Multiset.induction_on with
  | empty => rfl
  | cons x S ih =>
    obtain x | x := x
    · rw [Multiset.filterMap_cons_some Sum.getLeft? (.inl x) S rfl,
        Multiset.filterMap_cons_none (f := Sum.getRight?) (.inl x) S rfl,
        Multiset.card_cons, Multiset.card_cons, ← ih, add_right_comm]
    · rw [Multiset.filterMap_cons_none (f := Sum.getLeft?) (.inr x) S rfl,
        Multiset.filterMap_cons_some Sum.getRight? (.inr x) S rfl,
        Multiset.card_cons, Multiset.card_cons, ← ih, add_assoc]

/-- Marked points alone. -/
theorem legNumber_map_inr (hw : ∀ i, w i ≠ 0) (g : ℕ) (d : Multiset ℕ) :
    legNumber w g (d.map .inr) = tripleHodge w g d := by
  have hW : ∏ i, w i ≠ 0 := prod_ne_zero_iff.2 fun i _ => hw i
  have h1 : (d.map (Sum.inr : ℕ → (Fin 3 × ℕ) ⊕ ℕ)).filterMap Sum.getLeft? = 0 := by
    simp [Multiset.filterMap_map, Function.comp_def, Multiset.eq_zero_iff_forall_notMem]
  have h2 : (d.map (Sum.inr : ℕ → (Fin 3 × ℕ) ⊕ ℕ)).filterMap Sum.getRight? = d := by
    simp [Multiset.filterMap_map, Function.comp_def]
  have h3 : markedVertex g w 0 d = (∏ i, w i) ^ ((d.card : ℤ) - 1) * tripleHodge w g d := by
    have e := markedVertex_map g w (Fin.elim0 : Fin 0 → Fin 3 × ℕ) d
    rw [univ_eq_empty, empty_val, Multiset.map_zero] at e
    rw [e, markedNumber, tripleHodge]
    split_ifs with h h'
    · simp [h, flagNumber]
    · simp at h'
    · simp
  rw [legNumber, labelNumber, h1, h2, h3, ← mul_assoc, ← zpow_add₀ hW, Multiset.card_map]
  simp

/-- One more flag at a stable vertex. -/
theorem legNumber_inl_cons {g B : ℕ} {S : Multiset ((Fin 3 × ℕ) ⊕ ℕ)}
    (y : Fin 3 × ℕ) (hS : 2 < 2 * g + S.card + 1) (hB : 3 * g + S.card < B) :
    legNumber w g (.inl y ::ₘ S) =
      ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) * legNumber w g (.inr j ::ₘ S) := by
  have hc := card_filterMap_getLeft?_add S
  rw [legNumber, labelNumber_inl_cons, markedVertex_cons (N := B) _ _ _ _ (by omega) (by omega),
    mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [legNumber, labelNumber_inr_cons, Multiset.card_cons, Multiset.card_cons, mul_left_comm]

/-- The end of one flag. -/
theorem legNumber_inl (y : Fin 3 × ℕ) : legNumber w 0 {.inl y} = flagParameter w y := by
  have h : labelNumber w 0 {.inl y} = flagParameter w y := by
    change markedVertex 0 w (univ.val.map fun _ : Fin 1 => y) 0 = _
    rw [markedVertex_map]
    simp [markedNumber, flagNumber]
  simp [legNumber, h]

/-- The end of one flag with a marked point. -/
theorem legNumber_inl_inr (hw : ∀ i, w i ≠ 0) (y : Fin 3 × ℕ) (a : ℕ) :
    legNumber w 0 {.inl y, .inr a} = (-flagParameter w y) ^ a := by
  have hW : ∏ i, w i ≠ 0 := prod_ne_zero_iff.2 fun i _ => hw i
  have h : labelNumber w 0 {.inl y, .inr a} = (∏ i, w i) * (-flagParameter w y) ^ a := by
    change markedVertex 0 w (univ.val.map fun _ : Fin 1 => y) {a} = _
    rw [markedVertex_map]
    simp [markedNumber]
  rw [legNumber, h, ← mul_assoc, Multiset.card_pair]
  norm_num
  rw [inv_mul_cancel₀ hW, one_mul]

/-- The node of two flags. -/
theorem legNumber_inl_inl (hw : ∀ i, w i ≠ 0) {y y' : Fin 3 × ℕ} (hy : flagParameter w y ≠ 0)
    (hy' : flagParameter w y' ≠ 0) :
    legNumber w 0 {.inl y, .inl y'} = (flagParameter w y + flagParameter w y')⁻¹ := by
  have hW : ∏ i, w i ≠ 0 := prod_ne_zero_iff.2 fun i _ => hw i
  have h : labelNumber w 0 {.inl y, .inl y'} =
      (∏ i, w i) / (flagParameter w y + flagParameter w y') := by
    change markedVertex 0 w (univ.val.map ![y, y']) 0 = _
    rw [markedVertex_map, markedNumber, if_pos rfl, flagNumber_zero_two _ fun j => ?_,
      Fin.prod_univ_three]
    · rfl
    · refine Fin.cases hy (fun j => ?_) j
      rw [Subsingleton.elim j 0]
      exact hy'
  rw [legNumber, h, Multiset.card_pair]
  norm_num
  field_simp

/-- Marked points alone in genus zero and above the dimension. -/
theorem legNumber_map_inr_eq_zero (hw : ∀ i, w i ≠ 0) {d : Multiset ℕ} (h : d.card < d.sum + 3) :
    legNumber w 0 (d.map .inr) = 0 := by
  rw [legNumber_map_inr hw, tripleHodge_eq_zero (by omega)]

/-- The formula with one more label at the vertex. -/
theorem legTerm_cons (g p : ℕ) (x : (Fin 3 × ℕ) ⊕ ℕ) (S : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) :
    legTerm w g p (x ::ₘ S) = legNumber w g (.inr (2 * p + 2) ::ₘ x ::ₘ S) -
      (raiseFactor w (2 * p + 1) x * legNumber w g (raiseMark (2 * p + 1) x ::ₘ S) +
        (S.map fun y => raiseFactor w (2 * p + 1) y *
          legNumber w g (raiseMark (2 * p + 1) y ::ₘ x ::ₘ S.erase y)).sum) +
      (1 / 2) * ∑ a ∈ range (2 * p + 1), (-1) ^ a *
        ((if 0 < g then
            (∏ i, w i) * legNumber w (g - 1) (.inr a ::ₘ .inr (2 * p - a) ::ₘ x ::ₘ S) else 0) +
          ∑ g' ∈ range (g + 1), (splitMul (fun T => legNumber w g' (.inr a ::ₘ T))
              (fun T => legNumber w (g - g') (.inr (2 * p - a) ::ₘ x ::ₘ T)) S +
            splitMul (fun T => legNumber w g' (.inr a ::ₘ x ::ₘ T))
              (fun T => legNumber w (g - g') (.inr (2 * p - a) ::ₘ T)) S)) := by
  rw [legTerm, Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
  simp only [splitMul_cons]
  congr 4
  exact Multiset.map_congr rfl fun y hy => by rw [Multiset.erase_cons_tail_of_mem hy]

variable (hw : ∀ i, w i ≠ 0)
include hw

/-- One more flag at a vertex with a marked point, which may have no further labels. -/
theorem sum_inr_cons (y : Fin 3 × ℕ) {g b B : ℕ}
    {T : Multiset ((Fin 3 × ℕ) ⊕ ℕ)} [Decidable (T = 0)] (hB : 3 * g + T.card + 1 < B) :
    ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) * legNumber w g (.inr b ::ₘ .inr j ::ₘ T) =
      legNumber w g (.inr b ::ₘ .inl y ::ₘ T) -
        if T = 0 then if g = 0 then (-flagParameter w y) ^ b else 0 else 0 := by
  by_cases h : T = 0 ∧ g = 0
  · obtain ⟨rfl, rfl⟩ := h
    have hb : legNumber w 0 {.inr b, .inl y} = (-flagParameter w y) ^ b := by
      rw [Multiset.pair_comm, legNumber_inl_inr hw]
    rw [if_pos rfl, if_pos rfl, sum_eq_zero fun j _ => ?_]
    · exact (sub_eq_zero.2 hb).symm
    · have := legNumber_map_inr_eq_zero hw (d := {b, j}) (by simp)
      exact mul_eq_zero_of_right _ this
  · have hc : T = 0 → g ≠ 0 := fun hT hg => h ⟨hT, hg⟩
    have hst : 2 < 2 * g + (.inr b ::ₘ T : Multiset ((Fin 3 × ℕ) ⊕ ℕ)).card + 1 := by
      rw [Multiset.card_cons]
      rcases eq_or_ne T 0 with hT | hT
      · have := hc hT
        omega
      · have := Multiset.card_pos.2 hT
        omega
    rw [Multiset.cons_swap, legNumber_inl_cons (B := B) y hst (by rw [Multiset.card_cons]; omega)]
    have hz : (if T = 0 then if g = 0 then (-flagParameter w y) ^ b else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exact absurd h2 (hc h1)
      · rfl
      · rfl
    rw [hz, sub_zero]
    exact sum_congr rfl fun j _ => by rw [Multiset.cons_swap]

/-- **Mumford's formula with one more flag** is the sum of the formulas with a marked point in its
place. -/
theorem sum_legTerm {y : Fin 3 × ℕ} (hy : flagParameter w y ≠ 0) {g p B : ℕ}
    {S : Multiset ((Fin 3 × ℕ) ⊕ ℕ)}
    (hS : 2 < 2 * g + S.card + 1) (hB : 3 * g + S.card + 2 < B) :
    ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) * legTerm w g p (.inr j ::ₘ S) =
      legTerm w g p (.inl y ::ₘ S) := by
  classical
  have f1 : ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) *
        legNumber w g (.inr (2 * p + 2) ::ₘ .inr j ::ₘ S) =
      legNumber w g (.inr (2 * p + 2) ::ₘ .inl y ::ₘ S) := by
    rw [sum_inr_cons hw y (by omega)]
    have : (if S = 0 then if g = 0 then (-flagParameter w y) ^ (2 * p + 2) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · subst h1 h2
        simp at hS
      · rfl
      · rfl
    rw [this, sub_zero]
  have f2 : ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) *
        (raiseFactor w (2 * p + 1) (.inr j) *
          legNumber w g (raiseMark (2 * p + 1) (.inr j) ::ₘ S)) =
      raiseFactor w (2 * p + 1) (.inl y) * legNumber w g (raiseMark (2 * p + 1) (.inl y) ::ₘ S) -
        ∑ a ∈ range (2 * p + 1),
          flagParameter w y ^ (2 * p - a) * legNumber w g (.inr a ::ₘ S) := by
    have e := legNumber_inl_cons (w := w) (B := (2 * p + 1) + B) y hS (by omega)
    rw [sum_range_add] at e
    have e1 : flagParameter w y ^ (2 * p + 1) * ∑ a ∈ range (2 * p + 1),
          (flagParameter w y)⁻¹ ^ (a + 1) * legNumber w g (.inr a ::ₘ S) =
        ∑ a ∈ range (2 * p + 1),
          flagParameter w y ^ (2 * p - a) * legNumber w g (.inr a ::ₘ S) := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
      rw [hb, Nat.add_sub_cancel_left, inv_pow]
      field_simp
      ring
    have e2 : flagParameter w y ^ (2 * p + 1) * ∑ j ∈ range B,
          (flagParameter w y)⁻¹ ^ (2 * p + 1 + j + 1) *
            legNumber w g (.inr (2 * p + 1 + j) ::ₘ S) =
        ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) *
          legNumber w g (.inr (j + (2 * p + 1)) ::ₘ S) := by
      have h1 : flagParameter w y ^ (2 * p + 1) * (flagParameter w y)⁻¹ ^ (2 * p + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hy, one_pow]
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [add_assoc (2 * p + 1) j, pow_add _ (2 * p + 1) (j + 1), add_comm j (2 * p + 1)]
      linear_combination
        ((flagParameter w y)⁻¹ ^ (j + 1) * legNumber w g (.inr (2 * p + 1 + j) ::ₘ S)) * h1
    simp only [raiseFactor, raiseMark, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id,
      one_mul]
    rw [e]
    linear_combination -e1 - e2
  have f3 : ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) * (S.map fun x =>
        raiseFactor w (2 * p + 1) x *
          legNumber w g (raiseMark (2 * p + 1) x ::ₘ .inr j ::ₘ S.erase x)).sum =
      (S.map fun x => raiseFactor w (2 * p + 1) x *
        legNumber w g (raiseMark (2 * p + 1) x ::ₘ .inl y ::ₘ S.erase x)).sum := by
    simp only [← Multiset.sum_map_mul_left]
    rw [← Multiset.sum_map_sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
    have hc := Multiset.card_erase_add_one hx
    rw [Multiset.cons_swap, legNumber_inl_cons (B := B) y (by rw [Multiset.card_cons]; omega)
      (by rw [Multiset.card_cons]; omega), mul_sum]
    exact sum_congr rfl fun j _ => by rw [Multiset.cons_swap]; ring
  have f4 : ∀ a b, ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) *
        (if 0 < g then
          (∏ i, w i) * legNumber w (g - 1) (.inr a ::ₘ .inr b ::ₘ .inr j ::ₘ S) else 0) =
      if 0 < g then
        (∏ i, w i) * legNumber w (g - 1) (.inr a ::ₘ .inr b ::ₘ .inl y ::ₘ S) else 0 :=
      fun a b => by
    split_ifs with hg
    · have hx : ∀ x : (Fin 3 × ℕ) ⊕ ℕ,
          (.inr a ::ₘ .inr b ::ₘ x ::ₘ S) = x ::ₘ .inr a ::ₘ .inr b ::ₘ S := fun x => by
         rw [Multiset.cons_swap (.inr b) x, Multiset.cons_swap (.inr a) x]
      simp only [hx]
      rw [legNumber_inl_cons (B := B) y (by simp only [Multiset.card_cons]; omega)
        (by simp only [Multiset.card_cons]; omega), mul_sum]
      exact sum_congr rfl fun j _ => by ring
    · simp
  have f5 : ∀ g' ≤ g, ∀ (b : ℕ) (f : Multiset ((Fin 3 × ℕ) ⊕ ℕ) → K),
      ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) *
        splitMul (fun T => legNumber w g' (.inr b ::ₘ .inr j ::ₘ T)) f S =
      splitMul (fun T => legNumber w g' (.inr b ::ₘ .inl y ::ₘ T)) f S -
        (if g' = 0 then (-flagParameter w y) ^ b else 0) * f S := fun g' hg b f => by
    rw [← GraphSum.splitMul_ite_zero, ← splitMul_sub_left]
    simp only [← splitMul_const_mul_left]
    rw [← splitMul_finsetSum_left]
    refine splitMul_congr (fun T hT => ?_) fun _ _ => rfl
    have := Multiset.card_le_card hT
    exact sum_inr_cons hw y (by omega)
  have f6 : ∀ a ∈ range (2 * p + 1), ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) * ((-1) ^ a *
      ((if 0 < g then
          (∏ i, w i) * legNumber w (g - 1) (.inr a ::ₘ .inr (2 * p - a) ::ₘ .inr j ::ₘ S) else 0) +
        ∑ g' ∈ range (g + 1), (splitMul (fun T => legNumber w g' (.inr a ::ₘ T))
            (fun T => legNumber w (g - g') (.inr (2 * p - a) ::ₘ .inr j ::ₘ T)) S +
          splitMul (fun T => legNumber w g' (.inr a ::ₘ .inr j ::ₘ T))
            (fun T => legNumber w (g - g') (.inr (2 * p - a) ::ₘ T)) S))) =
      (-1) ^ a *
      ((if 0 < g then
          (∏ i, w i) * legNumber w (g - 1) (.inr a ::ₘ .inr (2 * p - a) ::ₘ .inl y ::ₘ S) else 0) +
        ∑ g' ∈ range (g + 1), (splitMul (fun T => legNumber w g' (.inr a ::ₘ T))
            (fun T => legNumber w (g - g') (.inr (2 * p - a) ::ₘ .inl y ::ₘ T)) S +
          splitMul (fun T => legNumber w g' (.inr a ::ₘ .inl y ::ₘ T))
            (fun T => legNumber w (g - g') (.inr (2 * p - a) ::ₘ T)) S)) -
      (flagParameter w y ^ (2 * p - a) * legNumber w g (.inr a ::ₘ S) +
        flagParameter w y ^ a * legNumber w g (.inr (2 * p - a) ::ₘ S)) :=
      fun a ha => by
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
    have e : ∀ g' ∈ range (g + 1), ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) *
        (splitMul (fun T => legNumber w g' (.inr a ::ₘ T))
            (fun T => legNumber w (g - g') (.inr b ::ₘ .inr j ::ₘ T)) S +
          splitMul (fun T => legNumber w g' (.inr a ::ₘ .inr j ::ₘ T))
            (fun T => legNumber w (g - g') (.inr b ::ₘ T)) S) =
        splitMul (fun T => legNumber w g' (.inr a ::ₘ T))
          (fun T => legNumber w (g - g') (.inr b ::ₘ .inl y ::ₘ T)) S +
          splitMul (fun T => legNumber w g' (.inr a ::ₘ .inl y ::ₘ T))
            (fun T => legNumber w (g - g') (.inr b ::ₘ T)) S -
        ((if g' = g then (-flagParameter w y) ^ b * legNumber w g (.inr a ::ₘ S) else 0) +
          if g' = 0 then (-flagParameter w y) ^ a * legNumber w g (.inr b ::ₘ S) else 0) :=
        fun g' hg' => by
      have hg : g' ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hg')
      simp only [mul_add, sum_add_distrib, splitMul_comm (fun T => legNumber w g' (.inr a ::ₘ T))]
      rw [f5 g' hg, f5 (g - g') (Nat.sub_le g g')]
      have h1 : (if g - g' = 0 then (-flagParameter w y) ^ b else 0) *
            legNumber w g' (.inr a ::ₘ S) =
          if g' = g then (-flagParameter w y) ^ b * legNumber w g (.inr a ::ₘ S) else 0 := by
        by_cases h : g' = g
        · subst h
          simp
        · rw [if_neg (by omega), if_neg h, zero_mul]
      have h2 : (if g' = 0 then (-flagParameter w y) ^ a else 0) *
            legNumber w (g - g') (.inr b ::ₘ S) =
          if g' = 0 then (-flagParameter w y) ^ a * legNumber w g (.inr b ::ₘ S) else 0 := by
        split_ifs with h
        · rw [h, Nat.sub_zero]
        · rw [zero_mul]
      rw [h1, h2]
      ring
    have hb' : 2 * p - a = b := by omega
    rw [hb']
    refine (sum_congr rfl fun j _ => show _ = (-1) ^ a * ((flagParameter w y)⁻¹ ^ (j + 1) *
        (if 0 < g then
          (∏ i, w i) * legNumber w (g - 1) (.inr a ::ₘ .inr b ::ₘ .inr j ::ₘ S) else 0) +
        ∑ g' ∈ range (g + 1), (flagParameter w y)⁻¹ ^ (j + 1) *
          (splitMul (fun T => legNumber w g' (.inr a ::ₘ T))
            (fun T => legNumber w (g - g') (.inr b ::ₘ .inr j ::ₘ T)) S +
          splitMul (fun T => legNumber w g' (.inr a ::ₘ .inr j ::ₘ T))
            (fun T => legNumber w (g - g') (.inr b ::ₘ T)) S)) by rw [← mul_sum]; ring).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_comm, f4, sum_congr rfl e, sum_sub_distrib,
      sum_add_distrib (f := fun g' => if g' = g then _ else _), sum_ite_eq', sum_ite_eq',
      if_pos (mem_range.2 (Nat.lt_succ_self g)), if_pos (mem_range.2 (Nat.succ_pos g)),
      neg_pow (flagParameter w y) a, neg_pow (flagParameter w y) b]
    have h1 : (-1 : K) ^ a * (-1) ^ b = 1 := by rw [← pow_add, ← hb, pow_mul, neg_one_sq, one_pow]
    have h2 : (-1 : K) ^ a * (-1) ^ a = 1 := by rw [← mul_pow]; simp
    linear_combination -(flagParameter w y ^ b * legNumber w g (.inr a ::ₘ S)) * h1 -
      (flagParameter w y ^ a * legNumber w g (.inr b ::ₘ S)) * h2
  have f7 : ∑ a ∈ range (2 * p + 1), flagParameter w y ^ a *
        legNumber w g (.inr (2 * p - a) ::ₘ S) =
      ∑ a ∈ range (2 * p + 1), flagParameter w y ^ (2 * p - a) * legNumber w g (.inr a ::ₘ S) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun a ha => ?_
    have := Finset.mem_range.1 ha
    rw [show 2 * p + 1 - 1 - a = 2 * p - a by omega, show 2 * p - (2 * p - a) = a by omega]
  have f8 : ∀ (a b c : ℕ → K) (u : ℕ → ℕ → K), ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) *
      (a j - (b j + c j) + (1 / 2) * ∑ i ∈ range (2 * p + 1), u i j) =
      ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) * a j -
        (∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) * b j +
        ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) * c j) +
        (1 / 2) * ∑ i ∈ range (2 * p + 1),
          ∑ j ∈ range B, (flagParameter w y)⁻¹ ^ (j + 1) * u i j := by
    intro a b c u
    rw [sum_comm, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← mul_sum]; ring
  simp only [legTerm_cons]
  rw [f8, f1, f2, f3, sum_congr rfl f6, sum_sub_distrib, sum_add_distrib
    (f := fun a => flagParameter w y ^ (2 * p - a) * _), f7]
  have : CharZero K := algebraRat.charZero K
  have h2 : (1 / 2 : K) * 2 = 1 := by norm_num
  linear_combination -(∑ a ∈ range (2 * p + 1), flagParameter w y ^ (2 * p - a) *
    legNumber w g (.inr a ::ₘ S)) * h2

/-- With marked points alone the formula is that of Mumford. -/
theorem legTerm_map_inr (g p : ℕ) (d : Multiset ℕ) :
    legTerm w g p (d.map .inr) = mumfordTerm (∏ i, w i) (tripleHodge w) g p d := by
  have e : ∀ (g k : ℕ) (d : Multiset ℕ),
      legNumber w g (.inr k ::ₘ d.map .inr) = tripleHodge w g (k ::ₘ d) :=
    fun g k d => by rw [← legNumber_map_inr hw, Multiset.map_cons]
  have e2 : ∀ (g k l : ℕ) (d : Multiset ℕ), legNumber w g (.inr k ::ₘ .inr l ::ₘ d.map .inr) =
      tripleHodge w g (k ::ₘ l ::ₘ d) := fun g k l d => by
    rw [← legNumber_map_inr hw, Multiset.map_cons, Multiset.map_cons]
  rw [legTerm, mumfordTerm, Multiset.map_map]
  simp only [splitMul_map, e, e2]
  congr 3
  refine Multiset.map_congr rfl fun k hk => ?_
  rw [Function.comp_apply, ← Multiset.map_erase _ Sum.inr_injective]
  simp [raiseFactor, raiseMark, e]

/-- One marked point alone in genus zero. -/
theorem inr_eq_zero (a : ℕ) : legNumber w 0 {.inr a} = 0 := by
  simpa using legNumber_map_inr_eq_zero hw (d := {a}) (by simp)

/-- Two marked points alone in genus zero. -/
theorem inr_inr_eq_zero (a b : ℕ) : legNumber w 0 {.inr a, .inr b} = 0 := by
  simpa using legNumber_map_inr_eq_zero hw (d := {a, b}) (by simp)

/-- The formula at the end of one flag. -/
theorem legTerm_inl (y : Fin 3 × ℕ) (p : ℕ) : legTerm w 0 p {.inl y} = 0 := by
  have h1 : ∀ a, legNumber w 0 (.inr a ::ₘ .inl y ::ₘ 0) = (-flagParameter w y) ^ a := fun a => by
    rw [Multiset.cons_swap]
    exact legNumber_inl_inr hw y a
  have h2 : ∀ a, legNumber w 0 (.inr a ::ₘ 0) = 0 := inr_eq_zero hw
  have h3 : legNumber w 0 (.inl y ::ₘ 0) = flagParameter w y := legNumber_inl y
  change legTerm w 0 p (.inl y ::ₘ 0) = 0
  rw [legTerm_cons]
  simp [-Multiset.cons_zero, h1, h2, h3, raiseFactor, raiseMark]
  have hp : (-1 : K) ^ (2 * p) = 1 := by simp
  linear_combination flagParameter w y ^ (2 * p + 2) * hp

/-- The formula at the end of one flag with a marked point. -/
theorem legTerm_inl_inr (y : Fin 3 × ℕ) (k p : ℕ) :
    legTerm w 0 p {.inl y, .inr k} = 0 := by
  have h1 : ∀ a, legNumber w 0 (.inr a ::ₘ .inl y ::ₘ 0) = (-flagParameter w y) ^ a := fun a => by
    rw [Multiset.cons_swap]
    exact legNumber_inl_inr hw y a
  have h1' : ∀ a, legNumber w 0 (.inl y ::ₘ .inr a ::ₘ 0) = (-flagParameter w y) ^ a :=
    legNumber_inl_inr hw y
  have h2 : ∀ a, legNumber w 0 (.inr a ::ₘ 0) = 0 := inr_eq_zero hw
  have h3 : ∀ a b, legNumber w 0 (.inr a ::ₘ .inr b ::ₘ 0) = 0 := inr_inr_eq_zero hw
  have h4 : legNumber w 0 (.inr (2 * p + 2) ::ₘ .inl y ::ₘ .inr k ::ₘ 0) = 0 := by
    rw [Multiset.cons_swap, legNumber_inl_cons (B := 3) y (by simp) (by simp)]
    refine sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
    exact legNumber_map_inr_eq_zero hw (d := {j, 2 * p + 2, k}) (by simp)
  change legTerm w 0 p (.inl y ::ₘ .inr k ::ₘ 0) = 0
  rw [legTerm_cons, h4]
  simp [-Multiset.cons_zero, splitMul_cons, h1, h1', h2, h3, raiseFactor, raiseMark]
  have hp : (-1 : K) ^ (2 * p) = 1 := by simp
  linear_combination flagParameter w y ^ (k + 2 * p + 1) * (-1) ^ k * hp

/-- The formula at the node of two flags. -/
theorem legTerm_inl_inl {y y' : Fin 3 × ℕ} (hy : flagParameter w y ≠ 0)
    (hy' : flagParameter w y' ≠ 0) (h : flagParameter w y + flagParameter w y' ≠ 0)
    (p : ℕ) : legTerm w 0 p {.inl y, .inl y'} = 0 := by
  have h1 : ∀ y a, legNumber w 0 (.inr a ::ₘ .inl y ::ₘ 0) = (-flagParameter w y) ^ a :=
    fun y a => by
    rw [Multiset.cons_swap]
    exact legNumber_inl_inr hw y a
  have h2 : ∀ a, legNumber w 0 (.inr a ::ₘ 0) = 0 := inr_eq_zero hw
  have h3 : legNumber w 0 (.inl y ::ₘ .inl y' ::ₘ 0) = (flagParameter w y + flagParameter w y')⁻¹ :=
    legNumber_inl_inl hw hy hy'
  have h3' : legNumber w 0 (.inl y' ::ₘ .inl y ::ₘ 0) =
      (flagParameter w y + flagParameter w y')⁻¹ := by rw [Multiset.cons_swap, h3]
  have h4 : legNumber w 0 (.inr (2 * p + 2) ::ₘ .inl y ::ₘ .inl y' ::ₘ 0) = 0 := by
    rw [Multiset.cons_swap, legNumber_inl_cons (B := 3) y (by simp) (by simp)]
    refine sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
    rw [Multiset.cons_swap (Sum.inr (2 * p + 2)) (Sum.inl y'),
      Multiset.cons_swap (Sum.inr j) (Sum.inl y'),
      legNumber_inl_cons (B := 3) y' (by simp) (by simp)]
    refine sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
    exact legNumber_map_inr_eq_zero hw (d := {i, j, 2 * p + 2}) (by simp)
  have h5 : ∀ u v : K, u + v ≠ 0 →
      ∑ a ∈ range (2 * p + 1), (-1) ^ a * ((-u) ^ a * (-v) ^ (2 * p - a)) =
        (u ^ (2 * p + 1) + v ^ (2 * p + 1)) * (u + v)⁻¹ := fun u v huv => by
      have e := (Commute.all u (-v)).geom_sum₂_mul (2 * p + 1)
      rw [sub_neg_eq_add, Odd.neg_pow ⟨p, rfl⟩, sub_neg_eq_add] at e
      rw [eq_mul_inv_iff_mul_eq₀ huv, ← e]
      refine congrArg (· * _) (sum_congr rfl fun a _ => ?_)
      rw [neg_pow u, ← mul_assoc, ← mul_assoc, ← mul_pow]
      simp
  change legTerm w 0 p (.inl y ::ₘ .inl y' ::ₘ 0) = 0
  rw [legTerm_cons, h4]
  simp only [splitMul_cons]
  simp [-Multiset.cons_zero, h1, h2, h3, h3', raiseFactor, raiseMark, mul_add, sum_add_distrib,
    h5 _ _ h, h5 (flagParameter w y') (flagParameter w y) (by rwa [add_comm])]
  have : CharZero K := algebraRat.charZero K
  have e : (2⁻¹ : K) * 2 = 1 := by norm_num
  linear_combination (flagParameter w y ^ (2 * p + 1) + flagParameter w y' ^ (2 * p + 1)) *
    (flagParameter w y + flagParameter w y')⁻¹ * e

/-- The derivative of a vertex without the powers of the product of the weights. -/
theorem derivation_legNumber (D : Derivation ℚ K K) {g N : ℕ} {S : Multiset ((Fin 3 × ℕ) ⊕ ℕ)}
    (hD : ∀ y, .inl y ∈ S → D (flagParameter w y) = 0)
    (hz : ∀ y y', .inl y ∈ S → .inl y' ∈ S → flagParameter w y + flagParameter w y' ≠ 0)
    (hN : 3 * g + S.card ≤ 2 * N) :
    D (legNumber w g S) = g * (∑ i, D (w i) / w i) * legNumber w g S +
      ∑ p ∈ range N, algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) *
        (∑ i, D (w i) / w i ^ (2 * p + 2)) * legTerm w g p S := by
  obtain ⟨L, k, rfl⟩ : ∃ (L : Multiset (Fin 3 × ℕ)) (k : Multiset ℕ),
      S = L.map .inl + k.map .inr := by
    clear hD hz hN
    induction S using Multiset.induction_on with
    | empty => exact ⟨0, 0, rfl⟩
    | cons x S ih =>
      obtain ⟨L, k, rfl⟩ := ih
      obtain y | j := x
      · exact ⟨y ::ₘ L, k, by rw [Multiset.map_cons, Multiset.cons_add]⟩
      · exact ⟨L, j ::ₘ k, by rw [Multiset.map_cons, Multiset.add_cons]⟩
  induction L using Multiset.induction_on generalizing k with
  | empty =>
    rw [Multiset.map_zero, zero_add] at hN ⊢
    rw [Multiset.card_map] at hN
    simp only [legTerm_map_inr hw, legNumber_map_inr hw]
    exact derivation_tripleHodge D hw g k hN
  | cons y L ih =>
    rw [Multiset.map_cons, Multiset.cons_add] at hD hz hN ⊢
    set T : Multiset ((Fin 3 × ℕ) ⊕ ℕ) := L.map .inl + k.map .inr with hT
    have hDy := hD y (Multiset.mem_cons_self _ _)
    have hy : flagParameter w y ≠ 0 := fun h => hz y y (Multiset.mem_cons_self _ _)
      (Multiset.mem_cons_self _ _)
      (by rw [h, add_zero])
    have hinv : D (flagParameter w y)⁻¹ = 0 := by rw [D.leibniz_inv, hDy, smul_zero]
    by_cases hst : 2 < 2 * g + T.card + 1
    · have ih' : ∀ j, D (legNumber w g (.inr j ::ₘ T)) =
          g * (∑ i, D (w i) / w i) * legNumber w g (.inr j ::ₘ T) +
          ∑ p ∈ range N, algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) *
            (∑ i, D (w i) / w i ^ (2 * p + 2)) * legTerm w g p (.inr j ::ₘ T) := fun j => by
        have hj : L.map .inl + (j ::ₘ k).map .inr = .inr j ::ₘ T := by
          rw [Multiset.map_cons, Multiset.add_cons]
        have hmem : ∀ x : Fin 3 × ℕ, .inl x ∈ Sum.inr j ::ₘ T → .inl x ∈ Sum.inl y ::ₘ T :=
          fun x hx => Multiset.mem_cons_of_mem ((Multiset.mem_cons.1 hx).resolve_left (by simp))
        have := ih (j ::ₘ k)
        rw [hj] at this
        exact this (fun x hx => hD x (hmem x hx))
          (fun x x' hx hx' => hz x x' (hmem x hx) (hmem x' hx'))
          (by rw [Multiset.card_cons] at hN ⊢; exact hN)
      have hj : ∀ j, D ((flagParameter w y)⁻¹ ^ (j + 1) * legNumber w g (.inr j ::ₘ T)) =
          g * (∑ i, D (w i) / w i) *
            ((flagParameter w y)⁻¹ ^ (j + 1) * legNumber w g (.inr j ::ₘ T)) +
          ∑ p ∈ range N, algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) *
            (∑ i, D (w i) / w i ^ (2 * p + 2)) *
              ((flagParameter w y)⁻¹ ^ (j + 1) * legTerm w g p (.inr j ::ₘ T)) := fun j => by
        rw [D.leibniz, D.leibniz_pow, hinv, smul_zero, smul_zero, smul_zero, add_zero, smul_eq_mul,
          ih', mul_add, mul_left_comm]
        refine congrArg _ ?_
        rw [mul_sum]
        exact sum_congr rfl fun p _ => by ring
      have hB : 3 * g + T.card + 2 < 3 * g + T.card + 3 := Nat.lt_succ_self _
      rw [legNumber_inl_cons y hst (by omega : 3 * g + T.card < 3 * g + T.card + 3), map_sum,
        sum_congr rfl fun j _ => hj j, sum_add_distrib, ← mul_sum, sum_comm]
      exact congrArg _ (sum_congr rfl fun p _ => by rw [← mul_sum, sum_legTerm hw hy hst hB])
    · obtain rfl : g = 0 := by omega
      have h0 : ∀ x : K, ((0 : ℕ) : K) * (∑ i, D (w i) / w i) * x = 0 := fun x => by simp
      rw [h0, zero_add]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : T.card ≤ 1) with hT0 | hT1
      · have e : legNumber w 0 (.inl y ::ₘ 0) = flagParameter w y := legNumber_inl y
        rw [Multiset.card_eq_zero.1 hT0, e, hDy]
        exact (sum_eq_zero fun p _ => mul_eq_zero_of_right _ (legTerm_inl hw y p)).symm
      · obtain ⟨x | a, hx⟩ := Multiset.card_eq_one.1 hT1
        · have hx' : .inl x ∈ Sum.inl y ::ₘ T := by simp [hx]
          have hzx := hz y x (Multiset.mem_cons_self _ _) hx'
          have hx0 : flagParameter w x ≠ 0 := fun h => hz x x hx' hx' (by rw [h, add_zero])
          have e : legNumber w 0 (.inl y ::ₘ {.inl x}) =
            (flagParameter w y + flagParameter w x)⁻¹ := legNumber_inl_inl hw hy hx0
          rw [hx, e, D.leibniz_inv, map_add, hDy, hD x hx', add_zero, smul_zero]
          exact (sum_eq_zero fun p _ =>
            mul_eq_zero_of_right _ (legTerm_inl_inl hw hy hx0 hzx p)).symm
        · have e : legNumber w 0 (.inl y ::ₘ {.inr a}) = (-flagParameter w y) ^ a :=
            legNumber_inl_inr hw y a
          rw [hx, e, D.leibniz_pow, map_neg, hDy, neg_zero, smul_zero, smul_zero]
          exact (sum_eq_zero fun p _ => mul_eq_zero_of_right _ (legTerm_inl_inr hw y a p)).symm

/-- The number of a vertex with one of its labels in front. -/
theorem labelNumber_cons (g : ℕ) (x : (Fin 3 × ℕ) ⊕ ℕ) (T : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) :
    labelNumber w g (x ::ₘ T) = (∏ i, w i) ^ T.card * legNumber w g (x ::ₘ T) := by
  have hW : (∏ i, w i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hw i
  rw [legNumber, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hW, Multiset.card_cons]
  simp

/-- Mumford's formula for the numbers of the vertices themselves. -/
theorem prod_pow_mul_legTerm (g p : ℕ) (x : (Fin 3 × ℕ) ⊕ ℕ) (T : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) :
    (∏ i, w i) ^ T.card * legTerm w g p (x ::ₘ T) =
      (∏ i, w i)⁻¹ * labelNumber w g (.inr (2 * p + 2) ::ₘ x ::ₘ T) -
        ((x ::ₘ T).map fun y => raiseFactor w (2 * p + 1) y *
          labelNumber w g (raiseMark (2 * p + 1) y ::ₘ (x ::ₘ T).erase y)).sum +
        (2 * (∏ i, w i))⁻¹ * ∑ a ∈ range (2 * p + 1), (-1) ^ a *
          ((if 0 < g then labelNumber w (g - 1) (.inr a ::ₘ .inr (2 * p - a) ::ₘ x ::ₘ T) else 0) +
            ∑ g' ∈ range (g + 1), splitMul (fun S => labelNumber w g' (.inr a ::ₘ S))
              (fun S => labelNumber w (g - g') (.inr (2 * p - a) ::ₘ S)) (x ::ₘ T)) := by
  have hW : (∏ i, w i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hw i
  have h2 : (2 * (∏ i, w i))⁻¹ * (∏ i, w i) = 1 / 2 := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hW, mul_one, one_div]
  simp only [labelNumber_cons hw, splitMul_pow_card]
  rw [legTerm, mul_add, mul_sub]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · rw [Multiset.card_cons, pow_succ', mul_assoc, inv_mul_cancel_left₀ hW]
  · rw [← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun y hy => ?_)
    rw [Multiset.card_erase_of_mem hy, Multiset.card_cons, Nat.pred_succ, mul_left_comm]
  · rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum]
    simp only [Multiset.card_cons]
    generalize ∑ g' ∈ range (g + 1), splitMul (fun T => legNumber w g' (.inr a ::ₘ T))
      (fun T => legNumber w (g - g') (.inr (2 * p - a) ::ₘ T)) (x ::ₘ T) = s
    generalize legNumber w (g - 1) (.inr a ::ₘ .inr (2 * p - a) ::ₘ x ::ₘ T) = t
    split_ifs
    · linear_combination -((-1) ^ a * (∏ i, w i) ^ T.card * ((∏ i, w i) * t + s)) * h2
    · linear_combination -((-1) ^ a * (∏ i, w i) ^ T.card * s) * h2

/-- **The derivative of the number of a vertex** in the weights. -/
theorem derivation_labelNumber (D : Derivation ℚ K K) {g N : ℕ} {M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)}
    (hM : M ≠ 0) (hD : ∀ y, .inl y ∈ M → D (flagParameter w y) = 0)
    (hz : ∀ y y', .inl y ∈ M → .inl y' ∈ M → flagParameter w y + flagParameter w y' ≠ 0)
    (hN : 3 * g + M.card ≤ 2 * N) :
    D (labelNumber w g M) = (g + M.card - 1) * (∑ i, D (w i) / w i) * labelNumber w g M +
      ∑ p ∈ range N, algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) *
        (∑ i, D (w i) / w i ^ (2 * p + 2)) *
        ((∏ i, w i)⁻¹ * labelNumber w g (.inr (2 * p + 2) ::ₘ M) -
          (M.map fun y => raiseFactor w (2 * p + 1) y *
            labelNumber w g (raiseMark (2 * p + 1) y ::ₘ M.erase y)).sum +
          (2 * (∏ i, w i))⁻¹ * ∑ a ∈ range (2 * p + 1), (-1) ^ a *
            ((if 0 < g then labelNumber w (g - 1) (.inr a ::ₘ .inr (2 * p - a) ::ₘ M) else 0) +
              ∑ g' ∈ range (g + 1), splitMul (fun S => labelNumber w g' (.inr a ::ₘ S))
                (fun S => labelNumber w (g - g') (.inr (2 * p - a) ::ₘ S)) M)) := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hM
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hDW := derivation_prod_weights D hw
  simp only [← prod_pow_mul_legTerm hw]
  have hpow : D ((∏ i, w i) ^ T.card) = T.card * (∑ i, D (w i) / w i) * (∏ i, w i) ^ T.card := by
    rw [D.leibniz_pow, hDW, smul_eq_mul, nsmul_eq_mul]
    rcases T.card with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      ring
  rw [labelNumber_cons hw, D.leibniz, derivation_legNumber hw D hD hz hN, hpow, smul_eq_mul,
    smul_eq_mul, mul_add, add_right_comm]
  refine congrArg₂ _ ?_ ?_
  · rw [Multiset.card_cons]
    push_cast
    ring
  · rw [mul_sum]
    exact sum_congr rfl fun p _ => by ring

end GromovWitten.AnyLift
