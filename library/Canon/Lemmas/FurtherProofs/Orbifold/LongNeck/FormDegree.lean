/-
The signs over a union of four-orbifolds and the order of the ends, for normalised degrees.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndDegrees
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitSigns

/-!
# Normalised degrees and the order of the ends of a union

Two four-orbifolds are joined at some of their ends.  The sign of a change of the limit at one end
depends on the degrees at the ends which come later.  If the operators with limits of degree zero
have the parity zero, the signs over the union are those over the halves, up to a sign which depends
only on the degrees at the other ends and on the sum of the degrees on the neck.

## Main definition

* `FurtherProofs.Orbifold.LongNeck.IsFormDegree`: the functions which give this sign.

## Main results

* `FurtherProofs.Orbifold.LongNeck.exists_isFormDegree`: they exist if the joined ends come last
  and in the same order.
* `FurtherProofs.Orbifold.LongNeck.IsFormDegree.mul_joined`,
  `FurtherProofs.Orbifold.LongNeck.IsFormDegree.mul_left`,
  `FurtherProofs.Orbifold.LongNeck.IsFormDegree.mul_right`: the changes are those of the signs on
  the halves and on the whole.
-/

open Function
open FurtherProofs.InstantonKnot (endSign exists_unionDegree laterSum neg_one_pow_val_mul)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {η κ κ' : Type*} [Fintype η] [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

/-- Two four-orbifolds with the ends `η ⊕ κ` and `η ⊕ κ'` in the orders `r₁` and `r₂` are joined at
the ends `η`, and `r` is the order of the other ends.  The function `q` of the degrees at the other
ends and of the sum of the degrees at the joined ends changes like the signs on the halves and on
the whole, and it vanishes for degrees zero. -/
structure IsFormDegree (ε : κ → ℝ) (ε' : κ' → ℝ) (r₁ : η ⊕ κ → ℕ) (r₂ : η ⊕ κ' → ℕ)
    (r : κ ⊕ κ' → ℕ) (q : (κ → ZMod 2) → (κ' → ZMod 2) → ZMod 2 → ZMod 2) : Prop where
  apply_zero : q 0 0 0 = 0
  joined (v : η → ZMod 2) (a : κ → ZMod 2) (b : κ' → ZMod 2) (u : ZMod 2) (k : η) :
    q a b (∑ j, v j + u) + q a b (∑ j, v j) = u *
      (laterSum (Sum.elim (fun _ => 1) ε) r₁ (Sum.elim v a) (.inl k) +
        laterSum (Sum.elim (fun _ => -1) ε') r₂ (Sum.elim v b) (.inl k) +
        (∑ j, a j + ∑ j, b j + 1))
  left (v : η → ZMod 2) (a : κ → ZMod 2) (b : κ' → ZMod 2) (u : ZMod 2) (k : κ) :
    q (update a k (a k + u)) b (∑ j, v j) + q a b (∑ j, v j) = u *
      (laterSum (Sum.elim ε ε') r (Sum.elim a b) (.inl k) +
        laterSum (Sum.elim (fun _ => 1) ε) r₁ (Sum.elim v a) (.inr k) +
        if ε k = 1 then 0 else ∑ j, v j + ∑ j, b j)
  right (v : η → ZMod 2) (a : κ → ZMod 2) (b : κ' → ZMod 2) (u : ZMod 2) (k : κ') :
    q a (update b k (b k + u)) (∑ j, v j) + q a b (∑ j, v j) = u *
      (laterSum (Sum.elim ε ε') r (Sum.elim a b) (.inr k) +
        laterSum (Sum.elim (fun _ => -1) ε') r₂ (Sum.elim v b) (.inr k) +
        if ε' k = 1 then ∑ j, v j + ∑ j, a j else 0)

variable {ε : κ → ℝ} {ε' : κ' → ℝ} {r₁ : η ⊕ κ → ℕ} {r₂ : η ⊕ κ' → ℕ} {r : κ ⊕ κ' → ℕ}

/-- Such functions exist if the joined ends come last and in the same order. -/
theorem exists_isFormDegree (hε : ∀ k, ε k = 1 ∨ ε k = -1) (hε' : ∀ k, ε' k = 1 ∨ ε' k = -1)
    (h₁ : ∀ j k, ε j = ε k → r₁ (.inr j) = r₁ (.inr k) → j = k)
    (h₂ : ∀ j k, ε' j = ε' k → r₂ (.inr j) = r₂ (.inr k) → j = k)
    (hr : ∀ j k, Sum.elim ε ε' j = Sum.elim ε ε' k → r j = r k → j = k)
    (hη : ∀ j k, r₁ (.inl j) < r₁ (.inl k) ↔ r₂ (.inl j) < r₂ (.inl k))
    (hl₁ : ∀ k, ε k = 1 → ∀ j, r₁ (.inr k) < r₁ (.inl j))
    (hl₂ : ∀ k, ε' k = -1 → ∀ j, r₂ (.inr k) < r₂ (.inl j)) :
    ∃ q, IsFormDegree ε ε' r₁ r₂ r q := by
  obtain ⟨q, hq⟩ := exists_unionDegree hε hε' h₁ h₂ hr hη hl₁ hl₂ 0 0
  have h0 (a b c : ZMod 2) : a + c + (b + c) = a + b := by
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  refine ⟨fun a b D => q a b D + q 0 0 0, CharTwo.add_self_eq_zero _, fun v a b u k => ?_,
    fun v a b u k => ?_, fun v a b u k => ?_⟩
  · have key : ∀ u L L' a b D : ZMod 2,
        u * (L + L' + (0 + D + a) + (0 + D + b) + u) = u * (L + L' + (a + b + 1)) := by decide
    exact (h0 _ _ _).trans (((hq v a b u).1 k).trans (key _ _ _ _ _ _))
  · refine (h0 _ _ _).trans (((hq v a b u).2.1 k).trans ?_)
    rw [zero_add]
  · refine (h0 _ _ _).trans (((hq v a b u).2.2 k).trans ?_)
    rw [zero_add]

section Signs

/-- The sign of a change of a limit as a power of minus one. -/
private theorem endSign_toDual {κ 𝓛 : Type*} (ε : κ → ℝ) (r : κ → ℕ) (d : κ → 𝓛 → ZMod 2)
    (a : (κ → 𝓛) → ZMod 2) (x : κ → 𝓛) (k : κ) (t : 𝓛) :
    endSign ε (fun k => OrderDual.toDual (r k)) d a x k t = (-1) ^ ((d k (x k) + d k t) *
      (laterSum ε r (fun j => d j (x j)) k + if ε k = 1 then a x else 0)).val := by
  rw [endSign, mul_add, ← neg_one_pow_val_mul, mul_comm]
  refine congrArg₂ (· * ·) rfl ?_
  split_ifs
  · rfl
  · rw [mul_zero, ZMod.val_zero, pow_zero]

private theorem laterSum_congr {κ : Type*} {ε : κ → ℝ} {r : κ → ℕ} {v w : κ → ZMod 2} {k : κ}
    (h : ∀ j ≠ k, v j = w j) : laterSum ε r v k = laterSum ε r w k :=
  finsum_congr fun j => finsum_congr_Prop rfl fun hj => h j fun h => (h ▸ hj.2).false

private theorem sum_update {κ 𝓛 : Type*} [Fintype κ] [DecidableEq κ] (d : κ → 𝓛 → ZMod 2)
    (x : κ → 𝓛) (k : κ) (t : 𝓛) :
    ∑ j, d j (update x k t j) = ∑ j, d j (x j) + (d k (x k) + d k t) := by
  rw [Finset.sum_congr rfl fun j _ => apply_update d x k t j,
    Finset.sum_update_of_mem (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun j => d j (x j)) (Finset.mem_univ k),
    Finset.sdiff_singleton_eq_erase, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add, add_comm]

variable [DecidableEq η] {𝓛 : Type*} {d₁ : η ⊕ κ → 𝓛 → ZMod 2} {d₂ : η ⊕ κ' → 𝓛 → ZMod 2}
  {d : κ ⊕ κ' → 𝓛 → ZMod 2} {p₁ : (η ⊕ κ → 𝓛) → ZMod 2} {p₂ : (η ⊕ κ' → 𝓛) → ZMod 2}
  {p : (κ ⊕ κ' → 𝓛) → ZMod 2} {q : (κ → ZMod 2) → (κ' → ZMod 2) → ZMod 2 → ZMod 2}
  {x : η ⊕ κ → 𝓛} {y : η ⊕ κ' → 𝓛} {w : κ ⊕ κ' → 𝓛} (h : IsFormDegree ε ε' r₁ r₂ r q)
  (hd : ∀ k, d₂ (.inl k) = d₁ (.inl k)) (hp₁ : ∀ x, p₁ x = ∑ j, d₁ j (x j))
  (hp₂ : ∀ y, p₂ y = ∑ j, d₂ j (y j)) (hxy : ∀ k, y (.inl k) = x (.inl k))

/-- The sign over the union for the limits `x` and `y` on the halves. -/
def formSign (q : (κ → ZMod 2) → (κ' → ZMod 2) → ZMod 2 → ZMod 2) (d₁ : η ⊕ κ → 𝓛 → ZMod 2)
    (d₂ : η ⊕ κ' → 𝓛 → ZMod 2) (x : η ⊕ κ → 𝓛) (y : η ⊕ κ' → 𝓛) : ℤ :=
  (-1) ^ (q (fun k => d₁ (.inr k) (x (.inr k))) (fun k => d₂ (.inr k) (y (.inr k)))
    (∑ k, d₁ (.inl k) (x (.inl k)))).val

include h hp₁ hp₂ hxy hd

/-- **A limit on the neck** changes. -/
theorem IsFormDegree.mul_joined (k : η) (t : 𝓛) :
    formSign q d₁ d₂ (update x (.inl k) t) (update y (.inl k) t) * formSign q d₁ d₂ x y =
      endSign (Sum.elim (fun _ => 1) ε) (fun k => OrderDual.toDual (r₁ k)) d₁ p₁ x (.inl k) t *
        ((-1) ^ (p₂ (update y (.inl k) t) * (p₁ (update x (.inl k) t) + p₁ x)).val *
          endSign (Sum.elim (fun _ => -1) ε') (fun k => OrderDual.toDual (r₂ k)) d₂ p₂
            (update y (.inl k) t) (.inl k) (y (.inl k))) := by
  have e1 : ∑ j, d₁ (.inl j) (update x (.inl k) t (.inl j)) =
      ∑ j, d₁ (.inl j) (x (.inl j)) + (d₁ (.inl k) (x (.inl k)) + d₁ (.inl k) t) :=
    (congrArg (fun f : η → 𝓛 => ∑ j, d₁ (.inl j) (f j))
      (update_comp_eq_of_injective' x Sum.inl_injective k t)).trans
        (sum_update (fun j => d₁ (.inl j)) (fun j => x (.inl j)) k t)
  have e2 := h.joined (fun j => d₁ (.inl j) (x (.inl j))) (fun j => d₁ (.inr j) (x (.inr j)))
    (fun j => d₂ (.inr j) (y (.inr j))) (d₁ (.inl k) (x (.inl k)) + d₁ (.inl k) t) k
  have e3 : laterSum (Sum.elim (fun _ => -1) ε') r₂ (fun j => d₂ j (update y (.inl k) t j))
      (.inl k) = laterSum (Sum.elim (fun _ => -1) ε') r₂
        (Sum.elim (fun j => d₁ (.inl j) (x (.inl j))) fun j => d₂ (.inr j) (y (.inr j))) (.inl k) :=
    laterSum_congr fun j hj => by
      rw [update_of_ne hj]
      rcases j with j | j
      · rw [hd, hxy]; rfl
      · rfl
  have e4 : laterSum (Sum.elim (fun _ => 1) ε) r₁ (fun j => d₁ j (x j)) (.inl k) =
      laterSum (Sum.elim (fun _ => 1) ε) r₁ (Sum.elim (fun j => d₁ (.inl j) (x (.inl j)))
        fun j => d₁ (.inr j) (x (.inr j))) (.inl k) :=
    laterSum_congr fun j _ => by rcases j with j | j <;> rfl
  have h0 : ¬(-1 : ℝ) = 1 := by norm_num
  have key : ∀ u L L' a b D : ZMod 2, u * (L + L' + (a + b + 1)) = u * (L + (D + a)) +
      ((D + b + u) * (D + a + u + (D + a)) + (u * (L' + 0))) := by decide
  simp only [formSign, endSign_toDual, neg_one_pow_val_mul, e1, e3, e4, hp₁, hp₂, sum_update,
    update_self, hd, hxy, Sum.elim_inl, if_true, if_neg h0, update_of_ne Sum.inr_ne_inl]
  rw [e2, Fintype.sum_sum_type (fun j => d₁ j (x j)), Fintype.sum_sum_type (fun j => d₂ j (y j)),
    add_comm (d₁ (.inl k) t)]
  simp only [hd, hxy]
  exact congrArg (fun a : ZMod 2 => (-1 : ℤ) ^ a.val) (key _ _ _ _ _ _)

variable (hN : ∀ k, d (.inl k) = d₁ (.inr k)) (hN' : ∀ k, d (.inr k) = d₂ (.inr k))
  (hp : ∀ w, p w = ∑ j, d j (w j)) (hxw : ∀ k, w (.inl k) = x (.inr k))
  (hyw : ∀ k, w (.inr k) = y (.inr k))
include hN hN' hp hxw hyw

/-- **A limit of the left half** changes. -/
theorem IsFormDegree.mul_left (k : κ) (t : 𝓛) :
    formSign q d₁ d₂ (update x (.inr k) t) y * formSign q d₁ d₂ x y =
      endSign (Sum.elim ε ε') (fun k => OrderDual.toDual (r k)) d p w (.inl k) t *
        ((-1) ^ ((p₁ (update x (.inr k) t) + p₁ x) * p₂ y).val *
          endSign (Sum.elim (fun _ => 1) ε) (fun k => OrderDual.toDual (r₁ k)) d₁ p₁ x (.inr k)
            t) := by
  have e1 : (fun j => d₁ (.inr j) (update x (.inr k) t (.inr j))) =
      update (fun j => d₁ (.inr j) (x (.inr j))) k (d₁ (.inr k) t) := by
    refine (congrArg (fun f : κ → 𝓛 => fun j => d₁ (.inr j) (f j))
      (update_comp_eq_of_injective' x Sum.inr_injective k t)).trans (funext fun j => ?_)
    exact apply_update (fun j => d₁ (.inr j)) (fun j => x (.inr j)) k t j
  have e2 := h.left (fun j => d₁ (.inl j) (x (.inl j))) (fun j => d₁ (.inr j) (x (.inr j)))
    (fun j => d₂ (.inr j) (y (.inr j))) (d₁ (.inr k) (x (.inr k)) + d₁ (.inr k) t) k
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at e2
  have e3 : laterSum (Sum.elim ε ε') r (fun j => d j (w j)) (.inl k) = laterSum (Sum.elim ε ε') r
      (Sum.elim (fun j => d₁ (.inr j) (x (.inr j))) fun j => d₂ (.inr j) (y (.inr j))) (.inl k) :=
    laterSum_congr fun j _ => by
      rcases j with j | j
      · rw [hN, hxw]; rfl
      · rw [hN', hyw]; rfl
  have e4 : laterSum (Sum.elim (fun _ => 1) ε) r₁ (fun j => d₁ j (x j)) (.inr k) =
      laterSum (Sum.elim (fun _ => 1) ε) r₁ (Sum.elim (fun j => d₁ (.inl j) (x (.inl j)))
        fun j => d₁ (.inr j) (x (.inr j))) (.inr k) :=
    laterSum_congr fun j _ => by rcases j with j | j <;> rfl
  simp only [formSign, endSign_toDual, neg_one_pow_val_mul, e1, e3, e4, hp₁, hp₂, hp, sum_update,
    hN, hxw, Sum.elim_inl, Sum.elim_inr, update_of_ne Sum.inl_ne_inr]
  have key (u L L' a b D : ZMod 2) : u * (L + L' + if ε k = 1 then 0 else D + b) =
      u * (L + if ε k = 1 then a + b else 0) + ((D + a + u + (D + a)) * (D + b) +
        u * (L' + if ε k = 1 then D + a else 0)) := by
    split_ifs <;> revert u L L' a b D <;> decide
  rw [e2, Fintype.sum_sum_type (fun j => d₁ j (x j)), Fintype.sum_sum_type (fun j => d₂ j (y j)),
    Fintype.sum_sum_type (fun j => d j (w j))]
  simp only [hd, hxy, hN, hN', hxw, hyw]
  exact congrArg (fun a : ZMod 2 => (-1 : ℤ) ^ a.val) (key _ _ _ _ _ _)

omit hp₁ in
/-- **A limit of the right half** changes. -/
theorem IsFormDegree.mul_right (k : κ') (t : 𝓛) :
    formSign q d₁ d₂ x (update y (.inr k) t) * formSign q d₁ d₂ x y =
      endSign (Sum.elim ε ε') (fun k => OrderDual.toDual (r k)) d p w (.inr k) t *
        endSign (Sum.elim (fun _ => -1) ε') (fun k => OrderDual.toDual (r₂ k)) d₂ p₂ y (.inr k)
          t := by
  have e1 : (fun j => d₂ (.inr j) (update y (.inr k) t (.inr j))) =
      update (fun j => d₂ (.inr j) (y (.inr j))) k (d₂ (.inr k) t) := by
    refine (congrArg (fun f : κ' → 𝓛 => fun j => d₂ (.inr j) (f j))
      (update_comp_eq_of_injective' y Sum.inr_injective k t)).trans (funext fun j => ?_)
    exact apply_update (fun j => d₂ (.inr j)) (fun j => y (.inr j)) k t j
  have e2 := h.right (fun j => d₁ (.inl j) (x (.inl j))) (fun j => d₁ (.inr j) (x (.inr j)))
    (fun j => d₂ (.inr j) (y (.inr j))) (d₂ (.inr k) (y (.inr k)) + d₂ (.inr k) t) k
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at e2
  have e3 : laterSum (Sum.elim ε ε') r (fun j => d j (w j)) (.inr k) = laterSum (Sum.elim ε ε') r
      (Sum.elim (fun j => d₁ (.inr j) (x (.inr j))) fun j => d₂ (.inr j) (y (.inr j))) (.inr k) :=
    laterSum_congr fun j _ => by
      rcases j with j | j
      · rw [hN, hxw]; rfl
      · rw [hN', hyw]; rfl
  have e4 : laterSum (Sum.elim (fun _ => -1) ε') r₂ (fun j => d₂ j (y j)) (.inr k) =
      laterSum (Sum.elim (fun _ => -1) ε') r₂ (Sum.elim (fun j => d₁ (.inl j) (x (.inl j)))
        fun j => d₂ (.inr j) (y (.inr j))) (.inr k) :=
    laterSum_congr fun j _ => by
      rcases j with j | j
      · rw [hd, hxy]; rfl
      · rfl
  have key (u L L' a b D : ZMod 2) : u * (L + L' + if ε' k = 1 then D + a else 0) =
      u * (L + if ε' k = 1 then a + b else 0) +
        u * (L' + if ε' k = 1 then D + b else 0) := by
    split_ifs <;> revert u L L' a b D <;> decide
  simp only [formSign, endSign_toDual, neg_one_pow_val_mul, e1, e3, e4, hp₂, hp, hN', hyw,
    Sum.elim_inr]
  rw [e2, Fintype.sum_sum_type (fun j => d₂ j (y j)), Fintype.sum_sum_type (fun j => d j (w j))]
  simp only [hd, hxy, hN, hN', hxw, hyw]
  exact congrArg (fun a : ZMod 2 => (-1 : ℤ) ^ a.val) (key _ _ _ _ _ _)

end Signs

end FurtherProofs.Orbifold.LongNeck
