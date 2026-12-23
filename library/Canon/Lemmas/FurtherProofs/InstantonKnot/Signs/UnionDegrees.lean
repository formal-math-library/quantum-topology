/-
The signs of changes of limits over composites and closures.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndDegrees
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionLaw

/-!
# Signs of changes of limits over unions

Some ends of two manifolds are joined.  If a limit on the neck or at another end changes, the signs
over the halves and over the union change by known factors, which belong to the orders of the ends
and to the degrees of the limits.  Their product is the change of one sign of the limits.

For a composite the outgoing ends of the first half are joined to the incoming ends of the second
one, and the sign is that of the order of the halves.  For a closure an incoming and an outgoing end
of the first half are joined to the two ends of the second one.

## Main definition

* `FurtherProofs.InstantonKnot.closureDegree`: the degree of the sign of a closure.

## Main results

* `FurtherProofs.InstantonKnot.endSign_self`: a limit which does not change.
* `FurtherProofs.InstantonKnot.endSign_reorder`: ends in another order.
* `FurtherProofs.InstantonKnot.endSign_composite_joined`,
  `FurtherProofs.InstantonKnot.endSign_composite_left`,
  `FurtherProofs.InstantonKnot.endSign_composite_right`: **the sign of a composite**.
* `FurtherProofs.InstantonKnot.endSign_closure_joined`,
  `FurtherProofs.InstantonKnot.endSign_closure_outer`: **the sign of a closure**.
-/

open Function

noncomputable section

namespace FurtherProofs.InstantonKnot

section Signs

universe u

variable {κ : Type*} {R : Type*} [LinearOrder R] {ε : κ → ℝ} {r : κ → R} {𝓛 : κ → Type u}
  {d : ∀ k, 𝓛 k → ZMod 2}

/-- A limit which does not change. -/
theorem endSign_self (a : (∀ k, 𝓛 k) → ZMod 2) (x : ∀ k, 𝓛 k) (k : κ) :
    endSign ε r d a x k (x k) = 1 := by
  simp [endSign, CharTwo.add_self_eq_zero]

/-- Ends in another order. -/
theorem endSign_reorder {κ' : Type*} {f : κ' → κ} (hf : f.Bijective) {ε' : κ' → ℝ}
    (hε : ∀ k, ε' k = ε (f k)) {r' : κ' → R} (hr : ∀ k, r' k = r (f k)) {𝓛' : κ' → Type u}
    {d' : ∀ k, 𝓛' k → ZMod 2} (hd : ∀ k s t, HEq s t → d' k s = d (f k) t)
    {a' : (∀ k, 𝓛' k) → ZMod 2} {a : (∀ k, 𝓛 k) → ZMod 2} {x : ∀ k, 𝓛' k} {y : ∀ k, 𝓛 k}
    (h : ∀ k, HEq (x k) (y (f k))) (ha : a' x = a y) (k : κ') {s : 𝓛' k} {t : 𝓛 (f k)}
    (hs : HEq s t) : endSign ε' r' d' a' x k s = endSign ε r d a y (f k) t := by
  have h1 : ∑ᶠ (j) (_ : ε' j = ε' k ∧ r' j < r' k), d' j (x j) =
      ∑ᶠ (j) (_ : ε j = ε (f k) ∧ r j < r (f k)), d j (y j) := by
    rw [← finsum_comp_equiv (Equiv.ofBijective f hf)]
    refine finsum_congr fun j => finsum_congr_Prop (by rw [hε, hε, hr, hr]; rfl) fun _ => ?_
    exact hd j _ _ (h j)
  rw [endSign, endSign, h1, hd k _ _ (h k), hd k _ _ hs, hε, ha]

variable [Fintype κ]

/-- The sum of the degrees `v` at the ends that lie on the side of `k` and stand before it in the
order `r`. -/
private def earlierSum (ε : κ → ℝ) (r : κ → R) (v : κ → ZMod 2) (k : κ) : ZMod 2 :=
  ∑ j, if ε j = ε k ∧ r j < r k then v j else 0

private theorem earlierSum_eq_zero {k : κ} (h : ∀ j, ε j = ε k → r k ≤ r j) (v : κ → ZMod 2) :
    earlierSum ε r v k = 0 :=
  Finset.sum_eq_zero fun j _ => if_neg fun h' => (h j h'.1).not_gt h'.2

private theorem pow_mul_pow (a b : ZMod 2) :
    (-1 : ℤ) ^ a.val * (-1) ^ b.val = (-1) ^ (a + b).val := by
  revert a b
  decide

private theorem endSign_eq (a : (∀ k, 𝓛 k) → ZMod 2) (x : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) :
    endSign ε r d a x k t = (-1) ^ ((d k (x k) + d k t) *
      ((if ε k = 1 then a x else 0) + earlierSum ε r (fun j => d j (x j)) k)).val := by
  have h1 : ∑ᶠ (j) (_ : ε j = ε k ∧ r j < r k), d j (x j) =
      earlierSum ε r (fun j => d j (x j)) k := by
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun j _ => finsum_eq_if
  rw [endSign, h1]
  split_ifs
  · rw [pow_mul_pow, mul_add]
  · rw [one_mul, zero_add]

variable [DecidableEq κ]

private theorem sum_update (x : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) :
    ∑ j, d j (update x k t j) = ∑ j, d j (x j) + (d k (x k) + d k t) := by
  have h1 : (fun j => d j (update x k t j)) = update (fun j => d j (x j)) k (d k t) :=
    funext fun j => apply_update (fun j => d j) x k t j
  rw [h1, Finset.sum_update_of_mem (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]
  linear_combination -CharTwo.add_self_eq_zero (d k (x k))

private theorem earlierSum_update (x : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) :
    earlierSum ε r (fun j => d j (update x k t j)) k = earlierSum ε r (fun j => d j (x j)) k :=
  Finset.sum_congr rfl fun j _ => by
    dsimp only
    by_cases h : j = k
    · subst h
      simp
    · rw [update_of_ne h]

/-- The sign of another change of the same limit. -/
private theorem endSign_update (a : (∀ k, 𝓛 k) → ZMod 2) (x : ∀ k, 𝓛 k) (k : κ) (s t : 𝓛 k) :
    endSign ε r d a (update x k s) k t = (-1) ^ ((d k s + d k t) *
      ((if ε k = 1 then a (update x k s) else 0) +
        earlierSum ε r (fun j => d j (x j)) k)).val := by
  rw [endSign_eq, update_self, earlierSum_update]

end Signs

private theorem eq_add_of_add_eq {a b c : ZMod 2} (h : a + b = c) : a = b + c := by
  revert a b c
  decide

variable {𝒮 : Type*} {𝓛 : 𝒮 → Type*} {η κ κ' : Type*} [DecidableEq η] [DecidableEq κ]
  [DecidableEq κ'] [Fintype η] [Fintype κ] [Fintype κ'] {R : Type*} [LinearOrder R]

section Composite

variable {K : η → 𝒮} {N : κ → 𝒮} {N' : κ' → 𝒮} {r₁ : η ⊕ κ → R} {r₂ : η ⊕ κ' → R}
  {r : κ ⊕ κ' → R} {d₁ : ∀ k, 𝓛 (Sum.elim K N k) → ZMod 2}
  {d₂ : ∀ k, 𝓛 (Sum.elim K N' k) → ZMod 2} {d : ∀ k, 𝓛 (Sum.elim N N' k) → ZMod 2}
  {a₁ : (∀ k, 𝓛 (Sum.elim K N k)) → ZMod 2} {a₂ : (∀ k, 𝓛 (Sum.elim K N' k)) → ZMod 2}
  {a : (∀ k, 𝓛 (Sum.elim N N' k)) → ZMod 2} {x : ∀ k, 𝓛 (Sum.elim K N k)}
  {y : ∀ k, 𝓛 (Sum.elim K N' k)} {w : ∀ k, 𝓛 (Sum.elim N N' k)} (h : AreJoinedLimits x y w)

omit [DecidableEq η] [DecidableEq κ] in
private theorem earlierSum_inl {s s' : ℝ} (hs : s' ≠ s) (v : η ⊕ κ → ZMod 2) (k : η) :
    earlierSum (Sum.elim (fun _ => s) fun _ => s') r₁ v (.inl k) =
      ∑ j, if r₁ (.inl j) < r₁ (.inl k) then v (.inl j) else 0 := by
  rw [earlierSum, Fintype.sum_sum_type]
  simp [hs]

omit [DecidableEq η] [DecidableEq κ] in
private theorem earlierSum_inr {s s' : ℝ} (hs : s ≠ s') (v : η ⊕ κ → ZMod 2) (k : κ) :
    earlierSum (Sum.elim (fun _ => s) fun _ => s') r₁ v (.inr k) =
      ∑ j, if r₁ (.inr j) < r₁ (.inr k) then v (.inr j) else 0 := by
  rw [earlierSum, Fintype.sum_sum_type]
  simp [hs]

include h

/-- A limit on the neck of a composite changes. -/
theorem endSign_composite_joined
    (hη : ∀ j k, r₁ (.inl j) < r₁ (.inl k) ↔ r₂ (.inl j) < r₂ (.inl k))
    (hd₀ : ∀ k s, d₂ (.inl k) s = d₁ (.inl k) s) (k : η) (t : 𝓛 (K k))
    (h₁ : a₁ (update x (.inl k) t) + a₁ x = d₁ (.inl k) (x (.inl k)) + d₁ (.inl k) t)
    (h₂ : a₂ (update y (.inl k) t) + a₂ y = d₂ (.inl k) (y (.inl k)) + d₂ (.inl k) t) :
    (-1 : ℤ) ^ (a₁ (update x (.inl k) t) * a₂ (update y (.inl k) t)).val *
        (-1) ^ (a₁ x * a₂ y).val =
      endSign (Sum.elim (fun _ => 1) fun _ => -1) r₁ d₁ a₁ x (.inl k) t *
        ((-1) ^ (a₂ (update y (.inl k) t) * (a₁ (update x (.inl k) t) + a₁ x)).val *
          endSign (Sum.elim (fun _ => -1) fun _ => 1) r₂ d₂ a₂ (update y (.inl k) t) (.inl k)
            (y (.inl k))) := by
  have h1 : (-1 : ℝ) ≠ 1 := by norm_num
  have h2 (j) : d₂ (.inl j) (y (.inl j)) = d₁ (.inl j) (x (.inl j)) :=
    (congrArg (d₂ (.inl j)) (h.joined j)).trans (hd₀ j _)
  have h3 : d₂ (.inl k) t = d₁ (.inl k) t := hd₀ k t
  have h4 := endSign_eq (ε := Sum.elim (fun _ : η => 1) fun _ : κ => -1) (r := r₁) (d := d₁)
    a₁ x (.inl k) t
  have h5 := endSign_update (ε := Sum.elim (fun _ : η => -1) fun _ : κ' => 1) (r := r₂) (d := d₂)
    a₂ y (.inl k) t (y (.inl k))
  rw [earlierSum_inl h1.symm, Sum.elim_inl, if_neg h1, h2, h3, zero_add,
    add_comm (d₁ (.inl k) t)] at h5
  rw [earlierSum_inl h1, Sum.elim_inl, if_pos rfl] at h4
  simp only [h2, ← hη] at h5
  rw [h2, h3] at h₂
  have key (a b u E p q : ZMod 2) (hp : p + a = u) (hq : q + b = u) :
      (-1 : ℤ) ^ (p * q).val * (-1) ^ (a * b).val =
        (-1) ^ (u * (a + E)).val * ((-1) ^ (q * (p + a)).val * (-1) ^ (u * E).val) := by
    revert a b u E p q
    decide
  exact (key _ _ _ _ _ _ h₁ h₂).trans (congrArg₂ (· * ·) h4.symm (congrArg₂ (· * ·) rfl h5.symm))

omit [DecidableEq κ'] in
/-- A limit at an outer end of the first half of a composite changes. -/
theorem endSign_composite_left (hκ : ∀ j k, r (.inl j) < r (.inl k) ↔ r₁ (.inr j) < r₁ (.inr k))
    (hd₁ : ∀ k s, d (.inl k) s = d₁ (.inr k) s) (k : κ) (t : 𝓛 (N k)) :
    (-1 : ℤ) ^ (a₁ (update x (.inr k) t) * a₂ y).val * (-1) ^ (a₁ x * a₂ y).val =
      endSign (Sum.elim (fun _ => -1) fun _ => 1) r d a w (.inl k) t *
        ((-1) ^ ((a₁ (update x (.inr k) t) + a₁ x) * a₂ y).val *
          endSign (Sum.elim (fun _ => 1) fun _ => -1) r₁ d₁ a₁ x (.inr k) t) := by
  have h1 : (-1 : ℝ) ≠ 1 := by norm_num
  have h2 (j) : d (.inl j) (w (.inl j)) = d₁ (.inr j) (x (.inr j)) :=
    (congrArg (d (.inl j)) (h.left j)).trans (hd₁ j _)
  have h3 : d (.inl k) t = d₁ (.inr k) t := hd₁ k t
  have h4 := endSign_eq (ε := Sum.elim (fun _ : η => 1) fun _ : κ => -1) (r := r₁) (d := d₁)
    a₁ x (.inr k) t
  have h5 := endSign_eq (ε := Sum.elim (fun _ : κ => -1) fun _ : κ' => 1) (r := r) (d := d)
    a w (.inl k) t
  rw [earlierSum_inl h1.symm, Sum.elim_inl, if_neg h1, h2, h3, zero_add] at h5
  rw [earlierSum_inr h1.symm, Sum.elim_inr, if_neg h1, zero_add] at h4
  simp only [h2, hκ] at h5
  have key (a b u E p : ZMod 2) : (-1 : ℤ) ^ (p * b).val * (-1) ^ (a * b).val =
      (-1) ^ (u * E).val * ((-1) ^ ((p + a) * b).val * (-1) ^ (u * E).val) := by
    revert a b u E p
    decide
  exact (key _ _ _ _ _).trans (congrArg₂ (· * ·) h5.symm (congrArg₂ (· * ·) rfl h4.symm))

omit [DecidableEq κ] in
/-- A limit at an outer end of the second half of a composite changes. -/
theorem endSign_composite_right (hκ' : ∀ j k, r (.inr j) < r (.inr k) ↔ r₂ (.inr j) < r₂ (.inr k))
    (hd₂ : ∀ k s, d (.inr k) s = d₂ (.inr k) s) (ha : a w = a₁ x + a₂ y) (k : κ') (t : 𝓛 (N' k))
    (h₂ : a₂ (update y (.inr k) t) + a₂ y = d₂ (.inr k) (y (.inr k)) + d₂ (.inr k) t) :
    (-1 : ℤ) ^ (a₁ x * a₂ (update y (.inr k) t)).val * (-1) ^ (a₁ x * a₂ y).val =
      endSign (Sum.elim (fun _ => -1) fun _ => 1) r d a w (.inr k) t *
        endSign (Sum.elim (fun _ => -1) fun _ => 1) r₂ d₂ a₂ y (.inr k) t := by
  have h1 : (-1 : ℝ) ≠ 1 := by norm_num
  have h2 (j) : d (.inr j) (w (.inr j)) = d₂ (.inr j) (y (.inr j)) :=
    (congrArg (d (.inr j)) (h.right j)).trans (hd₂ j _)
  have h3 : d (.inr k) t = d₂ (.inr k) t := hd₂ k t
  have h4 := endSign_eq (ε := Sum.elim (fun _ : η => -1) fun _ : κ' => 1) (r := r₂) (d := d₂)
    a₂ y (.inr k) t
  have h5 := endSign_eq (ε := Sum.elim (fun _ : κ => -1) fun _ : κ' => 1) (r := r) (d := d)
    a w (.inr k) t
  rw [earlierSum_inr h1, Sum.elim_inr, if_pos rfl, h2, h3, ha] at h5
  rw [earlierSum_inr h1, Sum.elim_inr, if_pos rfl] at h4
  simp only [h2, hκ'] at h5
  have key (a b u E p : ZMod 2) (hp : p + b = u) : (-1 : ℤ) ^ (a * p).val * (-1) ^ (a * b).val =
      (-1) ^ (u * (a + b + E)).val * (-1) ^ (u * (b + E)).val := by
    revert a b u E p
    decide
  exact (key _ _ _ _ _ h₂).trans (congrArg₂ (· * ·) h5.symm h4.symm)

end Composite

section Closure

variable {K : Bool → 𝒮} {N : κ → 𝒮} {N' : κ' → 𝒮} {ε : κ → ℝ} {ε' : κ' → ℝ} {r₁ : Bool ⊕ κ → R}
  {r₂ : Bool ⊕ κ' → R} {r : κ ⊕ κ' → R} {d₁ : ∀ k, 𝓛 (Sum.elim K N k) → ZMod 2}
  {d₂ : ∀ k, 𝓛 (Sum.elim K N' k) → ZMod 2} {d : ∀ k, 𝓛 (Sum.elim N N' k) → ZMod 2}
  {a₁ : (∀ k, 𝓛 (Sum.elim K N k)) → ZMod 2} {a₂ : (∀ k, 𝓛 (Sum.elim K N' k)) → ZMod 2}
  {a : (∀ k, 𝓛 (Sum.elim N N' k)) → ZMod 2} {x : ∀ k, 𝓛 (Sum.elim K N k)}
  {y : ∀ k, 𝓛 (Sum.elim K N' k)} {w : ∀ k, 𝓛 (Sum.elim N N' k)} (h : AreJoinedLimits x y w)

/-- The degree of the sign of a closure, for the parities `a` and `b` over the halves and the limits
`x` of the first half. -/
def closureDegree (ε : κ → ℝ) (d₁ : ∀ k, 𝓛 (Sum.elim K N k) → ZMod 2) (a b : ZMod 2)
    (x : ∀ k, 𝓛 (Sum.elim K N k)) : ZMod 2 :=
  d₁ (.inl true) (x (.inl true)) * (a + b + 1) +
    (b + d₁ (.inl true) (x (.inl true)) + d₁ (.inl false) (x (.inl false))) *
      ∑ k, if ε k = 1 then 0 else d₁ (.inr k) (x (.inr k))

omit [Fintype κ'] [DecidableEq κ'] in
/-- The degrees of the incoming ends, if one limit changes. -/
private theorem sum_incoming (ε : κ → ℝ) (x : ∀ k, 𝓛 (Sum.elim K N k)) (k : κ)
    (t : 𝓛 (Sum.elim K N (.inr k))) :
    (∑ j, if ε j = 1 then 0 else d₁ (.inr j) (update x (.inr k) t (.inr j))) =
      (∑ j, if ε j = 1 then 0 else d₁ (.inr j) (x (.inr j))) +
        if ε k = 1 then 0 else d₁ (.inr k) (x (.inr k)) + d₁ (.inr k) t := by
  have h := sum_update (d := fun k s => if ε k = 1 then 0 else d₁ (.inr k) s)
    (fun k => x (.inr k)) k t
  rw [← update_comp_eq_of_injective' x Sum.inr_injective k t] at h
  refine h.trans (congrArg _ ?_)
  split_ifs
  · exact add_zero 0
  · rfl

omit [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] in
/-- The degree at limits of even index whose joined limits have the same degree. -/
theorem closureDegree_zero (h : d₁ (.inl false) (x (.inl false)) = d₁ (.inl true) (x (.inl true))) :
    closureDegree ε d₁ 0 0 x = d₁ (.inl true) (x (.inl true)) := by
  rw [closureDegree, h, zero_add, zero_add, zero_add, CharTwo.add_self_eq_zero, zero_mul, mul_one,
    add_zero]

variable [IsEmpty κ'] (hη : ∀ b k, r₁ (.inl b) < r₁ (.inr k))
include h hη

/-- A limit on the neck of a closure changes. -/
theorem endSign_closure_joined (hd₀ : ∀ k s, d₂ (.inl k) s = d₁ (.inl k) s) (b : Bool)
    (t : 𝓛 (Sum.elim K N (.inl b)))
    (h₁ : a₁ (update x (.inl b) t) + a₁ x = d₁ (.inl b) (x (.inl b)) + d₁ (.inl b) t)
    (h₂ : a₂ (update y (.inl b) t) + a₂ y = d₂ (.inl b) (y (.inl b)) + d₂ (.inl b) t) :
    (-1 : ℤ) ^ (closureDegree ε d₁ (a₁ (update x (.inl b) t)) (a₂ (update y (.inl b) t))
        (update x (.inl b) t)).val * (-1) ^ (closureDegree ε d₁ (a₁ x) (a₂ y) x).val =
      endSign (Sum.elim (fun b => bif b then 1 else -1) ε) r₁ d₁ a₁ x (.inl b) t *
        ((-1) ^ (a₂ (update y (.inl b) t) * (a₁ (update x (.inl b) t) + a₁ x)).val *
          endSign (Sum.elim (fun b => bif b then -1 else 1) ε') r₂ d₂ a₂ (update y (.inl b) t)
            (.inl b) (y (.inl b))) := by
  have h2 (j) : d₂ (.inl j) (y (.inl j)) = d₁ (.inl j) (x (.inl j)) :=
    (congrArg (d₂ (.inl j)) (h.joined j)).trans (hd₀ j _)
  have h3 : d₂ (.inl b) t = d₁ (.inl b) t := hd₀ b t
  have h4 := endSign_eq (ε := Sum.elim (fun b => bif b then 1 else -1) ε) (r := r₁) (d := d₁)
    a₁ x (.inl b) t
  have h5 := endSign_update (ε := Sum.elim (fun b => bif b then -1 else 1) ε') (r := r₂) (d := d₂)
    a₂ y (.inl b) t (y (.inl b))
  have h8 (k) : update x (.inl b) t (.inr k) = x (.inr k) := update_of_ne Sum.inr_ne_inl _ _
  have key (a b u p q v w v' w' i : ZMod 2) (β : Bool) (hp : p + a = u) (hq : q + b = u)
      (hv : v' = v + bif β then u else 0) (hw : w' = w + bif β then 0 else u) :
      (-1 : ℤ) ^ (v' * (p + q + 1) + (q + v' + w') * i).val *
        (-1) ^ (v * (a + b + 1) + (b + v + w) * i).val = (-1) ^ (u * bif β then a else 0).val *
          ((-1) ^ (q * (p + a)).val * (-1) ^ (u * bif β then 0 else q).val) := by
    obtain rfl := eq_add_of_add_eq hp
    obtain rfl := eq_add_of_add_eq hq
    subst hv hw
    revert a b u v w i β
    decide
  rw [earlierSum_eq_zero, Sum.elim_inl, add_zero] at h4 h5
  · rw [h2, h3, add_comm (d₁ (.inl b) t)] at h5
    rw [h2, h3] at h₂
    simp only [closureDegree, h8]
    refine (key _ _ _ _ _ _ _ _ _ _ b h₁ h₂ ?_ ?_).trans
        (congrArg₂ (· * ·) (.trans ?_ h4.symm) (congrArg₂ (· * ·) rfl (.trans ?_ h5.symm)))
    · cases b
      · rw [update_of_ne (by simp), cond_false, add_zero]
      · rw [update_self, cond_true, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · cases b
      · rw [update_self, cond_false, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      · rw [update_of_ne (by simp), cond_true, add_zero]
    · cases b <;> norm_num
    · cases b <;> norm_num
  · rintro (j | k) hj
    · revert hj
      cases b <;> cases j <;> norm_num
    · exact isEmptyElim k
  · rintro (j | k) hj
    · revert hj
      cases b <;> cases j <;> norm_num
    · exact (hη b k).le

omit [DecidableEq κ'] in
/-- A limit at an outer end of a closure changes. -/
theorem endSign_closure_outer (hε : ∀ k, ε k * ε k = 1)
    (hκ : ∀ j k, r (.inl j) < r (.inl k) ↔ r₁ (.inr j) < r₁ (.inr k))
    (hd₁ : ∀ k s, d (.inl k) s = d₁ (.inr k) s) (ha : a w = a₁ x + a₂ y) (k : κ)
    (t : 𝓛 (Sum.elim K N (.inr k)))
    (h₁ : a₁ (update x (.inr k) t) + a₁ x = d₁ (.inr k) (x (.inr k)) + d₁ (.inr k) t) :
    (-1 : ℤ) ^ (closureDegree ε d₁ (a₁ (update x (.inr k) t)) (a₂ y) (update x (.inr k) t)).val *
        (-1) ^ (closureDegree ε d₁ (a₁ x) (a₂ y) x).val =
      endSign (Sum.elim ε ε') r d a w (.inl k) t *
        ((-1) ^ ((a₁ (update x (.inr k) t) + a₁ x) * a₂ y).val *
          endSign (Sum.elim (fun b => bif b then 1 else -1) ε) r₁ d₁ a₁ x (.inr k) t) := by
  have h1 : (-1 : ℝ) ≠ 1 := by norm_num
  have h2 (j) : d (.inl j) (w (.inl j)) = d₁ (.inr j) (x (.inr j)) :=
    (congrArg (d (.inl j)) (h.left j)).trans (hd₁ j _)
  have h3 : d (.inl k) t = d₁ (.inr k) t := hd₁ k t
  have h4 := endSign_eq (ε := Sum.elim (fun b => bif b then 1 else -1) ε) (r := r₁) (d := d₁)
    a₁ x (.inr k) t
  have h5 := endSign_eq (ε := Sum.elim ε ε') (r := r) (d := d) a w (.inl k) t
  have h8 := sum_incoming (d₁ := d₁) ε x k t
  have h9 (b) : update x (.inr k) t (.inl b) = x (.inl b) := update_of_ne Sum.inl_ne_inr _ _
  have h10 : earlierSum (Sum.elim (fun b => bif b then 1 else -1) ε) r₁ (fun j => d₁ j (x j))
      (.inr k) = (if ε k = 1 then d₁ (.inl true) (x (.inl true)) else
        d₁ (.inl false) (x (.inl false))) + earlierSum (Sum.elim ε ε') r (fun j => d j (w j))
          (.inl k) := by
    rw [earlierSum, earlierSum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool,
      Fintype.sum_empty fun j : κ' => _, add_zero]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ =>
      (if_congr (and_congr_right' (hκ j k)) (h2 j) rfl).symm)
    rcases mul_self_eq_one_iff.1 (hε k) with hk | hk <;> simp [hk, hη, h1, h1.symm]
  have key (a b u i p v v' s : ZMod 2) (P : Prop) [Decidable P] (hp : p + a = u) :
      (-1 : ℤ) ^ (v * (p + b + 1) + (b + v + v') * (i + if P then 0 else u)).val *
        (-1) ^ (v * (a + b + 1) + (b + v + v') * i).val =
      (-1) ^ (u * ((if P then a + b else 0) + s)).val * ((-1) ^ ((p + a) * b).val *
        (-1) ^ (u * ((if P then a else 0) + ((if P then v else v') + s))).val) := by
    obtain rfl := eq_add_of_add_eq hp
    clear hp
    split_ifs <;> revert a b u i v v' s <;> decide
  rw [Sum.elim_inl, h2, h3, ha] at h5
  rw [Sum.elim_inr, h10] at h4
  rw [closureDegree, closureDegree, h8, h9, h9]
  exact (key _ _ _ _ _ _ _ _ _ h₁).trans (congrArg₂ (· * ·) h5.symm
    (congrArg₂ (· * ·) rfl h4.symm))

end Closure

end FurtherProofs.InstantonKnot
