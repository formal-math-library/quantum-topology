import Canon.Lemmas.FurtherTheorems.KnotsQuivers.LineClosure
import Canon.Lemmas.FurtherTheorems.KnotsQuivers.PairFamily
import Canon.Lemmas.FurtherTheorems.KnotsQuivers.PhaseMonomials

/-!
# The coordinates of rational tangles in quiver form
-/

open Finset MelvinMorton QuiverSeries QuiverSeries.RibbonSkein

namespace FurtherTheorems.KnotsQuivers

variable {K : Type*} [Field K]

/-- Coordinates divided by `(q²; q²)_k² (q²; q²)_l`. -/
noncomputable def plusFamily (q : K) (f : ℕ → ℕ → K) (g : Fin 2 → ℕ) : K :=
  f (g 0) (g 1) / (qPochhammerSelf (q ^ 2) (g 0) ^ 2 * qPochhammerSelf (q ^ 2) (g 1))

/-- Coordinates divided by `(q²; q²)_k (q²; q²)_l²`. -/
noncomputable def minusFamily (q : K) (f : ℕ → ℕ → K) (g : Fin 2 → ℕ) : K :=
  f (g 0) (g 1) / (qPochhammerSelf (q ^ 2) (g 0) * qPochhammerSelf (q ^ 2) (g 1) ^ 2)

variable {q b : K} (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (hb : b ≠ 0) {f : ℕ → ℕ → K}
  {c : ZMod 4}

/-- Gaussian binomial coefficients as quotients. -/
theorem gaussBinom_eq_div (hq : ∀ n, 0 < n → q ^ n ≠ 1) (u s : ℕ) :
    gaussBinom (q ^ 2) (u + s) u = qPochhammerSelf (q ^ 2) (u + s) /
      (qPochhammerSelf (q ^ 2) u * qPochhammerSelf (q ^ 2) s) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  exact eq_div_of_mul_eq (mul_ne_zero (qPochhammerSelf_ne_zero hp u) (qPochhammerSelf_ne_zero hp s))
    (gaussBinom_mul_qPochhammerSelf (q ^ 2) u s)

/-- A quotient of values of `(q²; q²)_n` as a q-Pochhammer symbol. -/
theorem qPochhammer_eq_div (hq : ∀ n, 0 < n → q ^ n ≠ 1) (m n : ℕ) :
    Ring.qPochhammer ((q ^ 2) ^ (m + 1)) (q ^ 2) n =
      qPochhammerSelf (q ^ 2) (m + n) / qPochhammerSelf (q ^ 2) m := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  rw [qPochhammerSelf_add, mul_div_cancel_left₀ _ (qPochhammerSelf_ne_zero hp m)]

/-- A coefficient of `(x; q²)_n`. -/
theorem neg_one_pow_mul_choose_eq (hq0 : q ≠ 0) (u : ℕ) :
    (-1) ^ u * (q ^ 2) ^ u.choose 2 = ((-q) ^ u)⁻¹ * q ^ u ^ 2 := by
  rw [← neg_one_pow_mul_choose, inv_mul_eq_div,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (neg_ne_zero.2 hq0))]

include hq hq0 hb

/-- The change of basis from ladders to webs keeps quiver form. -/
theorem isPhaseFamily_ladderOp (hf : IsPhaseFamily q b ![c - 1, c] (plusFamily q f)) :
    IsPhaseFamily q b ![c - 1, c] (plusFamily q (ladderOp q f)) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  have hμ := (((isPhaseMonomial_sq (q := q) (b := b) (1 : Fin 3)).mul hq0 hb
    (isPhaseMonomial_twoMul 0 1).fun_inv).mul hq0 hb (isPhaseMonomial_twoMul 0 2).fun_inv).congr
      (ψ := ![0, 1, 0]) (by decide)
  have h := (((IsPhaseFamily.split_three (F := fun k l => f k l / (qPochhammerSelf (q ^ 2) k ^ 2 *
    qPochhammerSelf (q ^ 2) l)) hq hq0 hb hf).monomial_mul hq0 hb hμ).mul_quotient hq hq0 hb
    (s := 1) (t := 0) (by decide)).congr (ψ := ![c - 1, c, c]) (by simp)
  convert h.merge_three using 1
  funext g
  rw [plusFamily, ladderOp, mul_sum, sum_div]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨s, hs⟩ : ∃ s, g 1 = u + s := ⟨g 1 - u, by have := mem_range.1 hu; omega⟩
  rw [hs, Nat.add_sub_cancel_left, gaussBinom_eq_div hq]
  simp only [Matrix.cons_val]
  have := hne u; have := hne s; have := hne (g 0); have := hne (g 0 + u); have := hne (u + s)
  field_simp
  ring

/-- A double crossing in the basis of ladders keeps quiver form. -/
theorem isPhaseFamily_turnOp (hf : IsPhaseFamily q b ![c - 2, c] (plusFamily q f)) :
    IsPhaseFamily q b ![c - 1, c] (plusFamily q (turnOp q f)) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  have hμ := (((((isPhaseMonomial_sq (q := q) (b := b) (0 : Fin 3)).mul hq0 hb
    (isPhaseMonomial_twoMul 0 1)).mul hq0 hb (isPhaseMonomial_twoMul 0 2)).mul hq0 hb
      (isPhaseMonomial_neg 1).fun_inv).mul hq0 hb (isPhaseMonomial_sq 1)).congr
      (ψ := ![1, 2, 0]) (by decide)
  have h := (((IsPhaseFamily.split_three (F := fun k l => f k l / (qPochhammerSelf (q ^ 2) k ^ 2 *
    qPochhammerSelf (q ^ 2) l)) hq hq0 hb hf).monomial_mul hq0 hb hμ).mul_quotient hq hq0 hb
    (s := 1) (t := 0) (by decide)).congr (ψ := ![c - 1, c, c]) (by simp; ring)
  convert h.merge_three using 1
  funext g
  have h1 : Ring.qPochhammer (Polynomial.X : Polynomial K) (Polynomial.C (q ^ 2)) (g 1) =
      Ring.qPochhammer (Polynomial.C 1 * Polynomial.X) (Polynomial.C (q ^ 2)) (g 1) := by simp
  rw [plusFamily, turnOp, h1, lineEval_X_pow_mul_qPochhammer, mul_sum, sum_div]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨s, hs⟩ : ∃ s, g 1 = u + s := ⟨g 1 - u, by have := mem_range.1 hu; omega⟩
  rw [hs, Nat.add_sub_cancel_left, Nat.add_sub_add_left, Nat.add_sub_cancel_left,
    gaussBinom_eq_div hq, one_pow, mul_one, neg_one_pow_mul_choose_eq hq0]
  simp only [Matrix.cons_val]
  have := hne u; have := hne s; have := hne (g 0); have := hne (g 0 + u); have := hne (u + s)
  field_simp
  ring

/-- Two crossings in the basis of ladders keep quiver form. -/
theorem isPhaseFamily_crossOp_crossOp (hf : IsPhaseFamily q b ![c - 1, c] (plusFamily q f)) :
    IsPhaseFamily q b ![c + 1, c + 2] (plusFamily q (crossOp q (crossOp q f))) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  have hμ := ((((isPhaseMonomial_neg (q := q) (b := b) (0 : Fin 3)).fun_inv.mul hq0 hb
    (isPhaseMonomial_neg 0).fun_inv).mul hq0 hb (isPhaseMonomial_neg 1).fun_inv).mul hq0 hb
      (isPhaseMonomial_twoMul 2 2)).congr (ψ := ![2, 1, 2]) (by decide)
  have h := ((IsPhaseFamily.split_three (F := fun k l => f l k / (qPochhammerSelf (q ^ 2) l ^ 2 *
    qPochhammerSelf (q ^ 2) k)) hq hq0 hb hf.swap_pair).monomial_mul hq0 hb hμ).congr
      (ψ := ![c + 2, c + 1, c + 1]) (by simp; ring)
  convert h.merge_three.swap_pair using 1
  funext g
  rw [plusFamily, crossOp_crossOp hq0, ← sum_range_reflect, mul_sum, sum_div]
  refine sum_congr rfl fun w hw => ?_
  simp only [Matrix.cons_val] at hw ⊢
  obtain ⟨u, hu⟩ : ∃ u, g 0 = u + w := ⟨g 0 - w, by have := mem_range.1 hw; omega⟩
  rw [hu, show u + w + 1 - 1 - w = u by omega, show u + w - u = w by omega,
    show u + w + g 1 - u = g 1 + w by omega, show u + w - w = u by omega, gaussBinom_eq_div hq,
    qPochhammer_eq_div hq]
  have := hne u; have := hne w; have := hne (g 1); have := hne (g 1 + w); have := hne (u + w)
  have := neg_ne_zero.2 hq0
  field_simp
  ring

/-- A crossing of ladders in the basis of webs is in the other quiver form. -/
theorem isPhaseFamily_ladderOp_crossOp (hf : IsPhaseFamily q b ![c - 1, c] (plusFamily q f)) :
    IsPhaseFamily q b ![c, c + 1] (minusFamily q (ladderOp q (crossOp q f))) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  have hμ := (((((isPhaseMonomial_neg (q := q) (b := b) (3 : Fin 4)).fun_inv.mul hq0 hb
    (isPhaseMonomial_sq 0)).mul hq0 hb (isPhaseMonomial_twoMul 1 1)).mul hq0 hb
      (isPhaseMonomial_twoMul 0 3).fun_inv).mul hq0 hb (isPhaseMonomial_twoMul 2 3).fun_inv).congr
        (ψ := ![1, 2, 0, 1]) (by decide)
  have h := (((IsPhaseFamily.split_four (F := fun k l => f k l / (qPochhammerSelf (q ^ 2) k ^ 2 *
    qPochhammerSelf (q ^ 2) l)) hq hq0 hb hf).monomial_mul hq0 hb hμ).mul_quotient hq hq0 hb
      (s := 0) (t := 1) (by decide)).congr (ψ := ![c, c + 1, c, c + 1]) (by simp; ring)
  convert h.merge_four using 1
  funext g
  rw [minusFamily, ladderOp_crossOp hq0, mul_sum, sum_div]
  refine sum_congr rfl fun m hm => ?_
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  simp only [Matrix.cons_val] at hm hi ⊢
  obtain ⟨r, hr⟩ : ∃ r, g 0 = m + r := ⟨g 0 - m, by have := mem_range.1 hm; omega⟩
  obtain ⟨s, hs⟩ : ∃ s, g 1 = i + s := ⟨g 1 - i, by have := mem_range.1 hi; omega⟩
  rw [hr, hs, show m + r + (i + s) - (m + i) = r + s by omega, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left, gaussBinom_eq_div hq, gaussBinom_eq_div hq, qPochhammer_eq_div hq,
    add_comm i m]
  have := hne m; have := hne r; have := hne i; have := hne s; have := hne (m + i)
  have := hne (m + r); have := hne (i + s); have := hne (r + s)
  have := neg_ne_zero.2 hq0
  field_simp
  ring

/-- A double crossing and a crossing in the basis of ladders, from the other quiver form. -/
theorem isPhaseFamily_crossOp_turnOp (hf : IsPhaseFamily q b ![c - 2, c] (minusFamily q f)) :
    IsPhaseFamily q b ![c, c + 1] (plusFamily q (crossOp q (turnOp q f))) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  have hμ := ((((((((isPhaseMonomial_neg (q := q) (b := b) (1 : Fin 4)).fun_inv.mul hq0 hb
    (isPhaseMonomial_neg 3).fun_inv).mul hq0 hb (isPhaseMonomial_neg 1).fun_inv).mul hq0 hb
      (isPhaseMonomial_sq 1)).mul hq0 hb (isPhaseMonomial_neg 0).fun_inv).mul hq0 hb
        (isPhaseMonomial_sq 0)).mul hq0 hb (isPhaseMonomial_twoMul 0 1)).mul hq0 hb
          (isPhaseMonomial_twoMul 0 3)).congr (ψ := ![2, 3, 0, 1]) (by decide)
  have h := (((IsPhaseFamily.split_four (F := fun k l => f k l / (qPochhammerSelf (q ^ 2) k *
    qPochhammerSelf (q ^ 2) l ^ 2)) hq hq0 hb hf).monomial_mul hq0 hb hμ).mul_quotient hq hq0 hb
      (s := 3) (t := 2) (by decide)).congr (ψ := ![c, c + 1, c, c + 1]) (by simp; ring)
  convert h.merge_four using 1
  funext g
  rw [plusFamily, crossOp_turnOp, sum_comm, mul_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun v hv => ?_
  simp only [Matrix.cons_val] at hv hi ⊢
  obtain ⟨r, hr⟩ : ∃ r, g 0 = i + r := ⟨g 0 - i, by have := mem_range.1 hi; omega⟩
  obtain ⟨s, hs⟩ : ∃ s, g 1 = v + s := ⟨g 1 - v, by have := mem_range.1 hv; omega⟩
  rw [hr, hs, show i + r + (v + s) - (v + i) = r + s by omega, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left, gaussBinom_eq_div hq, gaussBinom_eq_div hq,
    eq_div_of_mul_eq (hne r) (prod_pow_sub_pow (q ^ 2) i r), neg_one_pow_mul_choose_eq hq0,
    neg_one_pow_mul_choose_eq hq0, add_comm v i]
  have := hne v; have := hne r; have := hne i; have := hne s; have := hne (i + v)
  have := hne (i + r); have := hne (v + s); have := hne (r + s)
  have := neg_ne_zero.2 hq0
  field_simp
  ring

/-- A double crossing keeps the other quiver form. -/
theorem isPhaseFamily_expandOp (hf : IsPhaseFamily q b ![c - 1, c] (minusFamily q f)) :
    IsPhaseFamily q b ![c - 1, c] (minusFamily q (expandOp q f)) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  have hμ := ((isPhaseMonomial_neg (q := q) (b := b) (1 : Fin 3)).fun_inv.mul hq0 hb
    (isPhaseMonomial_twoMul 0 1).fun_inv).congr (ψ := ![0, 1, 0]) (by decide)
  have h := ((IsPhaseFamily.split_three (F := fun k l => f k l / (qPochhammerSelf (q ^ 2) k *
    qPochhammerSelf (q ^ 2) l ^ 2)) hq hq0 hb hf).monomial_mul hq0 hb hμ).congr
      (ψ := ![c - 1, c, c]) (by simp)
  convert h.merge_three using 1
  funext g
  rw [minusFamily, expandOp, sum_div]
  refine sum_congr rfl fun u hu => ?_
  simp only [Matrix.cons_val] at hu ⊢
  obtain ⟨s, hs⟩ : ∃ s, g 1 = u + s := ⟨g 1 - u, by have := mem_range.1 hu; omega⟩
  rw [hs, Nat.add_sub_cancel_left, gaussBinom_eq_div hq,
    eq_div_of_mul_eq (hne s) (prod_pow_sub_pow (q ^ 2) u s), neg_one_pow_mul_choose_eq hq0]
  have := hne u; have := hne s; have := hne (g 0); have := hne (g 0 + u); have := hne (u + s)
  have := neg_ne_zero.2 hq0
  field_simp
  ring

omit hb in
/-- The closure of a crossing in the basis of ladders is in quiver form. -/
theorem isPhaseFamily_closeOp {a : K} (ha : a ≠ 0)
    (hf : IsPhaseFamily q (a ^ 2) ![c - 1, c] (plusFamily q f)) :
    IsPhaseFamily q (a ^ 2) (fun _ : Fin 1 => c) fun g =>
      closeOp q a (expandOp q (swapOp q (ladderOp q f))) (g 0) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  have ha2 := pow_ne_zero 2 ha
  have hμ := (((((isPhaseMonomial_neg (q := q) (b := a ^ 2) (0 : Fin 2)).mul hq0 ha2
    (isPhaseMonomial_neg 0)).mul hq0 ha2 (isPhaseMonomial_base 0).fun_inv).mul hq0 ha2
      (isPhaseMonomial_sq 0).fun_inv).mul hq0 ha2 (isPhaseMonomial_twoMul 0 1).fun_inv).congr
        (ψ := ![1, 0]) (by decide)
  have h := ((hf.monomial_mul hq0 ha2 hμ).mul_qPochhammer hq hq0 ha2 0 0 1 ![1, 1]
    (by decide)).congr (ψ := ![c, c]) (by simp)
  convert h.merge_two using 1
  funext g
  rw [closeOp_expandOp_swapOp_ladderOp hq hq0 ha]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨l, hl⟩ : ∃ l, g 0 = k + l := ⟨g 0 - k, by have := mem_range.1 hk; omega⟩
  have hX : (-q) ^ (0 : ℤ) * (a ^ 2) ^ (1 : ℤ) * q ^ (2 * ∑ s : Fin 2, (![1, 1] : Fin 2 → ℤ) s *
      ((![k, l] : Fin 2 → ℕ) s : ℤ)) = a ^ 2 * (q ^ 2) ^ (k + l) := by
    rw [Fin.sum_univ_two, zpow_zero, one_mul, zpow_one, ← pow_mul, ← zpow_natCast q]
    simp
  have ht : (q / a) ^ k * (twistFactor q a l / twistFactor q a (k + l)) =
      (-q) ^ k * (-q) ^ k * ((a ^ 2) ^ k)⁻¹ * (q ^ k ^ 2)⁻¹ * (q ^ (2 * k * l))⁻¹ := by
    have htl : twistFactor q a l ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)
    rw [twistFactor_add, eq_div_of_mul_eq (pow_ne_zero k hq0) (twistFactor_mul_pow q a k),
      ← mul_pow (-q), neg_mul_neg, div_pow]
    field_simp
    ring
  rw [hl, Nat.add_sub_cancel_left, hX, ht, plusFamily]
  simp only [Matrix.cons_val]
  ring

end FurtherTheorems.KnotsQuivers
