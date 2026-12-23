import Canon.Lemmas.PlanarAlgebra.Embedding.Act

/-!
# Boxes side by side in the calculus of cups, caps and insertions

A box with `2 n` points on top and `k` on either side has its marked points in the order top,
right side (downwards), left side (upwards). This file studies two boxes side by side with some of
their strands joined, and boxes whose first points are led around the left side to the end.

## Main results

* `Published.PlanarAlgebra.sum_joined`: the sum over all numbers of joined strands on top is
  associative.
* `Published.PlanarAlgebra.turned_adj_turned`: reflecting a box and leading its points around is an
  involution.
* `Published.PlanarAlgebra.turned_adj_joined`: this involution exchanges two joined boxes.
-/

noncomputable section

namespace Published.PlanarAlgebra

open PlanarEmbedding

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

section Slice

variable (K : SliceCalculus W) {s t u : Bool}

/-! ### Nested cups -/

/-- Nested cups inside nested cups are nested cups. -/
theorem ins_idn (a b : ℕ) : K.ins a (K.idn (shade s a) b) (K.idn s a) = K.idn s (a + b) := by
  induction b with
  | zero => exact K.unit_ins rfl (K.idn_mem a) (by omega)
  | succ b ih =>
    rw [SliceCalculus.idn_succ, K.ins_cup rfl (K.idn_mem b) (K.idn_mem a) (by omega) (by omega), ih,
      ← add_assoc, SliceCalculus.idn_succ]

/-- Nested caps on the right half of nested cups leave nested cups. -/
theorem contract_idn {c j : ℕ} (h : 2 * j ≤ c) : K.contract c j (K.idn s c) = K.idn s (c - j) := by
  induction j generalizing c with
  | zero => simp
  | succ j ih =>
    obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    have hc := K.idn_mem (s := s) c
    rw [SliceCalculus.contract_succ, SliceCalculus.idn_succ,
      K.contract_cup_left (m := c + c - (j + j)) (by convert hc using 2; omega) le_rfl (by omega),
      ih (by omega), K.cap_succ_cup (K.idn_mem (c - j)) (by omega),
      show c + 1 - (j + 1) = c - j by omega]

/-- Nested cups whose right half is joined to the following points act as the identity. -/
theorem contract_ins_idn {p n r : ℕ} {y : W s} (hy : y ∈ K.gr s (p + n + r)) :
    K.contract (p + n) n (K.ins p (K.idn (shade s p) n) y) = y := by
  induction n generalizing r with
  | zero => exact K.unit_ins rfl hy (by omega)
  | succ n ih =>
    have hz := K.ins_mem rfl (K.idn_mem (s := shade s p) n) hy (show p ≤ p + (n + 1) + r by omega)
    rw [SliceCalculus.idn_succ, K.ins_cup rfl (K.idn_mem n) hy (by omega) (by omega),
      SliceCalculus.contract_succ, ← add_assoc,
      K.contract_cup_left (m := p + n + 1 + r) (by convert hz using 2; omega) le_rfl
        (by omega), ih (r := r + 1) (by convert hy using 2; omega)]
    exact K.cap_succ_cup hy (by omega)

/-- Nested caps on the right half of nested cups, drawn as nested cups on the left half. -/
theorem contract_idn_moved {a c j : ℕ} (hc : c ≤ a) :
    K.contract (a + 2 * j + c) j (K.idn s (a + 2 * j)) =
      K.ins (a - c) (K.idn (shade s (a - c)) j) (K.idn s a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [Nat.add_sub_cancel, show d + c + 2 * j = d + (2 * j + c) by omega, ← ins_idn K d (2 * j + c),
    show d + (2 * j + c) + c = d + (2 * j + c + c) by omega,
    ← K.ins_contract (m := d + d) (j := 2 * j + c + c) rfl
      (by convert K.idn_mem (s := shade s d) (2 * j + c) using 2; omega) (K.idn_mem d) (by omega)
      (by omega)]
  have e₁ : K.contract (2 * j + c + c) j (K.idn (shade s d) (2 * j + c)) =
      K.ins 0 (K.idn (shade s d) j) (K.idn (shade s d) c) := by
    rw [← ins_idn K (2 * j) c, show 2 * j + c + c = 2 * j + (c + c) by omega,
      K.contract_ins_left (m := 2 * j + 2 * j - (j + j)) rfl (K.idn_mem c)
        (by convert K.idn_mem (s := shade s d) (2 * j) using 2; omega) le_rfl (by omega),
      contract_idn K le_rfl, shade_even _ ⟨j, two_mul j⟩, show 2 * j - j = j by omega,
      K.ins_zero_comm (K.idn_mem j) (K.idn_mem c) ⟨j, rfl⟩, ← two_mul]
  rw [e₁, K.ins_ins rfl (shade_zero _).symm (K.idn_mem c) (K.idn_mem j) (K.idn_mem d) (by omega)
    (by omega), add_zero, ins_idn]

/-! ### Points led around a box -/

/-- The first `b` points of a box are led around its left side and below it to the end. -/
def turned (s : Bool) (b : ℕ) (w : W t) : W s :=
  K.contract 0 b (K.ins b w (K.idn s b))

section Turned

variable {b r : ℕ} {w : W t}

/-- Leading points around keeps their number. -/
theorem turned_mem (ht : t = shade s b) (hw : w ∈ K.gr t (b + r)) :
    turned K s b w ∈ K.gr s (b + r) := by
  have h := K.ins_mem ht hw (K.idn_mem (s := s) b) (by omega)
  exact K.contract_mem (by convert h using 2; omega) (by omega)

/-- Points may be led around in two steps. -/
theorem turned_add {a : ℕ} (ht : t = shade u b) (hu : u = shade s a)
    (hw : w ∈ K.gr t (a + b + r)) :
    turned K s (a + b) w = turned K s a (turned K u b w) := by
  have h := K.ins_mem ht hw (K.idn_mem (s := u) b) (by omega)
  rw [turned, turned, turned, K.ins_contract (j := b + a + r) hu (by convert h using 2; omega)
    (K.idn_mem a) (by omega) (by omega), K.ins_ins hu ht (K.idn_mem b) hw (K.idn_mem a)
    (by omega) (by omega), ← ins_idn, ← hu, K.contract_add, zero_add, add_zero]

/-- A box may be inserted before or after points are led around. -/
theorem ins_turned {q j : ℕ} {x : W u} (ht : t = shade s b) (hu : u = shade s q)
    (hu' : u = shade t (q + b)) (hw : w ∈ K.gr t (b + r)) (hx : x ∈ K.gr u j) (hq : q ≤ r) :
    K.ins q x (turned K s b w) = turned K s b (K.ins (q + b) x w) := by
  have h := K.ins_mem ht hw (K.idn_mem (s := s) b) (by omega)
  rw [turned, turned, ← K.contract_ins_right (m := b + r) hu hx (by convert h using 2; omega)
    (by omega) (by omega), K.ins_ins ht hu' hw hx (K.idn_mem b) (by omega) (by omega),
    show q + (b + b) = b + (q + b) by omega]

/-- The points that stay may be joined before or after the others are led around. -/
theorem contract_turned {q j : ℕ} (ht : t = shade s b) (hw : w ∈ K.gr t (b + r + (j + j)))
    (hq : q ≤ r) :
    K.contract q j (turned K s b w) = turned K s b (K.contract (q + b) j w) := by
  have h := K.ins_mem ht hw (K.idn_mem (s := s) b) (by omega)
  rw [turned, turned, K.ins_contract ht (j := b + r) hw (K.idn_mem b) (by omega) (by omega),
    ← K.contract_contract (m := b + r) (by convert h using 2; omega) (by omega) (by omega),
    show q + (b + b) = b + (q + b) by omega]

/-- The points that are led around may be joined before or after. -/
theorem contract_turned_moved {a c j : ℕ} (ht : t = shade s a) (hw : w ∈ K.gr t (a + 2 * j + r))
    (hc : c ≤ a) :
    K.contract (r + c) j (turned K s (a + 2 * j) w) = turned K s a (K.contract c j w) := by
  have ht' : t = shade s (a + 2 * j) := by rw [shade_add, shade_even _ ⟨j, two_mul j⟩, ht]
  have h := K.ins_mem ht' hw (K.idn_mem (s := s) (a + 2 * j)) (by omega)
  have hz := K.ins_mem ht hw (K.idn_mem (s := s) a) (by omega)
  have h₁ := K.contract_contract (a := j) (b := a + 2 * j) (c := 0) (q := r + c)
    (m := r + (a + 2 * j) - 2 * j) (by convert h using 2; omega) (by omega) (by omega)
  have h₂ := K.contract_ins_left (b := j) (c := a + 2 * j + c) (m := 2 * (a + 2 * j) - 2 * j) ht' hw
    (by convert K.idn_mem (s := s) (a + 2 * j) using 2; omega) (by omega) (by omega)
  rw [turned, ← h₁,
    show r + c + (a + 2 * j + (a + 2 * j)) = a + 2 * j + c + (a + 2 * j + r) by omega, h₂,
    contract_idn_moved K hc]
  have h₃ := K.ins_comm (p := a - c) (q := a) (s := s) rfl ht (by rwa [← two_mul])
    (K.idn_mem j) hw (K.idn_mem a) (by omega) (by omega)
  rw [show a + 2 * j = a + (j + j) by omega, ← h₃,
    show a + (j + j) = a - c + (2 * j + c) by omega, K.contract_add, K.contract_add, zero_add,
    show a - c + 2 * j = a - c + (j + j) by omega,
    K.contract_ins_left (m := a + r + 2 * j + 2 * a - 2 * c) rfl (K.idn_mem j)
      (by convert hz using 2; omega) le_rfl (by omega), two_mul, K.contract_add]
  have hZ : K.contract (a - c) c (K.ins a w (K.idn s a)) ∈
      K.gr s (a - c + j + (2 * a - c + j + r)) :=
    K.contract_mem (by convert hz using 2; omega) (by omega)
  rw [contract_ins_idn K hZ, ← K.contract_contract (m := 3 * a + r - 2 * c)
    (by convert hz using 2; omega) le_rfl (by omega),
    show a - c + (c + c) = a + c by omega]
  have h₄ := K.contract_add (a - c) c 0 (K.contract (a + c) j (K.ins a w (K.idn s a)))
  rw [zero_add, Nat.sub_add_cancel hc] at h₄
  rw [← h₄, ← K.ins_contract (m := a + a) (j := a + r) ht (by convert hw using 2; omega)
    (K.idn_mem a) (by omega) (by omega), turned]

end Turned

/-! ### Boxes side by side -/

/-- The box `x`, with `2 m` points on top and `k` on either side, on the left of the box `y`, with
`2 n` points on top and `k` on either side: the sides between them are joined, and so are `i`
strands on top. -/
def joined (k m n i : ℕ) (x y : W s) : W s :=
  K.contract (2 * m - i) i (K.contract (2 * m + 2 * n + k) k (K.ins (2 * m) y x))

/-- Three boxes side by side, joined along their sides. -/
def three (k m n p : ℕ) (x y z : W s) : W s :=
  K.contract (2 * m + 2 * n + 2 * p + k) k (K.contract (2 * m + 2 * n + 2 * p + 3 * k) k
    (K.ins (2 * m + 2 * n) z (K.ins (2 * m) y x)))

variable {k m n p : ℕ} {x y z : W s}

/-- An even number of points keeps the shading. -/
theorem eq_shade_two_mul (s : Bool) (a : ℕ) : s = shade s (2 * a) :=
  (shade_even s ⟨a, two_mul a⟩).symm

/-- The number of points of two joined boxes. -/
theorem joined_mem {i : ℕ} (hm : i ≤ 2 * m) (hn : i ≤ 2 * n) (hx : x ∈ K.gr s (2 * (m + k)))
    (hy : y ∈ K.gr s (2 * (n + k))) : joined K k m n i x y ∈ K.gr s (2 * (m + n - i + k)) := by
  have h := K.ins_mem (eq_shade_two_mul s m) hy hx (show 2 * m ≤ 2 * (m + k) by omega)
  refine K.contract_mem (m := 2 * (m + n - i + k)) ?_ (by omega)
  refine K.contract_mem (m := 2 * (m + n - i + k) + (i + i)) ?_ (by omega)
  convert h using 2
  omega

/-- The number of points of three boxes joined along their sides. -/
theorem three_mem (hx : x ∈ K.gr s (2 * (m + k))) (hy : y ∈ K.gr s (2 * (n + k)))
    (hz : z ∈ K.gr s (2 * (p + k))) :
    three K k m n p x y z ∈ K.gr s (2 * m + 2 * n + 2 * p + 2 * k) := by
  have h₁ := K.ins_mem (eq_shade_two_mul s m) hy hx (show 2 * m ≤ 2 * (m + k) by omega)
  have h₂ := K.ins_mem (p := 2 * m + 2 * n) (by rw [← mul_add]; exact eq_shade_two_mul s (m + n))
    hz h₁ (by omega)
  refine K.contract_mem (K.contract_mem ?_ (by omega)) (by omega)
  convert h₂ using 2
  omega

/-- Three boxes joined from the left. -/
theorem joined_joined_left {i j : ℕ} (hm : i ≤ 2 * m) (hn : i ≤ 2 * n)
    (hx : x ∈ K.gr s (2 * (m + k))) (hy : y ∈ K.gr s (2 * (n + k)))
    (hz : z ∈ K.gr s (2 * (p + k))) :
    joined K k (m + n - i) p j (joined K k m n i x y) z =
      K.contract (2 * (m + n - i) - j) j (K.contract (2 * m - i) i (three K k m n p x y z)) := by
  have hev := eq_shade_two_mul s
  have h₁ := K.ins_mem (hev m) hy hx (show 2 * m ≤ 2 * (m + k) by omega)
  have h₂ := K.ins_mem (p := 2 * m + 2 * n) (by rw [← mul_add]; exact hev (m + n)) hz h₁ (by omega)
  rw [joined, joined, three]
  have e₁ := K.contract_ins_right (b := i) (c := 2 * m - i) (q := 2 * (m + n - i))
    (m := 2 * (m + n + 2 * k) - 2 * i - 2 * k) (x := z)
    (y := K.contract (2 * m + 2 * n + k) k (K.ins (2 * m) y x)) (hev _) hz
    (K.contract_mem (by convert h₁ using 2; omega) (by omega)) (by omega) (by omega)
  rw [← e₁, show 2 * (m + n - i) + (i + i) = 2 * m + 2 * n by omega]
  have e₂ := K.contract_ins_left (b := k) (c := 2 * m + 2 * n + k) (p := 2 * m + 2 * n)
    (m := 2 * (m + n + k)) (x := z)
    (y := K.ins (2 * m) y x) (by rw [← mul_add]; exact hev _) hz
    (by convert h₁ using 2; omega) (by omega) (by omega)
  rw [← e₂, show 2 * m + 2 * n + k + 2 * (p + k) = 2 * m + 2 * n + 2 * p + 3 * k by omega]
  congr 1
  have e₃ := K.contract_contract (a := k) (b := i) (c := 2 * m - i)
    (q := 2 * (m + n - i) + 2 * p + k) (m := 2 * (m + n - i) + 2 * p + 2 * k)
    (y := K.contract (2 * m + 2 * n + 2 * p + 3 * k) k
      (K.ins (2 * m + 2 * n) z (K.ins (2 * m) y x)))
    (K.contract_mem (by convert h₂ using 2; omega) (by omega)) (by omega) (by omega)
  rw [← e₃, show 2 * (m + n - i) + 2 * p + k + (i + i) = 2 * m + 2 * n + 2 * p + k by omega]

/-- Three boxes joined from the right. -/
theorem joined_joined_right {i j : ℕ} (hn : j ≤ 2 * n) (hp : j ≤ 2 * p)
    (hx : x ∈ K.gr s (2 * (m + k))) (hy : y ∈ K.gr s (2 * (n + k)))
    (hz : z ∈ K.gr s (2 * (p + k))) :
    joined K k m (n + p - j) i x (joined K k n p j y z) =
      K.contract (2 * m - i) i (K.contract (2 * m + 2 * n - j) j (three K k m n p x y z)) := by
  have hev := eq_shade_two_mul s
  have h₁ := K.ins_mem (hev m) hy hx (show 2 * m ≤ 2 * (m + k) by omega)
  have h₂ := K.ins_mem (p := 2 * m + 2 * n) (by rw [← mul_add]; exact hev (m + n)) hz h₁ (by omega)
  have h₃ := K.ins_mem (hev n) hz hy (show 2 * n ≤ 2 * (n + k) by omega)
  rw [joined, joined, three]
  congr 1
  rw [K.ins_contract (m := 2 * (m + k)) (j := 2 * (n + p + k) - 2 * j) (hev m)
      (K.contract_mem (by convert h₃ using 2; omega) (by omega)) hx (by omega) (by omega),
    K.ins_contract (m := 2 * (m + k)) (j := 2 * (n + p + k)) (hev m)
      (by convert h₃ using 2; omega) hx (by omega) (by omega),
    K.ins_ins (hev m) (hev n) hy hz hx (by omega) (by omega)]
  rw [show 2 * m + (2 * n - j) = 2 * m + 2 * n - j by omega,
    show 2 * m + (2 * n + 2 * p + k) = 2 * m + 2 * n + 2 * p + k by omega]
  have e₃ := K.contract_contract (a := k) (b := j) (c := 2 * m + 2 * n - j)
    (q := 2 * m + 2 * (n + p - j) + k) (m := 2 * (m + n + p - j + k))
    (y := K.contract (2 * m + 2 * n + 2 * p + k) k
      (K.ins (2 * m + 2 * n) z (K.ins (2 * m) y x)))
    (K.contract_mem (by convert h₂ using 2; omega) (by omega)) (by omega) (by omega)
  rw [← e₃]
  have e₄ := K.contract_contract (a := k) (b := k) (c := 2 * m + 2 * n + 2 * p + k)
    (q := 2 * m + 2 * n + 2 * p + k) (m := 2 * (m + n + p + k))
    (y := K.ins (2 * m + 2 * n) z (K.ins (2 * m) y x))
    (by convert h₂ using 2; omega) (by omega) (by omega)
  rw [show 2 * m + 2 * (n + p - j) + k + (j + j) = 2 * m + 2 * n + 2 * p + k by omega,
    ← e₄, show 2 * m + 2 * n + 2 * p + k + (k + k) = 2 * m + 2 * n + 2 * p + 3 * k by omega]

/-- Three rows of points on top can be joined in the same ways from the left and from the right. -/
theorem sum_contract {r : ℕ} {w : W s} (hw : w ∈ K.gr s (2 * m + 2 * n + 2 * p + r)) :
    ∑ i ∈ Finset.range (2 * min m n + 1), ∑ j ∈ Finset.range (2 * min (m + n - i) p + 1),
        K.contract (2 * (m + n - i) - j) j (K.contract (2 * m - i) i w) =
      ∑ j ∈ Finset.range (2 * min n p + 1), ∑ i ∈ Finset.range (2 * min m (n + p - j) + 1),
        K.contract (2 * m - i) i (K.contract (2 * m + 2 * n - j) j w) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun q _ => if q.1 + q.2 ≤ 2 * n then ⟨q.2, q.1⟩ else ⟨2 * n - q.1, 2 * q.1 + q.2 - 2 * n⟩)
    (fun q _ => if q.1 + q.2 ≤ 2 * n then ⟨q.2, q.1⟩ else ⟨2 * n - q.1, 2 * q.1 + q.2 - 2 * n⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    split_ifs with hc <;> dsimp only at * <;> omega
  · rintro ⟨j, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    split_ifs with hc <;> dsimp only at * <;> omega
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    by_cases hc : i + j ≤ 2 * n
    · simp [hc, show j + i ≤ 2 * n by omega]
    · rw [if_neg hc, if_neg (by dsimp only; omega)]
      congr 1 <;> dsimp only <;> omega
  · rintro ⟨j, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    by_cases hc : j + i ≤ 2 * n
    · simp [hc, show i + j ≤ 2 * n by omega]
    · rw [if_neg hc, if_neg (by dsimp only; omega)]
      congr 1 <;> dsimp only <;> omega
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    by_cases hc : i + j ≤ 2 * n
    · simp only [hc, if_true]
      have e := K.contract_contract (a := j) (b := i) (c := 2 * m - i) (q := 2 * (m + n - i) - j)
        (m := 2 * m + 2 * n + 2 * p + r - 2 * i - 2 * j) (y := w) (by convert hw using 2; omega)
        (by omega) (by omega)
      rw [← e, show 2 * (m + n - i) - j + (i + i) = 2 * m + 2 * n - j by omega]
    · simp only [hc, if_false]
      obtain ⟨a, ha⟩ : ∃ a, i + j = 2 * n + a := ⟨i + j - 2 * n, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, 2 * n = i + b := ⟨2 * n - i, by omega⟩
      have hj : j = a + b := by omega
      rw [show 2 * i + j - 2 * n = a + i by omega, show 2 * n - i = b by omega,
        show 2 * (m + n - i) - j = 2 * m - (a + i) by omega, hj, K.contract_add, K.contract_add,
        show 2 * m - (a + i) + a = 2 * m - i by omega]
      congr 1
      have e := K.contract_contract (a := b) (b := i) (c := 2 * m - i) (q := 2 * m - i)
        (m := 2 * m + 2 * n + 2 * p + r - 2 * i - 2 * b) (y := w) (by convert hw using 2; omega)
        (by omega) (by omega)
      rw [← e, show 2 * m - i + (i + i) = 2 * m + 2 * n - b by omega]

/-- Joining boxes in all possible ways on top is associative. -/
theorem sum_joined (hx : x ∈ K.gr s (2 * (m + k))) (hy : y ∈ K.gr s (2 * (n + k)))
    (hz : z ∈ K.gr s (2 * (p + k))) :
    ∑ i ∈ Finset.range (2 * min m n + 1), ∑ j ∈ Finset.range (2 * min (m + n - i) p + 1),
        joined K k (m + n - i) p j (joined K k m n i x y) z =
      ∑ j ∈ Finset.range (2 * min n p + 1), ∑ i ∈ Finset.range (2 * min m (n + p - j) + 1),
        joined K k m (n + p - j) i x (joined K k n p j y z) := by
  refine Eq.trans ?_ ((sum_contract K (three_mem K hx hy hz)).trans ?_)
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mem_range] at hi
    exact joined_joined_left K (by omega) (by omega) hx hy hz
  · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mem_range] at hj
    exact (joined_joined_right K (by omega) (by omega) hx hy hz).symm

/-- The strands on the sides are a unit on the left. -/
theorem idn_joined (hy : y ∈ K.gr s (2 * (n + k))) : joined K k 0 n 0 (K.idn s k) y = y := by
  have h := K.act_idn (c := 2 * n + k) (b := k) (f := y) (by convert hy using 2; omega)
    ⟨n + k, by omega⟩
  rw [joined]
  simpa [SliceCalculus.act_apply] using h

/-- The strands on the sides are a unit on the right. -/
theorem joined_idn (hx : x ∈ K.gr s (2 * (m + k))) : joined K k m 0 0 x (K.idn s k) = x := by
  have h := contract_ins_idn K (p := 2 * m) (n := k) (r := k) (y := x)
    (by convert hx using 2; omega)
  rw [← eq_shade_two_mul] at h
  rw [joined]
  simpa using h

/-- A box joined to both strands of a cup. -/
theorem joined_cup (hx : x ∈ K.gr s (2 * (n + 1 + k))) :
    joined K k (n + 1) 1 2 x (K.cup 0 (K.idn s k)) = K.cap (2 * n) x := by
  have hs := eq_shade_two_mul s (n + 1)
  have hi := K.idn_mem (s := s) k
  have hz := K.ins_mem hs hi hx (show 2 * (n + 1) ≤ 2 * (n + 1 + k) by omega)
  have e := contract_ins_idn K (p := 2 * (n + 1)) (n := k) (r := k) (y := x)
    (by convert hx using 2; omega)
  rw [← hs] at e
  rw [joined, K.ins_cup hs hi hx (by omega) (Nat.zero_le _), add_zero,
    show 2 * (n + 1) + 2 * 1 + k = 2 * (n + 1) + k + 2 by omega,
    K.contract_cup_left (m := 2 * (n + 1) + 2 * k) (by convert hz using 2; omega) (by omega)
      (by omega), e, show 2 * (n + 1) - 2 = 2 * n by omega]
  exact congrArg (K.cap (2 * n)) (K.cap_cup_succ (p := 2 * n + 1) hx (by omega))

/-- Two boxes joined along all their strands, when the sides of the first are led around. -/
theorem contract_joined_turned (hx : x ∈ K.gr s (2 * (n + k))) (hy : y ∈ K.gr s (2 * (n + k))) :
    K.contract 0 k (joined K k n n (2 * n) (turned K s (2 * k) y) x) =
      K.contract 0 (2 * k) (turned K s (2 * k) (K.contract (2 * k) (2 * n) (K.ins 0 y x))) := by
  have hev := eq_shade_two_mul s
  have hV := K.ins_mem (shade_zero s).symm hy hx (Nat.zero_le _)
  have hT := turned_mem K (b := 2 * k) (r := 4 * n + 2 * k) (hev k) (w := K.ins 0 y x)
    (by convert hV using 2; omega)
  rw [joined, Nat.sub_self, ins_turned K (r := 2 * n) (hev k) (hev n)
    (by rw [← mul_add]; exact hev _) (by convert hy using 2; omega) hx le_rfl,
    show 2 * n + 2 * k = 2 * (n + k) by omega, ← K.ins_zero_comm hy hx ⟨n + k, two_mul _⟩,
    show 2 * n + 2 * n + k = k + (2 * n + 2 * n) by omega,
    K.contract_contract (m := 2 * k) (by convert hT using 2; omega) (Nat.zero_le _) (by omega)]
  have e₁ := K.contract_add k k 0 (K.contract 0 (2 * n) (turned K s (2 * k) (K.ins 0 y x)))
  rw [zero_add, ← two_mul] at e₁
  rw [← e₁, contract_turned K (r := 2 * k) (hev k) (by convert hV using 2; omega) (Nat.zero_le _),
    zero_add]

/-- A box whose first points are led around, joined to the following points. -/
theorem contract_ins_turned {b r r' : ℕ} (hb : Even b) (hy : y ∈ K.gr s (b + r))
    (hx : x ∈ K.gr s (b + r')) :
    K.contract r b (K.ins 0 (turned K s b y) x) = K.contract 0 b (K.ins b y x) := by
  have ht : s = shade s b := (shade_even s hb).symm
  have hI := K.idn_mem (s := s) b
  have h := K.ins_mem ht hy hI (by omega)
  have hz := K.ins_mem (shade_zero s).symm hI hx (Nat.zero_le _)
  have hz' := K.ins_mem ht hy hz (by omega)
  have e := K.contract_contract (a := b) (b := b) (c := 0) (q := r) (m := r + r')
    (y := K.ins b y (K.ins 0 (K.idn s b) x)) (by convert hz' using 2; omega) (Nat.zero_le _)
    (by omega)
  have e' := K.contract_ins_left (b := b) (c := b) (p := b) (m := b + r') ht hy hz le_rfl
    (by omega)
  have e'' := contract_ins_idn K (p := 0) (n := b) (r := r') (y := x) (by convert hx using 2; omega)
  rw [zero_add, shade_zero] at e''
  rw [turned, K.ins_contract (shade_zero s).symm (j := b + r) (by convert h using 2; omega) hx
    (by omega) (by omega), K.ins_ins (shade_zero s).symm ht hI hy hx (by omega) (by omega),
    zero_add, zero_add, ← e, show r + (b + b) = b + (b + r) by omega, e', e'']

end Slice

/-! ### Reflections -/

section Star

variable (K : StarCalculus W) {s : Bool} {b r : ℕ} {w : W s}

/-- Nested caps on the left half of nested cups leave nested cups. -/
theorem contract_zero_idn (b : ℕ) : K.contract 0 b (K.idn s (2 * b)) = K.idn s b := by
  have h := K.adj_contract (b := b) (c := 2 * b) (d := 0) (y := K.idn s (2 * b))
    (by convert K.idn_mem (s := s) (2 * b) using 2; omega)
  rw [contract_idn K.toSliceCalculus le_rfl, K.adj_idn, K.adj_idn] at h
  rw [← h, show 2 * b - b = b by omega]

/-- Reflecting a box and leading its points around, twice, changes nothing. -/
theorem turned_adj_turned (hb : Even b) (hr : Even r) (hw : w ∈ K.gr s (b + r)) :
    turned K.toSliceCalculus s b (K.adj (turned K.toSliceCalculus s b (K.adj w))) = w := by
  have ht : s = shade s b := (shade_even s hb).symm
  have hb' : s = shade s (b + b) := (shade_even s ⟨b, rfl⟩).symm
  have hi := K.idn_mem (s := s) b
  have hw' := K.adj_mem hw
  have h := K.ins_mem ht hw' hi (by omega)
  have h' := K.ins_mem ht hw hi (by omega)
  have h₁ : K.adj (turned K.toSliceCalculus s b (K.adj w)) =
      K.contract (b + r) b (K.ins b w (K.idn s b)) := by
    rw [turned, K.adj_contract (c := 0) (d := b + r) (by convert h using 2; omega),
      K.adj_ins ht hw' hi (by omega), K.adj_adj, K.adj_idn, Nat.add_sub_cancel]
  have hI : K.ins b (K.idn s b) (K.idn s b) = K.idn s (2 * b) := by
    have := ins_idn K.toSliceCalculus (s := s) b b
    rwa [← ht, ← two_mul] at this
  have h₂ := K.ins_mem hb' hw (K.idn_mem (s := s) (2 * b)) (by omega)
  rw [h₁, turned, K.ins_contract ht (j := b + r) (by convert h' using 2; omega) hi (by omega)
    (by omega), K.ins_ins ht ht hi hw hi (by omega) (by omega), hI,
    show b + (b + r) = r + (b + b) by omega,
    K.contract_contract (m := b + r) (by convert h₂ using 2; omega) (by omega) (by omega)]
  have h₃ := K.contract_ins_right (b := b) (c := 0) (q := 0) (m := 2 * b) (y := K.idn s (2 * b))
    (shade_zero s).symm hw (by convert K.idn_mem (s := s) (2 * b) using 2; omega) le_rfl (by omega)
  rw [zero_add] at h₃
  rw [h₃, contract_zero_idn]
  exact K.act_idn (by rwa [add_comm]) (hr.add hb)

/-- Leading all points of a box around it changes nothing. -/
theorem turned_self (hb : Even b) (hw : w ∈ K.gr s b) : turned K.toSliceCalculus s b w = w := by
  have ht : s = shade s b := (shade_even s hb).symm
  have h := K.ins_mem ht hw (K.idn_mem (s := s) b) (by omega)
  have e := K.adj_contract (c := 0) (d := b) (b := b) (y := K.ins b w (K.idn s b))
    (by convert h using 2; omega)
  have e₁ : K.contract b b (K.ins b (K.adj w) (K.idn s b)) = K.adj w := K.turn hb (K.adj_mem hw)
  rw [K.adj_ins ht hw (K.idn_mem b) (by omega), K.adj_idn, Nat.add_sub_cancel, e₁] at e
  have e' := congrArg K.adj e
  rwa [K.adj_adj, K.adj_adj] at e'

variable {k m n i : ℕ} {x y : W s}

/-- Two joined boxes, reflected and with the points of their sides led around, are the reflected
boxes joined in the other order. -/
theorem turned_adj_joined (hm : i ≤ 2 * m) (hn : i ≤ 2 * n) (hx : x ∈ K.gr s (2 * (m + k)))
    (hy : y ∈ K.gr s (2 * (n + k))) :
    turned K.toSliceCalculus s (2 * k) (K.adj (joined K.toSliceCalculus k m n i x y)) =
      joined K.toSliceCalculus k n m i (turned K.toSliceCalculus s (2 * k) (K.adj y))
        (turned K.toSliceCalculus s (2 * k) (K.adj x)) := by
  have hev := eq_shade_two_mul s
  have hx' := K.adj_mem hx
  have hy' := K.adj_mem hy
  have h := K.ins_mem (hev m) hy hx (show 2 * m ≤ 2 * (m + k) by omega)
  have h' := K.ins_mem (hev k) hy' hx' (show 2 * k ≤ 2 * (m + k) by omega)
  have hxt : turned K.toSliceCalculus s (2 * k) (K.adj x) ∈ K.gr s (2 * (m + k)) := by
    convert turned_mem K.toSliceCalculus (r := 2 * m) (hev k) (by convert hx' using 2; omega)
      using 2
    omega
  have e₁ : K.adj (joined K.toSliceCalculus k m n i x y) =
      K.contract (2 * n - i + 2 * k) i (K.contract k k (K.ins (2 * k) (K.adj y) (K.adj x))) := by
    rw [joined, K.adj_contract (c := 2 * m - i) (d := 2 * n - i + 2 * k)
      (K.contract_mem (by convert h using 2; omega) (by omega)),
      K.adj_contract (c := 2 * m + 2 * n + k) (d := k) (by convert h using 2; omega),
      K.adj_ins (hev m) hy hx (by omega), show 2 * (m + k) - 2 * m = 2 * k by omega]
  have e₂ : turned K.toSliceCalculus s (2 * k) (K.contract k k
      (K.ins (2 * k) (K.adj y) (K.adj x))) =
      K.contract (2 * m + 2 * n + k) k (turned K.toSliceCalculus s (2 * k + 2 * k)
        (K.ins (2 * k) (K.adj y) (K.adj x))) :=
    (contract_turned_moved K.toSliceCalculus (hev k) (by convert h' using 2; omega)
      (by omega)).symm
  have e₃ : turned K.toSliceCalculus s (2 * k) (K.ins (2 * k) (K.adj y) (K.adj x)) =
      K.ins (2 * n + 2 * k) (turned K.toSliceCalculus s (2 * k) (K.adj x)) (K.adj y) := by
    have e := ins_turned K.toSliceCalculus (q := 0) (r := 2 * m) (hev k) (shade_zero s).symm
      (by rw [zero_add]; exact hev k) (by convert hx' using 2; omega) hy' (Nat.zero_le _)
    rw [zero_add] at e
    rw [← e, K.ins_zero_comm hy' hxt ⟨n + k, two_mul _⟩, mul_add]
  rw [e₁, ← contract_turned K.toSliceCalculus (r := 2 * m + 2 * n - 2 * i) (hev k)
    (K.contract_mem (by convert h' using 2; omega) (by omega)) (by omega), e₂,
    turned_add K.toSliceCalculus (r := 2 * m + 2 * n) (hev k) (hev k)
      (by convert h' using 2; omega), e₃,
    ← ins_turned K.toSliceCalculus (r := 2 * n) (hev k) (hev n) (by rw [← mul_add]; exact hev _)
      (by convert hy' using 2; omega) hxt le_rfl, joined,
    show 2 * n + 2 * m + k = 2 * m + 2 * n + k by omega]

end Star

end Published.PlanarAlgebra

end
