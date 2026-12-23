import Canon.Lemmas.JonesCounting.GaussThree
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The Gauss sum of a quadratic form with values in the integers modulo four

For a square root `ι` of `-1` in a commutative ring and a symmetric table `N` of residues
modulo `4`, the sum of `ι ^ (xᵀ N x)` over the vectors `x` of bits is zero or a product
`ι ^ u * (1 + ι) ^ e`. The unit and the exponent are found by eliminating one variable after the
other: an odd diagonal entry `a` gives the factor `1 + ι ^ a` and a Schur complement; an even
diagonal entry whose row has an odd entry gives, with the variable of that entry, a unit and
the Schur complement of a block of size two, in which that variable no longer occurs; an even
diagonal entry whose row is even gives the factor `1 + ι ^ a`. The elimination is written for a
table given by the list of its rows, with the operations on lists that the typed layer of
polynomial time has, and the identities are checked in the Gaussian integers.

* `JonesCounting.chiFour`, `JonesCounting.quadFour`, `JonesCounting.gaussSumFour`: the
  character, the form and the sum, in the Gaussian integers.
* `JonesCounting.gaussSumFour_succ_of_odd`, `JonesCounting.gaussSumFour_succ_of_even_of_odd`,
  `JonesCounting.gaussSumFour_succ_of_even`: the three steps.
* `JonesCounting.gaussFour`: the elimination on a table; `JonesCounting.codeVal`: the Gaussian
  integer that its value writes.
* `JonesCounting.sum_pow_eq_gaussFour`, `JonesCounting.sum_pow_dotProduct_eq_gaussFour`: the sum
  of a symmetric table, in any commutative ring with a square root of `-1`, is the value that
  the elimination gives.
-/

namespace JonesCounting

open scoped Fin.CommRing Matrix

variable {n : ℕ}

/-- The additive character `a ↦ i ^ a` of the residues modulo `4`, with values in the Gaussian
integers. -/
def chiFour (a : Fin 4) : GaussianInt :=
  (⟨0, 1⟩ : GaussianInt) ^ a.val

/-- The character is multiplicative. -/
theorem chiFour_add (a b : Fin 4) : chiFour (a + b) = chiFour a * chiFour b := by
  revert a b
  decide

/-- The character at zero. -/
theorem chiFour_zero : chiFour 0 = 1 := by decide

/-- The sum over one bit of the character of `a t + 2 m t`, for an odd residue `a`: the
square is completed. -/
theorem one_add_chiFour_add_two_mul : ∀ a m : Fin 4, (a = 1 ∨ a = 3) →
    1 + chiFour (a + 2 * m) = (1 + chiFour a) * chiFour (-(a * m * m)) := by
  decide

set_option maxRecDepth 100000 in
/-- The sum over two bits `s`, `t` of the character of `a s + d t + 2 b s t + 2 w₁ s + 2 w₂ t`,
for an even residue `a` and an odd residue `b`. -/
theorem chiFour_pair : ∀ a b d w₁ w₂ : Fin 4, (a = 0 ∨ a = 2) → (b = 1 ∨ b = 3) →
    1 + chiFour (a + 2 * w₁) + chiFour (d + 2 * w₂) +
        chiFour (a + d + 2 * b + 2 * w₁ + 2 * w₂) =
      2 * (if a = 2 then chiFour d else 1) *
        chiFour (-((a * d - 1) * (d * w₁ * w₁ - 2 * b * w₁ * w₂ + a * w₂ * w₂))) := by
  decide

/-- A bit as a residue modulo `4`: `1` for `true` and `0` for `false`. -/
def boolFour (t : Bool) : Fin 4 :=
  if t then 1 else 0

/-- The residue of the bit `false`. -/
theorem boolFour_false : boolFour false = 0 :=
  rfl

/-- The residue of the bit `true`. -/
theorem boolFour_true : boolFour true = 1 :=
  rfl

/-- The value `vᵀ N v` of the quadratic form of a table `N` of residues modulo `4` at a vector
`v`. -/
def quadFour {ι : Type*} [Fintype ι] (N : ι → ι → Fin 4) (v : ι → Fin 4) : Fin 4 :=
  ∑ i, ∑ j, v i * N i j * v j

/-- The Gauss sum of a table `N` of residues modulo `4`: the sum of `i ^ (xᵀ N x)` over the
vectors `x` of bits, a Gaussian integer. -/
def gaussSumFour (N : Fin n → Fin n → Fin 4) : GaussianInt :=
  ∑ x : Fin n → Bool, chiFour (quadFour N fun i => boolFour (x i))

/-- The form of a symmetric table at a vector with a first coordinate: the diagonal term, the
cross terms and the form of the table without its first row and column. -/
theorem quadFour_cons (N : Fin (n + 1) → Fin (n + 1) → Fin 4) (hN : ∀ i j, N i j = N j i)
    (c : Fin 4) (v : Fin n → Fin 4) :
    quadFour N (Fin.cons c v) = c * c * N 0 0 + 2 * c * (∑ j, N 0 j.succ * v j) +
      quadFour (fun i j => N i.succ j.succ) v := by
  simp only [quadFour, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have h : ∀ i : Fin n, N i.succ 0 = N 0 i.succ := fun i => hN _ _
  have e₁ : ∑ j : Fin n, c * N 0 j.succ * v j = c * ∑ j, N 0 j.succ * v j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e₂ : ∑ i : Fin n, v i * N i.succ 0 * c = c * ∑ j, N 0 j.succ * v j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h]; ring
  rw [Finset.sum_add_distrib, e₁, e₂]
  ring

/-- A sum over the vectors of `n + 1` bits, by the first bit. -/
theorem sum_cons_bool {M : Type*} [AddCommMonoid M] (f : (Fin (n + 1) → Bool) → M) :
    ∑ x, f x = ∑ x : Fin n → Bool, (f (Fin.cons false x) + f (Fin.cons true x)) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => add_comm _ _

/-- The residues of a vector of bits with a first bit. -/
theorem boolFour_comp_cons (t : Bool) (x : Fin n → Bool) :
    (fun i => boolFour ((Fin.cons t x : Fin (n + 1) → Bool) i)) =
      Fin.cons (boolFour t) fun i => boolFour (x i) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero, Fin.cons_zero]
  · rw [Fin.cons_succ, Fin.cons_succ]

/-- The form of a table minus a multiple of a table of rank one. -/
theorem quadFour_sub_mul {ι : Type*} [Fintype ι] (N : ι → ι → Fin 4) (k : Fin 4)
    (u w v : ι → Fin 4) :
    quadFour (fun i j => N i j - k * u i * w j) v =
      quadFour N v - k * (∑ i, u i * v i) * (∑ j, w j * v j) := by
  unfold quadFour
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A linear form at a vector whose coordinate `q`, which was `0`, is set to `1`. -/
theorem sum_mul_update {ι : Type*} [Fintype ι] [DecidableEq ι] (r v : ι → Fin 4) (q : ι)
    (hv : v q = 0) : ∑ j, r j * Function.update v q 1 j = ∑ j, r j * v j + r q := by
  have h : ∀ j, r j * Function.update v q 1 j = r j * v j + if j = q then r j else 0 := by
    intro j
    by_cases hj : j = q
    · subst hj
      rw [Function.update_self, hv, if_pos rfl, mul_zero, zero_add, mul_one]
    · rw [Function.update_of_ne hj, if_neg hj, add_zero]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq' ,
    if_pos (Finset.mem_univ q)]

/-- The form of a symmetric table at a vector whose coordinate `q`, which was `0`, is set to
`1`. -/
theorem quadFour_update {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ι → Fin 4)
    (hT : ∀ i j, T i j = T j i) (v : ι → Fin 4) (q : ι) (hv : v q = 0) :
    quadFour T (Function.update v q 1) =
      quadFour T v + 2 * (∑ j, T q j * v j) + T q q := by
  unfold quadFour
  have h₁ : ∀ i, ∑ j, Function.update v q 1 i * T i j * Function.update v q 1 j =
      Function.update v q 1 i * (∑ j, T i j * v j + T i q) := by
    intro i
    rw [← sum_mul_update (T i) v q hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [Finset.sum_congr rfl fun i _ => h₁ i]
  have h₂ : ∀ i, Function.update v q 1 i * (∑ j, T i j * v j + T i q) =
      (∑ j, T i j * v j + T q i) * Function.update v q 1 i := by
    intro i
    rw [hT i q, mul_comm]
  rw [Finset.sum_congr rfl fun i _ => h₂ i,
    sum_mul_update (fun i => ∑ j, T i j * v j + T q i) v q hv]
  have h₃ : ∑ i, (∑ j, T i j * v j + T q i) * v i =
      ∑ i, ∑ j, v i * T i j * v j + ∑ j, T q j * v j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h₃]
  ring

/-- A sum over the vectors of bits, taken twice, by the two values of the bit `q`. -/
theorem two_sum_update {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : (ι → Bool) → M) (q : ι) :
    ∑ x, (f (Function.update x q false) + f (Function.update x q true)) =
      ∑ x, f x + ∑ x, f x := by
  have hinv : Function.Involutive fun x : ι → Bool => Function.update x q (!x q) := by
    intro x
    simp only [Function.update_self, Function.update_idem, Bool.not_not,
      Function.update_eq_self]
  have h : ∑ x, f x + ∑ x, f x =
      ∑ x, (f x + f (Function.update x q (!x q))) := by
    rw [Finset.sum_add_distrib]
    congr 1
    exact (Equiv.sum_comp hinv.toPerm f).symm
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases hx : x q with
  | false =>
    have : Function.update x q false = x := by rw [← hx, Function.update_eq_self]
    rw [this, Bool.not_false]
  | true =>
    have : Function.update x q true = x := by rw [← hx, Function.update_eq_self]
    rw [this, Bool.not_true, add_comm]

/-- The Gauss sum of the empty table is `1`. -/
theorem gaussSumFour_zero (N : Fin 0 → Fin 0 → Fin 4) : gaussSumFour N = 1 := by
  unfold gaussSumFour quadFour
  rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.sum_empty]
  exact chiFour_zero

/-- **The step at an odd diagonal entry** `a`: the factor `1 + i ^ a` and the Schur
complement of the first variable. -/
theorem gaussSumFour_succ_of_odd (N : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hN : ∀ i j, N i j = N j i) (ha : N 0 0 = 1 ∨ N 0 0 = 3) :
    gaussSumFour N = (1 + chiFour (N 0 0)) *
      gaussSumFour fun i j => N i.succ j.succ - N 0 0 * N i.succ 0 * N 0 j.succ := by
  rw [gaussSumFour, sum_cons_bool, gaussSumFour, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [boolFour_comp_cons, boolFour_comp_cons, quadFour_cons N hN, quadFour_cons N hN]
  have hQ := quadFour_sub_mul (fun i j : Fin n => N i.succ j.succ) (N 0 0)
    (fun i => N i.succ 0) (fun j => N 0 j.succ) fun i => boolFour (x i)
  have hs : ∑ i : Fin n, N i.succ 0 * boolFour (x i) =
      ∑ j : Fin n, N 0 j.succ * boolFour (x j) :=
    Finset.sum_congr rfl fun i _ => by rw [hN]
  rw [hs] at hQ
  rw [hQ]
  have h := one_add_chiFour_add_two_mul (N 0 0) (∑ j : Fin n, N 0 j.succ * boolFour (x j)) ha
  rw [boolFour_false, boolFour_true]
  simp only [mul_zero, zero_mul, zero_add, mul_one, one_mul]
  set QT := quadFour (fun i j : Fin n => N i.succ j.succ) fun i => boolFour (x i)
  set m := ∑ j : Fin n, N 0 j.succ * boolFour (x j)
  rw [sub_eq_add_neg, chiFour_add (N 0 0 + 2 * m) QT, chiFour_add QT]
  linear_combination (chiFour QT) * h

/-- **The step at a first row that is even off the diagonal**, with diagonal entry `a`: the
factor `1 + i ^ a` and the table of the other variables. -/
theorem gaussSumFour_succ_of_even (N : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hN : ∀ i j, N i j = N j i) (hr : ∀ j : Fin n, N 0 j.succ = 0 ∨ N 0 j.succ = 2) :
    gaussSumFour N = (1 + chiFour (N 0 0)) * gaussSumFour fun i j => N i.succ j.succ := by
  rw [gaussSumFour, sum_cons_bool, gaussSumFour, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [boolFour_comp_cons, boolFour_comp_cons, quadFour_cons N hN, quadFour_cons N hN]
  have h2 : (2 : Fin 4) * ∑ j : Fin n, N 0 j.succ * boolFour (x j) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases hr j with h | h <;> rw [h, ← mul_assoc]
    · rw [mul_zero, zero_mul]
    · rw [show (2 : Fin 4) * 2 = 0 by decide, zero_mul]
  rw [boolFour_false, boolFour_true]
  simp only [mul_zero, zero_mul, zero_add, mul_one, one_mul]
  rw [h2, add_zero, chiFour_add]
  ring

/-- The change of the Schur complement of a block of size two when the bit of its second
variable is set: the exponent that `JonesCounting.chiFour_pair` gives. -/
theorem two_mul_add_sub_schur : ∀ a b d w₁ w₂ : Fin 4, (a = 0 ∨ a = 2) →
    (b = 1 ∨ b = 3) →
    2 * w₂ + d - (a * d - 1) * (d * (w₁ + b) * (w₁ + b) - b * (w₁ + b) * (w₂ + d) -
        b * (w₂ + d) * (w₁ + b) + a * (w₂ + d) * (w₂ + d)) =
      -((a * d - 1) * (d * w₁ * w₁ - 2 * b * w₁ * w₂ + a * w₂ * w₂)) := by
  decide

/-- The form of the Schur complement of a block of size two. -/
theorem quadFour_schur_pair {ι : Type*} [Fintype ι] (T : ι → ι → Fin 4) (k a b d : Fin 4)
    (r s v : ι → Fin 4) :
    quadFour (fun i j => T i j - k * (d * r i * r j - b * r i * s j - b * s i * r j +
        a * s i * s j)) v =
      quadFour T v - k * (d * (∑ i, r i * v i) * (∑ i, r i * v i) -
        b * (∑ i, r i * v i) * (∑ i, s i * v i) - b * (∑ i, s i * v i) * (∑ i, r i * v i) +
        a * (∑ i, s i * v i) * (∑ i, s i * v i)) := by
  have h : (fun i j => T i j - k * (d * r i * r j - b * r i * s j - b * s i * r j +
      a * s i * s j)) = fun i j => T i j - (k * d) * r i * r j - (-(k * b)) * r i * s j -
        (-(k * b)) * s i * r j - (k * a) * s i * s j := by
    funext i j
    ring
  rw [h, quadFour_sub_mul, quadFour_sub_mul, quadFour_sub_mul, quadFour_sub_mul]
  ring

/-- The Gauss sum of a symmetric table with the sum over the first bit written out. -/
theorem gaussSumFour_succ (N : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hN : ∀ i j, N i j = N j i) :
    gaussSumFour N = ∑ x : Fin n → Bool,
      (chiFour (quadFour (fun i j => N i.succ j.succ) fun i => boolFour (x i)) +
        chiFour (N 0 0 + 2 * (∑ j, N 0 j.succ * boolFour (x j)) +
          quadFour (fun i j => N i.succ j.succ) fun i => boolFour (x i))) := by
  rw [gaussSumFour, sum_cons_bool]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [boolFour_comp_cons, boolFour_comp_cons, quadFour_cons N hN, quadFour_cons N hN]
  rw [boolFour_false, boolFour_true]
  simp only [mul_zero, zero_mul, zero_add, mul_one, one_mul]

/-- The sum over the first bit and over the bit of the odd entry, for an even diagonal entry
`a`: the unit times the two values of the character of the Schur complement. -/
theorem chiFour_pair_sum (a b d w₁ w₂ QT : Fin 4) (ha : a = 0 ∨ a = 2) (hb : b = 1 ∨ b = 3) :
    chiFour QT + chiFour (a + 2 * w₁ + QT) +
        (chiFour (QT + 2 * w₂ + d) + chiFour (a + 2 * (w₁ + b) + (QT + 2 * w₂ + d))) =
      (if a = 2 then chiFour d else 1) *
        (chiFour (QT - (a * d - 1) * (d * w₁ * w₁ - b * w₁ * w₂ - b * w₂ * w₁ + a * w₂ * w₂)) +
          chiFour (QT + 2 * w₂ + d - (a * d - 1) * (d * (w₁ + b) * (w₁ + b) -
            b * (w₁ + b) * (w₂ + d) - b * (w₂ + d) * (w₁ + b) + a * (w₂ + d) * (w₂ + d)))) := by
  have h1 := chiFour_pair a b d w₁ w₂ ha hb
  have h2 := two_mul_add_sub_schur a b d w₁ w₂ ha hb
  have e1 : QT + 2 * w₂ + d - (a * d - 1) * (d * (w₁ + b) * (w₁ + b) -
      b * (w₁ + b) * (w₂ + d) - b * (w₂ + d) * (w₁ + b) + a * (w₂ + d) * (w₂ + d)) =
      QT + -((a * d - 1) * (d * w₁ * w₁ - 2 * b * w₁ * w₂ + a * w₂ * w₂)) := by
    rw [← h2]
    ring
  have e2 : QT - (a * d - 1) * (d * w₁ * w₁ - b * w₁ * w₂ - b * w₂ * w₁ + a * w₂ * w₂) =
      QT + -((a * d - 1) * (d * w₁ * w₁ - 2 * b * w₁ * w₂ + a * w₂ * w₂)) := by
    ring
  have e3 : a + 2 * w₁ + QT = QT + (a + 2 * w₁) := by ring
  have e4 : QT + 2 * w₂ + d = QT + (d + 2 * w₂) := by ring
  have e5 : a + 2 * (w₁ + b) + (QT + 2 * w₂ + d) = QT + (a + d + 2 * b + 2 * w₁ + 2 * w₂) := by
    ring
  rw [e1, e2, e3, e5, e4, chiFour_add QT, chiFour_add QT, chiFour_add QT, chiFour_add QT]
  linear_combination (chiFour QT) * h1

/-- The sum over the other variables, for an even diagonal entry `a` and a first row `r` with
an odd entry at `q`: a unit times the Gauss sum of the Schur complement of the block of the
first variable and `q`, in which the variable `q` no longer occurs. -/
theorem sum_chiFour_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ι → Fin 4)
    (hT : ∀ i j, T i j = T j i) (r : ι → Fin 4) (a : Fin 4) (q : ι) (ha : a = 0 ∨ a = 2)
    (hb : r q = 1 ∨ r q = 3) :
    ∑ x : ι → Bool, (chiFour (quadFour T fun i => boolFour (x i)) +
        chiFour (a + 2 * (∑ j, r j * boolFour (x j)) + quadFour T fun i => boolFour (x i))) =
      (if a = 2 then chiFour (T q q) else 1) *
        ∑ x : ι → Bool, chiFour (quadFour (fun i j => T i j - (a * T q q - 1) *
          (T q q * r i * r j - r q * r i * T q j - r q * T q i * r j + a * T q i * T q j))
          fun i => boolFour (x i)) := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : GaussianInt) ≠ 0)
  rw [two_mul, ← two_sum_update _ q, mul_left_comm, two_mul (∑ x : ι → Bool, _),
    ← two_sum_update _ q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hvq : (fun i => boolFour (Function.update x q false i)) q = 0 := by
    change boolFour (Function.update x q false q) = 0
    rw [Function.update_self]
    rfl
  have hv1 : (fun i => boolFour (Function.update x q true i)) =
      Function.update (fun i => boolFour (Function.update x q false i)) q 1 := by
    funext i
    by_cases hi : i = q
    · subst hi
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, Function.update_of_ne hi]
  have hr1 : ∑ j, r j * boolFour (Function.update x q true j) =
      ∑ j, r j * boolFour (Function.update x q false j) + r q := by
    have h := sum_mul_update r (fun i => boolFour (Function.update x q false i)) q hvq
    rw [← hv1] at h
    exact h
  rw [hr1, hv1, quadFour_schur_pair, quadFour_schur_pair,
    quadFour_update T hT (fun i => boolFour (Function.update x q false i)) q hvq,
    sum_mul_update r (fun i => boolFour (Function.update x q false i)) q hvq,
    sum_mul_update (T q) (fun i => boolFour (Function.update x q false i)) q hvq]
  exact chiFour_pair_sum a (r q) (T q q) _ _ _ ha hb

/-- **The step at an even diagonal entry** `a` **whose row has an odd entry**, at `q`: the
factor `i ^ (N q q)` if `a = 2` and `1` if `a = 0`, and the Schur complement of the block of
the first variable and `q`, as a table of the other variables, `q` among them. -/
theorem gaussSumFour_succ_of_even_of_odd (N : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hN : ∀ i j, N i j = N j i) (ha : N 0 0 = 0 ∨ N 0 0 = 2) (q : Fin n)
    (hb : N 0 q.succ = 1 ∨ N 0 q.succ = 3) :
    gaussSumFour N = (if N 0 0 = 2 then chiFour (N q.succ q.succ) else 1) *
      gaussSumFour fun i j => N i.succ j.succ - (N 0 0 * N q.succ q.succ - 1) *
        (N q.succ q.succ * N 0 i.succ * N 0 j.succ - N 0 q.succ * N 0 i.succ * N q.succ j.succ -
          N 0 q.succ * N q.succ i.succ * N 0 j.succ +
            N 0 0 * N q.succ i.succ * N q.succ j.succ) := by
  have h := sum_chiFour_pair (fun i j => N i.succ j.succ) (fun i j => hN _ _)
    (fun j => N 0 j.succ) (N 0 0) q ha hb
  rw [gaussSumFour_succ N hN, gaussSumFour]
  exact h


/-! ### The elimination on tables -/

/-- Whether a residue modulo 4 is odd. -/
def oddFour (a : Fin 4) : Bool :=
  decide (a = 1 ∨ a = 3)

/-- A residue that is odd is `1` or `3`. -/
theorem oddFour_eq_true : ∀ {a : Fin 4}, oddFour a = true → a = 1 ∨ a = 3 := by
  decide

/-- A residue that is not odd is `0` or `2`. -/
theorem oddFour_eq_false : ∀ {a : Fin 4}, oddFour a = false → a = 0 ∨ a = 2 := by
  decide

/-- The member of the list `l` at the place of the first odd member of the list `r`, or the
value `d` when there is none. -/
def pickOdd {α : Type} (r : List (Fin 4)) (l : List α) (d : α) : α :=
  ((((l.zip r).filter fun p => oddFour p.2).head?).getD (d, 0)).1

/-- On lists of values, `JonesCounting.pickOdd` reads every list at one and the same place `q`,
at which the first list is odd, or gives the default value when the first list has no odd
member. -/
theorem exists_pickOdd_ofFn (ρ : Fin n → Fin 4) :
    ∃ q : Option (Fin n), (∀ q', q = some q' → oddFour (ρ q') = true) ∧
      (q = none → ∀ j, oddFour (ρ j) = false) ∧
      ∀ (α : Type) (l : Fin n → α) (d : α),
        pickOdd (List.ofFn ρ) (List.ofFn l) d = q.elim d l := by
  induction n with
  | zero => exact ⟨none, fun _ h => (nomatch h), fun _ j => j.elim0, fun α l d => rfl⟩
  | succ n ih =>
    cases h : oddFour (ρ 0) with
    | true =>
      refine ⟨some 0, fun q' hq' => ?_, fun h' => (nomatch h'), fun α l d => ?_⟩
      · cases hq'
        exact h
      · unfold pickOdd
        rw [List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons, List.filter_cons_of_pos
          (p := fun p : α × Fin 4 => oddFour p.2) (a := (l 0, ρ 0)) h]
        rfl
    | false =>
      obtain ⟨q, hq₁, hq₂, hq₃⟩ := ih fun j => ρ j.succ
      refine ⟨q.map Fin.succ, fun q' hq' => ?_, fun h' j => ?_, fun α l d => ?_⟩
      · obtain ⟨q₀, hq₀, rfl⟩ := Option.map_eq_some_iff.1 hq'
        exact hq₁ q₀ hq₀
      · refine Fin.cases h (fun j => ?_) j
        exact hq₂ (Option.map_eq_none_iff.1 h') j
      · have := hq₃ α (fun j => l j.succ) d
        unfold pickOdd at this ⊢
        rw [List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons,
          List.filter_cons_of_neg (p := fun p : α × Fin 4 => oddFour p.2) (a := (l 0, ρ 0))
            fun h' => Bool.false_ne_true (h.symm.trans h'), this]
        cases q <;> rfl

/-- A product `i ^ u * (1 + i) ^ k` of a unit and a power of `1 + i`, or zero, written by a
truth value, which says whether it is not zero, the residue `u` modulo 4 and a list of `k`
units. -/
def codeVal (c : Bool × Fin 4 × List Unit) : GaussianInt :=
  if c.1 then chiFour c.2.1 * (⟨1, 1⟩ : GaussianInt) ^ c.2.2.length else 0

/-- The product of two Gaussian integers written as in `JonesCounting.codeVal`. -/
def codeMul (c c' : Bool × Fin 4 × List Unit) : Bool × Fin 4 × List Unit :=
  (c.1 && c'.1, c.2.1 + c'.2.1, c.2.2 ++ c'.2.2)

/-- The product of two codes writes the product of the Gaussian integers. -/
theorem codeVal_codeMul (c c' : Bool × Fin 4 × List Unit) :
    codeVal (codeMul c c') = codeVal c * codeVal c' := by
  obtain ⟨b, u, l⟩ := c
  obtain ⟨b', u', l'⟩ := c'
  unfold codeVal codeMul
  cases b <;> cases b' <;>
    simp only [Bool.and_self, Bool.and_false, Bool.and_true, Bool.false_eq_true, if_false,
      if_true, mul_zero, zero_mul, chiFour_add, List.length_append, pow_add]
  ring

/-- The code of `1 + i ^ a`. -/
def oneAddChiCode (a : Fin 4) : Bool × Fin 4 × List Unit :=
  if a = 0 then (true, 3, [(), ()]) else if a = 1 then (true, 0, [()])
  else if a = 2 then (false, 0, []) else (true, 3, [()])

/-- The code of `1 + i ^ a` writes it. -/
theorem codeVal_oneAddChiCode : ∀ a : Fin 4, codeVal (oneAddChiCode a) = 1 + chiFour a := by
  decide

/-- The new entry of a table after one step of the elimination. The first argument holds the
first diagonal entry `a`, the first odd entry `b` of the rest of the first row (or `0`) and the
diagonal entry `d` at its place; the second argument the first entry `c` of the row and its
entry `e` at that place; the third argument the old entry `x` and the entries `y`, `z` above it
in the first row and in the row of that place. -/
def stepEntry (abd : Fin 4 × Fin 4 × Fin 4) (ce : Fin 4 × Fin 4) (xyz : Fin 4 × Fin 4 × Fin 4) :
    Fin 4 :=
  if oddFour abd.1 then xyz.1 - abd.1 * ce.1 * xyz.2.1
  else if oddFour abd.2.1 then
    xyz.1 - (abd.1 * abd.2.2 - 1) * (abd.2.2 * ce.1 * xyz.2.1 - abd.2.1 * ce.1 * xyz.2.2 -
      abd.2.1 * ce.2 * xyz.2.1 + abd.1 * ce.2 * xyz.2.2)
  else xyz.1

/-- The factor of the Gauss sum that one step of the elimination takes out. -/
def stepFactor (abd : Fin 4 × Fin 4 × Fin 4) : Bool × Fin 4 × List Unit :=
  if oddFour abd.1 then oneAddChiCode abd.1
  else if oddFour abd.2.1 then (true, if abd.1 = 2 then abd.2.2 else 0, [])
  else oneAddChiCode abd.1

/-- One step of the elimination on a table of residues modulo 4, given by the list of its
rows: the table of the other variables and the factor taken out. -/
def gaussFourStep (T : List (List (Fin 4))) : List (List (Fin 4)) × Bool × Fin 4 × List Unit :=
  let r := (T.head?.getD []).tail
  let rq := (pickOdd r T.tail (T.head?.getD [])).tail
  let abd := ((T.head?.getD []).head?.getD 0, pickOdd r r 0, pickOdd r rq 0)
  (T.tail.map fun row => List.zipWith
      (fun x yz => stepEntry abd (row.head?.getD 0, pickOdd r row.tail 0) (x, yz))
      row.tail (r.zip rq),
    stepFactor abd)

/-- One step of the elimination on the list of the rows of a table, in terms of the entries:
`q` is the place of the first odd entry of the first row after the diagonal, if any. -/
theorem gaussFourStep_ofFn (N : Fin (n + 1) → Fin (n + 1) → Fin 4) :
    ∃ q : Option (Fin n), (∀ q', q = some q' → oddFour (N 0 q'.succ) = true) ∧
      (q = none → ∀ j : Fin n, oddFour (N 0 j.succ) = false) ∧
      gaussFourStep (List.ofFn fun i => List.ofFn (N i)) =
        (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
          stepEntry (N 0 0, q.elim 0 fun q => N 0 q.succ, q.elim 0 fun q => N q.succ q.succ)
            (N i.succ 0, q.elim 0 fun q => N i.succ q.succ)
            (N i.succ j.succ, N 0 j.succ, q.elim (N 0 j.succ) fun q => N q.succ j.succ),
          stepFactor (N 0 0, q.elim 0 fun q => N 0 q.succ, q.elim 0 fun q => N q.succ q.succ)) := by
  obtain ⟨q, hq₁, hq₂, hq₃⟩ := exists_pickOdd_ofFn fun j => N 0 j.succ
  refine ⟨q, hq₁, hq₂, ?_⟩
  have h₁ : (List.ofFn fun i => List.ofFn (N i)).head?.getD [] = List.ofFn (N 0) := by
    rw [List.ofFn_succ]
    rfl
  have h₂ : (List.ofFn fun i => List.ofFn (N i)).tail =
      List.ofFn fun i : Fin n => List.ofFn (N i.succ) := by
    rw [List.ofFn_succ]
    rfl
  have h₃ : ∀ i, (List.ofFn (N i)).tail = List.ofFn fun j : Fin n => N i j.succ := by
    intro i
    rw [List.ofFn_succ]
    rfl
  have h₄ : ∀ i, (List.ofFn (N i)).head?.getD 0 = N i 0 := by
    intro i
    rw [List.ofFn_succ]
    rfl
  unfold gaussFourStep
  cases q <;>
    simp only [h₁, h₂, h₃, h₄, hq₃, List.map_ofFn, List.zip_eq_zipWith, zipWith_ofFn,
      Function.comp_def, Option.elim_none, Option.elim_some]

/-- **One step of the elimination.** On the list of the rows of a symmetric table in `n + 1`
variables, a step gives the rows of a symmetric table in `n` variables and a code, and the Gauss
sum of the table is the Gaussian integer of the code times the Gauss sum of the new table. -/
theorem exists_gaussFourStep_eq (N : Fin (n + 1) → Fin (n + 1) → Fin 4)
    (hN : ∀ i j, N i j = N j i) :
    ∃ (N' : Fin n → Fin n → Fin 4) (c : Bool × Fin 4 × List Unit), (∀ i j, N' i j = N' j i) ∧
      gaussFourStep (List.ofFn fun i => List.ofFn (N i)) =
        (List.ofFn fun i => List.ofFn (N' i), c) ∧
      gaussSumFour N = codeVal c * gaussSumFour N' := by
  obtain ⟨q, hq₁, hq₂, hstep⟩ := gaussFourStep_ofFn N
  refine ⟨_, _, ?_, hstep, ?_⟩
  · intro i j
    have e₁ := hN i.succ j.succ
    have e₂ := hN i.succ 0
    have e₃ := hN 0 j.succ
    cases h : oddFour (N 0 0) with
    | true =>
      simp only [stepEntry, h, if_true]
      rw [e₁, e₂, e₃]
      ring
    | false =>
      cases q with
      | none =>
        simp only [stepEntry, h, Option.elim_none, show oddFour 0 = false from rfl,
          Bool.false_eq_true, if_false]
        exact e₁
      | some q =>
        have e₄ := hN i.succ q.succ
        have e₅ := hN q.succ j.succ
        simp only [stepEntry, h, Option.elim_some, hq₁ q rfl, Bool.false_eq_true, if_false,
          if_true]
        rw [e₁, e₂, e₃, e₄, e₅]
        ring
  · cases h : oddFour (N 0 0) with
    | true =>
      simp only [stepEntry, stepFactor, h, if_true, codeVal_oneAddChiCode]
      exact gaussSumFour_succ_of_odd N hN (oddFour_eq_true h)
    | false =>
      cases q with
      | none =>
        simp only [stepEntry, stepFactor, h, Option.elim_none, show oddFour 0 = false from rfl,
          Bool.false_eq_true, if_false, codeVal_oneAddChiCode]
        exact gaussSumFour_succ_of_even N hN fun j => oddFour_eq_false (hq₂ rfl j)
      | some q =>
        simp only [stepEntry, stepFactor, h, Option.elim_some, hq₁ q rfl, Bool.false_eq_true,
          if_false, if_true]
        have h₃ := gaussSumFour_succ_of_even_of_odd N hN (oddFour_eq_false h) q
          (oddFour_eq_true (hq₁ q rfl))
        have hc : codeVal (true, if N 0 0 = 2 then N q.succ q.succ else 0, []) =
            if N 0 0 = 2 then chiFour (N q.succ q.succ) else 1 := by
          unfold codeVal
          by_cases h2 : N 0 0 = 2
          · simp only [h2, if_true, List.length_nil, pow_zero, mul_one]
          · simp only [h2, if_false, if_true, List.length_nil, pow_zero, mul_one, chiFour_zero]
        rw [hc, h₃]
        congr 2
        funext i j
        rw [hN i.succ 0, hN i.succ q.succ]

/-- One round of the elimination: the table of the other variables and the product of the
factors taken out so far. -/
def gaussFourRound (s : List (List (Fin 4)) × Bool × Fin 4 × List Unit) :
    List (List (Fin 4)) × Bool × Fin 4 × List Unit :=
  ((gaussFourStep s.1).1, codeMul s.2 (gaussFourStep s.1).2)

/-- The Gauss sum of a symmetric table of residues modulo 4, given by the list of its rows, as
a product `i ^ u * (1 + i) ^ k` or zero, written as in `JonesCounting.codeVal`: one round of
the elimination for each row. -/
def gaussFour (T : List (List (Fin 4))) : Bool × Fin 4 × List Unit :=
  (gaussFourRound^[T.length] (T, true, 0, [])).2

/-- After `n` rounds on the list of the rows of a symmetric table in `n` variables, the code
writes the Gaussian integer of the code before times the Gauss sum of the table. -/
theorem codeVal_iterate_gaussFourRound : ∀ (n : ℕ) (N : Fin n → Fin n → Fin 4),
    (∀ i j, N i j = N j i) → ∀ c : Bool × Fin 4 × List Unit,
      codeVal (gaussFourRound^[n] (List.ofFn fun i => List.ofFn (N i), c)).2 =
        codeVal c * gaussSumFour N
  | 0, N, _, c => by rw [Function.iterate_zero, id, gaussSumFour_zero, mul_one]
  | n + 1, N, hN, c => by
    obtain ⟨N', c', hN', hstep, hsum⟩ := exists_gaussFourStep_eq N hN
    have h : gaussFourRound (List.ofFn fun i => List.ofFn (N i), c) =
        (List.ofFn fun i => List.ofFn (N' i), codeMul c c') := by
      unfold gaussFourRound
      rw [hstep]
    rw [Function.iterate_succ_apply, h, codeVal_iterate_gaussFourRound n N' hN', codeVal_codeMul,
      hsum, mul_assoc]

/-- The elimination computes the Gauss sum of a symmetric table. -/
theorem codeVal_gaussFour (N : Fin n → Fin n → Fin 4) (hN : ∀ i j, N i j = N j i) :
    codeVal (gaussFour (List.ofFn fun i => List.ofFn (N i))) = gaussSumFour N := by
  unfold gaussFour
  rw [List.length_ofFn, codeVal_iterate_gaussFourRound n N hN]
  exact one_mul _

/-- The form at a vector of bits is the sum of the entries at the pairs of bits that are both
set. -/
theorem quadFour_boolFour (N : Fin n → Fin n → Fin 4) (x : Fin n → Bool) :
    quadFour N (fun i => boolFour (x i)) =
      ((∑ i, ∑ j, if x i = true ∧ x j = true then (N i j : ℕ) else 0 : ℕ) : Fin 4) := by
  unfold quadFour
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change boolFour (x i) * N i j * boolFour (x j) = _
  cases x i <;> cases x j <;> simp [boolFour]

/-- **The Gauss sum of a quadratic form with values in the integers modulo four.** In a
commutative ring with a square root `ι` of `-1`, the sum over the vectors `x` of `n` bits of
`ι ^ (xᵀ N x)`, for a symmetric table `N` of numbers below `4`, is the value that
`JonesCounting.gaussFour` gives on the list of the rows of the table: zero, or
`ι ^ u * (1 + ι) ^ e` for the number `u` and the list of `e` units. -/
theorem sum_pow_eq_gaussFour {R : Type*} [CommRing R] {ι : R} (hι : ι ^ 2 = -1)
    (N : Fin n → Fin n → Fin 4) (hN : ∀ i j, N i j = N j i) :
    ∑ x : Fin n → Bool, ι ^ (∑ i, ∑ j, if x i = true ∧ x j = true then (N i j : ℕ) else 0) =
      if (gaussFour (List.ofFn fun i => List.ofFn (N i))).1 = true then
        ι ^ ((gaussFour (List.ofFn fun i => List.ofFn (N i))).2.1 : ℕ) *
          (1 + ι) ^ (gaussFour (List.ofFn fun i => List.ofFn (N i))).2.2.length
      else 0 := by
  have hι' : ι * ι = ((-1 : ℤ) : R) := by rw [← pow_two, hι, Int.cast_neg, Int.cast_one]
  have h4 : ι ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hι, neg_one_sq]
  have hχ : ∀ a : Fin 4, Zsqrtd.lift ⟨ι, hι'⟩ (chiFour a) = ι ^ (a : ℕ) := by
    intro a
    unfold chiFour
    rw [map_pow]
    congr 1
    simp
  have h := congrArg (Zsqrtd.lift ⟨ι, hι'⟩) (codeVal_gaussFour N hN)
  unfold codeVal gaussSumFour at h
  rw [apply_ite (Zsqrtd.lift ⟨ι, hι'⟩), map_mul, map_pow, map_zero, hχ, map_sum] at h
  have h11 : Zsqrtd.lift ⟨ι, hι'⟩ (⟨1, 1⟩ : GaussianInt) = 1 + ι := by simp
  rw [h11] at h
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hχ, quadFour_boolFour, Fin.val_natCast]
  exact pow_eq_pow_mod _ h4

/-- **The Gauss sum of a quadratic form with values in the integers modulo four**, for the
form written with a matrix: in a commutative ring with a square root `ι` of `-1`, the sum over
the vectors `y` of `n` bits of `ι ^ (yᵀ M y)`, for the matrix `M` over the integers modulo `4`
of a symmetric table `T` of numbers below `4`, is the value that `JonesCounting.gaussFour`
gives on the list of the rows of the table. -/
theorem sum_pow_dotProduct_eq_gaussFour {R : Type*} [CommRing R] {ι : R} (hι : ι ^ 2 = -1)
    (T : Fin n → Fin n → Fin 4) (hT : ∀ i j, T i j = T j i) :
    ∑ y : Fin n → Bool,
        ι ^ ((fun i => if y i then (1 : ZMod 4) else 0) ⬝ᵥ
          (Matrix.of fun i j => ((T i j : ℕ) : ZMod 4)) *ᵥ
            fun i => if y i then (1 : ZMod 4) else 0).val =
      if (gaussFour (List.ofFn fun i => List.ofFn (T i))).1 = true then
        ι ^ ((gaussFour (List.ofFn fun i => List.ofFn (T i))).2.1 : ℕ) *
          (1 + ι) ^ (gaussFour (List.ofFn fun i => List.ofFn (T i))).2.2.length
      else 0 := by
  have h4 : ι ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hι, neg_one_sq]
  rw [← sum_pow_eq_gaussFour hι T hT]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : (fun i => if y i then (1 : ZMod 4) else 0) ⬝ᵥ
      (Matrix.of fun i j => ((T i j : ℕ) : ZMod 4)) *ᵥ
        (fun i => if y i then (1 : ZMod 4) else 0) =
      ((∑ i, ∑ j, if y i = true ∧ y j = true then (T i j : ℕ) else 0 : ℕ) : ZMod 4) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    cases y i <;> cases y j <;> simp
  rw [h, ZMod.val_natCast]
  exact (pow_eq_pow_mod _ h4).symm

end JonesCounting
