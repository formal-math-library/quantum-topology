/-
Evaluation of the Jones polynomial of the closure of a braid word.
-/
import Canon.Lemmas.ColoredJones.JonesPolynomial

/-!
# Evaluation of the Jones polynomial of a closed braid

The Jones polynomial of the closure of a braid word is the broken quantum trace of the operator
of the word on the tensor power of the two-dimensional representation of quantum `sl₂`
(`ColoredJones.normalized_two_eq_jonesAt`, `ColoredJones.normalized_eq_brokenTrace`).  This file
evaluates that trace by a computation on lists of integers, which the kernel can carry out for
a given word, and proves that the result is the Jones polynomial.

A vector of the tensor power, with coefficients that are polynomials in `y = T²`, is kept as a
binary tree (`Braid.JonesEval.PT`): the two branches at depth `k` belong to the two basis vectors
of the `k`-th tensor factor, a leaf holds the list of coefficients of a polynomial, and a branch
that is zero is not stored.  A letter of the word acts on a row vector by the braiding operator
at two neighbouring tensor factors, up to a power of `T` that is collected separately
(`Braid.JonesEval.app`).

## Main definitions

* `Braid.JonesEval.coeffs m w`: the list of coefficients computed from the word `w` on `m`
  strands, whose letters are given by the numbers of their generators.
* `Braid.JonesEval.toLaurent s l`: the Laurent polynomial `(-T) ^ s * ∑ j, l[j] * (-T) ^ j`.

## Main results

* `Braid.JonesEval.brokenTrace_two_eq`, `Braid.normalized_two_eq`: the broken quantum trace and
  the coloured Jones polynomial of a word for the colour `2` in terms of the computed list.
* `Braid.jones_closureDiagram_eq`: the Jones polynomial of the closure diagram of a word `w` on
  `n + 1` strands with `p` positive and `q` negative letters is
  `toLaurent (p - 3 * q - n) (coeffs (n + 1) w)`.
* `Braid.jones_closureDiagram_eq_of_normalized`, `Braid.jones_closureDiagram_eq_pow`: the Jones
  polynomial of the closure diagram from the coloured Jones polynomial of the word for the
  colour `2`; the substitution of `-T²` for the variable is injective
  (`Braid.JonesEval.substNegSq_injective`).

For an explicit word the list `coeffs (n + 1) w` is found by `decide +kernel`: on eight strands
and forty letters the kernel needs less than a minute.
-/

open LaurentPolynomial

namespace Braid

namespace JonesEval

/-! ### Polynomials as lists of coefficients -/

/-- The sum of two polynomials given by their lists of coefficients. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- The negative of a polynomial given by its list of coefficients. -/
def pneg : List ℤ → List ℤ
  | [] => []
  | a :: p => (-a) :: pneg p

/-- The product of a polynomial, given by its list of coefficients, and the `k`-th power of the
variable.  The empty list, which stands for zero, is kept. -/
def pshift (k : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: p => List.replicate k 0 ++ a :: p

section Interp

variable {R : Type*} [CommRing R] (y : R)

/-- The value at `y` of the polynomial with the list of coefficients `p`, the constant
coefficient first. -/
def interp : List ℤ → R
  | [] => 0
  | a :: p => (a : R) + y * interp p

/-- The empty list stands for the zero polynomial. -/
@[simp]
theorem interp_nil : interp y [] = 0 :=
  rfl

/-- The value of a polynomial in terms of its constant coefficient and the other coefficients. -/
@[simp]
theorem interp_cons (a : ℤ) (p : List ℤ) : interp y (a :: p) = a + y * interp y p :=
  rfl

/-- The value of a sum of two lists of coefficients is the sum of their values. -/
theorem interp_padd (p q : List ℤ) : interp y (padd p q) = interp y p + interp y q := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons a p ih =>
    cases q with
    | nil => simp [padd]
    | cons b q =>
      simp only [padd, interp_cons, ih, Int.cast_add]
      ring

/-- The value of the negative of a list of coefficients is the negative of its value. -/
theorem interp_pneg (p : List ℤ) : interp y (pneg p) = -interp y p := by
  induction p with
  | nil => simp [pneg]
  | cons a p ih =>
    simp only [pneg, interp_cons, ih, Int.cast_neg]
    ring

/-- Zeros in front of a list of coefficients multiply the value by a power of the variable. -/
theorem interp_replicate_append (k : ℕ) (p : List ℤ) :
    interp y (List.replicate k 0 ++ p) = y ^ k * interp y p := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, interp_cons, ih, Int.cast_zero, pow_succ]
    ring

/-- The value of a shifted list of coefficients is its value times a power of the variable. -/
theorem interp_pshift (k : ℕ) (p : List ℤ) : interp y (pshift k p) = y ^ k * interp y p := by
  cases p with
  | nil => simp [pshift]
  | cons a p => exact interp_replicate_append y k (a :: p)

/-- A ring homomorphism carries the value of a list of coefficients at `y` to its value at the
image of `y`. -/
theorem map_interp {S : Type*} [CommRing S] (f : R →+* S) (p : List ℤ) :
    f (interp y p) = interp (f y) p := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih]

/-- The value of the sum of a list of lists of coefficients is the sum of their values. -/
theorem interp_foldr_padd (L : List (List ℤ)) :
    interp y (L.foldr padd []) = (L.map (interp y)).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [interp_padd, ih]

end Interp

/-! ### Vectors of the tensor power as trees -/

/-- A vector of a tensor power of the two-dimensional space whose coefficients are polynomials
given by lists of coefficients: `zero` is the zero vector, a leaf is a coefficient, and the two
branches of a node belong to the two basis vectors of the first tensor factor. -/
inductive PT where
  /-- The zero vector, of any tensor power. -/
  | zero : PT
  /-- A coefficient. -/
  | leaf : List ℤ → PT
  /-- The vector whose parts with first basis vector `e₀` and `e₁` are the two trees. -/
  | node : PT → PT → PT

namespace PT

/-- The part of a vector whose first basis vector is `e₀`. -/
def left : PT → PT
  | zero => zero
  | leaf p => leaf p
  | node l _ => l

/-- The part of a vector whose first basis vector is `e₁`. -/
def right : PT → PT
  | zero => zero
  | leaf p => leaf p
  | node _ r => r

/-- The vector with the given two parts; two zero parts give the zero vector. -/
def mk : PT → PT → PT
  | zero, zero => zero
  | l, r => node l r

/-- The coefficient of a vector at the basis vector whose `j`-th tensor factor is `e₁` if
`f (k + j)` holds and `e₀` otherwise, for a tree read from the depth `k`. -/
def getAt (f : ℕ → Bool) : PT → ℕ → List ℤ
  | zero, _ => []
  | leaf p, _ => p
  | node l r, k => bif f k then getAt f r (k + 1) else getAt f l (k + 1)

/-- The sum of a coefficient, added at every leaf, and a vector. -/
def addLeaf (p : List ℤ) : PT → PT
  | zero => leaf p
  | leaf q => leaf (padd p q)
  | node c d => node (addLeaf p c) (addLeaf p d)

/-- The sum of two vectors. -/
def add : PT → PT → PT
  | zero, t => t
  | leaf p, t => addLeaf p t
  | node a b, zero => node a b
  | node a b, leaf q => node (add a (leaf q)) (add b (leaf q))
  | node a b, node c d => node (add a c) (add b d)

/-- The negative of a vector. -/
def neg : PT → PT
  | zero => zero
  | leaf p => leaf (pneg p)
  | node l r => node (neg l) (neg r)

/-- The product of a vector and the `j`-th power of the variable. -/
def shift (j : ℕ) : PT → PT
  | zero => zero
  | leaf p => leaf (pshift j p)
  | node l r => node (shift j l) (shift j r)

/-- The action of a letter on the first two tensor factors of a row vector: the braiding
operator of the two-dimensional representation times `T`, for a generator, and its inverse
times `T³`, for the inverse of a generator, with `y = T²`. -/
def appTop (pos : Bool) (t : PT) : PT :=
  bif pos then
    mk (mk t.left.left (shift 1 t.right.left))
      (mk (add (shift 1 t.left.right) (add t.right.left (neg (shift 2 t.right.left))))
        t.right.right)
  else
    mk (mk (shift 2 t.left.left)
        (add (shift 1 t.right.left) (add (shift 2 t.left.right) (neg t.left.right))))
      (mk (shift 1 t.left.right) (shift 2 t.right.right))

/-- The action of a letter on the tensor factors `i` and `i + 1` of a row vector. -/
def app (pos : Bool) : ℕ → PT → PT
  | 0, t => appTop pos t
  | _ + 1, zero => zero
  | i + 1, leaf p => mk (app pos i (leaf p)) (app pos i (leaf p))
  | i + 1, node l r => mk (app pos i l) (app pos i r)

/-- The basis vector whose `j`-th tensor factor, for `j < n`, is `e₁` if `f (k + j)` holds and
`e₀` otherwise. -/
def basisAt (f : ℕ → Bool) : ℕ → ℕ → PT
  | _, 0 => leaf [1]
  | k, n + 1 => bif f k then node zero (basisAt f (k + 1) n) else node (basisAt f (k + 1) n) zero

/-- The empty list is a right zero of the sum of lists of coefficients. -/
theorem padd_nil (p : List ℤ) : padd p [] = p := by
  cases p <;> rfl

/-- The coefficient read from the depth `k` depends only on the values of the function at
the places from `k` on. -/
theorem getAt_congr {f g : ℕ → Bool} (t : PT) (k : ℕ) (h : ∀ j, k ≤ j → f j = g j) :
    getAt f t k = getAt g t k := by
  induction t generalizing k with
  | zero => rfl
  | leaf p => rfl
  | node l r ihl ihr =>
    simp only [getAt]
    rw [h k le_rfl, ihl (k + 1) fun j hj => h j (by omega),
      ihr (k + 1) fun j hj => h j (by omega)]

/-- A coefficient at a basis vector whose first tensor factor is `e₀` is a coefficient of the
left part. -/
theorem getAt_left (f : ℕ → Bool) (t : PT) (k : ℕ) (h : f k = false) :
    getAt f t k = getAt f t.left (k + 1) := by
  cases t with
  | zero => rfl
  | leaf p => rfl
  | node l r => simp [getAt, left, h]

/-- A coefficient at a basis vector whose first tensor factor is `e₁` is a coefficient of the
right part. -/
theorem getAt_right (f : ℕ → Bool) (t : PT) (k : ℕ) (h : f k = true) :
    getAt f t k = getAt f t.right (k + 1) := by
  cases t with
  | zero => rfl
  | leaf p => rfl
  | node l r => simp [getAt, right, h]

/-- The coefficients of a vector with two given parts. -/
theorem getAt_mk (f : ℕ → Bool) (l r : PT) (k : ℕ) :
    getAt f (mk l r) k = bif f k then getAt f r (k + 1) else getAt f l (k + 1) := by
  cases l <;> cases r <;> cases h : f k <;> simp [mk, getAt, h]

/-- The coefficients of the sum of a coefficient and a vector. -/
theorem getAt_addLeaf (f : ℕ → Bool) (p : List ℤ) (t : PT) (k : ℕ) :
    getAt f (addLeaf p t) k = padd p (getAt f t k) := by
  induction t generalizing k with
  | zero => simp [addLeaf, getAt, padd_nil]
  | leaf q => rfl
  | node c d ihc ihd =>
    simp only [addLeaf, getAt, ihc, ihd]
    cases f k <;> rfl

/-- The coefficients of a sum of two vectors are the sums of their coefficients. -/
theorem getAt_add (f : ℕ → Bool) (s t : PT) (k : ℕ) :
    getAt f (add s t) k = padd (getAt f s k) (getAt f t k) := by
  induction s generalizing t k with
  | zero => simp [add, getAt, padd]
  | leaf p => simp [add, getAt, getAt_addLeaf]
  | node a b iha ihb =>
    cases t with
    | zero => simp [add, getAt, padd_nil]
    | leaf q =>
      simp only [add, getAt, iha, ihb]
      cases f k <;> rfl
    | node c d =>
      simp only [add, getAt, iha, ihb]
      cases f k <;> rfl

/-- The coefficients of the negative of a vector are the negatives of its coefficients. -/
theorem getAt_neg (f : ℕ → Bool) (t : PT) (k : ℕ) :
    getAt f (neg t) k = pneg (getAt f t k) := by
  induction t generalizing k with
  | zero => rfl
  | leaf p => rfl
  | node l r ihl ihr =>
    simp only [neg, getAt, ihl, ihr]
    cases f k <;> rfl

/-- The coefficients of a shifted vector are its coefficients, shifted. -/
theorem getAt_shift (f : ℕ → Bool) (j : ℕ) (t : PT) (k : ℕ) :
    getAt f (shift j t) k = pshift j (getAt f t k) := by
  induction t generalizing k with
  | zero => rfl
  | leaf p => rfl
  | node l r ihl ihr =>
    simp only [shift, getAt, ihl, ihr]
    cases f k <;> rfl

/-- The function `f` with the values `c` and `d` at the places `k` and `k + 1`. -/
def upd (f : ℕ → Bool) (k : ℕ) (c d : Bool) : ℕ → Bool :=
  Function.update (Function.update f k c) (k + 1) d

/-- The part of a vector whose first basis vector is `e₁` if `b` holds and `e₀` otherwise. -/
def child (b : Bool) (t : PT) : PT :=
  bif b then t.right else t.left

/-- The coefficient at a basis vector with given first two tensor factors is a coefficient of
the corresponding part of a part of the vector. -/
theorem getAt_upd (f : ℕ → Bool) (t : PT) (k : ℕ) (c d : Bool) :
    getAt (upd f k c d) t k = getAt f (child d (child c t)) (k + 2) := by
  have h0 : upd f k c d k = c := by
    simp [upd]
  have h1 : upd f k c d (k + 1) = d := by simp [upd]
  have h2 : getAt (upd f k c d) (child d (child c t)) (k + 2) =
      getAt f (child d (child c t)) (k + 2) :=
    getAt_congr _ _ fun j hj => by
      simp [upd, Function.update_of_ne (show j ≠ k + 1 by omega),
        Function.update_of_ne (show j ≠ k by omega)]
  rw [← h2]
  cases c <;> cases d
  · rw [getAt_left _ t k h0, getAt_left _ _ (k + 1) h1]; rfl
  · rw [getAt_left _ t k h0, getAt_right _ _ (k + 1) h1]; rfl
  · rw [getAt_right _ t k h0, getAt_left _ _ (k + 1) h1]; rfl
  · rw [getAt_right _ t k h0, getAt_right _ _ (k + 1) h1]; rfl

/-- The coefficient of the image of a row vector under a letter, at a basis vector with the
tensor factors `b0` and `b1` at the two places of the letter, in terms of the coefficients `G c d`
of the vector at the basis vectors with the factors `c` and `d` at these places. -/
def mix (pos b0 b1 : Bool) (G : Bool → Bool → List ℤ) : List ℤ :=
  match pos, b0, b1 with
  | true, false, false => G false false
  | true, false, true => pshift 1 (G true false)
  | true, true, false =>
    padd (pshift 1 (G false true)) (padd (G true false) (pneg (pshift 2 (G true false))))
  | true, true, true => G true true
  | false, false, false => pshift 2 (G false false)
  | false, false, true =>
    padd (pshift 1 (G true false)) (padd (pshift 2 (G false true)) (pneg (G false true)))
  | false, true, false => pshift 1 (G false true)
  | false, true, true => pshift 2 (G true true)

/-- The zero vector is carried to the zero vector by a letter. -/
theorem mix_nil (pos b0 b1 : Bool) : mix pos b0 b1 (fun _ _ => []) = [] := by
  cases pos <;> cases b0 <;> cases b1 <;> rfl

/-- The coefficients of the image of a row vector under a letter at the first two tensor
factors, in terms of the coefficients of the vector. -/
theorem getAt_appTop (f : ℕ → Bool) (pos : Bool) (t : PT) (k : ℕ) :
    getAt f (appTop pos t) k =
      mix pos (f k) (f (k + 1)) fun c d => getAt (upd f k c d) t k := by
  simp only [getAt_upd]
  cases pos <;> cases h0 : f k <;> cases h1 : f (k + 1) <;>
    simp [appTop, getAt_mk, h0, h1, mix, getAt_add, getAt_neg, getAt_shift, child]

/-- The coefficients of the image of a row vector under a letter at the tensor factors `i` and
`i + 1`, in terms of the coefficients of the vector. -/
theorem getAt_app (f : ℕ → Bool) (pos : Bool) (i : ℕ) (t : PT) (k : ℕ) :
    getAt f (app pos i t) k =
      mix pos (f (k + i)) (f (k + i + 1)) fun c d => getAt (upd f (k + i) c d) t k := by
  induction i generalizing t k with
  | zero => exact getAt_appTop f pos t k
  | succ i ih =>
    have e1 : k + 1 + i = k + (i + 1) := by omega
    have hk : ∀ c d, upd f (k + (i + 1)) c d k = f k := fun c d => by
      simp [upd, Function.update_of_ne (show k ≠ k + (i + 1) + 1 by omega)]
    cases t with
    | zero => simp [app, getAt, mix_nil]
    | leaf p =>
      simp only [app, getAt_mk, ih, getAt, e1]
      cases f k <;> rfl
    | node l r =>
      simp only [app, getAt_mk, ih, getAt, e1, hk]
      cases f k <;> rfl

/-- The coefficients of a basis vector: `1` at the basis vector itself and `0` elsewhere. -/
theorem getAt_basisAt (f g : ℕ → Bool) (k n : ℕ) :
    getAt g (basisAt f k n) k = if ∀ j, k ≤ j → j < k + n → g j = f j then [1] else [] := by
  induction n generalizing k with
  | zero =>
    rw [if_pos fun j h1 h2 => absurd h2 (by omega)]
    rfl
  | succ n ih =>
    have hstep : getAt g (basisAt f k (n + 1)) k =
        if g k = f k then getAt g (basisAt f (k + 1) n) (k + 1) else [] := by
      cases hf : f k <;> cases hg : g k <;> simp [basisAt, getAt, hf, hg]
    rw [hstep, ih]
    by_cases h0 : g k = f k
    · rw [if_pos h0]
      by_cases hP : ∀ j, k + 1 ≤ j → j < k + 1 + n → g j = f j
      · rw [if_pos hP, if_pos]
        intro j h1 h2
        rcases Nat.eq_or_lt_of_le h1 with rfl | h3
        · exact h0
        · exact hP j h3 (by omega)
      · rw [if_neg hP, if_neg]
        intro h
        exact hP fun j h1 h2 => h j (by omega) (by omega)
    · rw [if_neg h0, if_neg]
      intro h
      exact h0 (h k le_rfl (by omega))

end PT

/-! ### The action of a letter on row vectors -/

/-- The image of a row vector under the matrix of a letter: the coefficient at a basis vector `a`
is a sum over the basis vectors that differ from `a` at the two places of the letter only. -/
theorem vecMul_letterMatrix {k : Type*} [CommRing k] {N : ℕ}
    (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) {m : ℕ} (i : Fin (m - 1)) (ε : Bool)
    (u : (Fin m → Fin N) → k) (a : Fin m → Fin N) :
    Matrix.vecMul u (YangBaxter.letterMatrix R R' m (i, ε)) a =
      ∑ c : Fin N, ∑ d : Fin N,
        u (Function.update (Function.update a ⟨i.val, by omega⟩ c) ⟨i.val + 1, by omega⟩ d) *
          (bif ε then R else R') (c, d) (a ⟨i.val, by omega⟩, a ⟨i.val + 1, by omega⟩) := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin m, i0 = ⟨i.val, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i1 : Fin m, i1 = ⟨i.val + 1, by omega⟩ := ⟨_, rfl⟩
  rw [← hi0, ← hi1]
  have h01 : i0 ≠ i1 := by
    rw [hi0, hi1]
    intro h
    have := congrArg Fin.val h
    simp at this
  let e : Fin N × Fin N → (Fin m → Fin N) := fun p =>
    Function.update (Function.update a i0 p.1) i1 p.2
  have he0 : ∀ p, e p i0 = p.1 := fun p => by
    simp [e, Function.update_of_ne h01]
  have he1 : ∀ p, e p i1 = p.2 := fun p => by simp [e]
  have hej : ∀ p j, j ≠ i0 → j ≠ i1 → e p j = a j := fun p j h0 h1 => by
    simp [e, Function.update_of_ne h0, Function.update_of_ne h1]
  have he : Function.Injective e := fun p q h =>
    Prod.ext (by rw [← he0 p, ← he0 q, h]) (by rw [← he1 p, ← he1 q, h])
  have hval0 : ∀ j : Fin m, j.val ≠ i.val → j ≠ i0 := fun j h hj => h (by rw [hj, hi0])
  have hval1 : ∀ j : Fin m, j.val ≠ i.val + 1 → j ≠ i1 := fun j h hj => h (by rw [hj, hi1])
  have hentry : ∀ b : Fin m → Fin N, YangBaxter.letterMatrix R R' m (i, ε) b a =
      if ∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → b j = a j then
        (bif ε then R else R') (b i0, b i1) (a i0, a i1)
      else 0 := fun b => by
    rw [hi0, hi1]
    rfl
  simp only [Matrix.vecMul, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
    Finset.sum_image (fun p _ q _ h => he h), Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hentry, if_pos fun j h0 h1 => hej (c, d) j (hval0 j h0) (hval1 j h1), he0, he1]
  · intro b _ hb
    rw [hentry, if_neg, mul_zero]
    intro hcond
    refine hb (Finset.mem_image.2 ⟨(b i0, b i1), Finset.mem_univ _, ?_⟩)
    funext j
    by_cases h0 : j = i0
    · rw [h0, he0]
    · by_cases h1 : j = i1
      · rw [h1, he1]
      · rw [hej _ j h0 h1]
        refine (hcond j (fun h => h0 ?_) (fun h => h1 ?_)).symm
        · rw [hi0]
          exact Fin.ext h
        · rw [hi1]
          exact Fin.ext h

/-! ### The braiding operators of the two-dimensional representation -/

open ColoredJones

/-- The entries of the braiding operator of the two-dimensional representation. -/
theorem rPlus_two_apply (c d a b : Fin 2) :
    rPlus 2 (c, d) (a, b) =
      ![![![![T (-1), 0], ![0, 0]], ![![0, 0], ![T 1, 0]]],
        ![![![0, T 1], ![T (-1) - T 3, 0]], ![![0, 0], ![0, T (-1)]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- The entries of the inverse braiding operator of the two-dimensional representation. -/
theorem rMinus_two_apply (c d a b : Fin 2) :
    rMinus 2 (c, d) (a, b) =
      ![![![![T 1, 0], ![0, 0]], ![![0, T 1 - T (-3)], ![T (-1), 0]]],
        ![![![0, T (-1)], ![0, 0]], ![![0, 0], ![0, T 1]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rMinus, bMinus, fMinus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- The function on the natural numbers that says at which tensor factors the basis vector `a`
of the `m`-th tensor power has the factor `e₁`. -/
def pf {m : ℕ} (a : Fin m → Fin 2) : ℕ → Bool :=
  fun k => if h : k < m then decide (a ⟨k, h⟩ = 1) else false

/-- A change of one tensor factor of a basis vector changes one value of its function. -/
theorem pf_update {m : ℕ} (a : Fin m → Fin 2) (j : Fin m) (c : Fin 2) :
    pf (Function.update a j c) = Function.update (pf a) j.val (decide (c = 1)) := by
  funext k
  by_cases hk : k < m
  · by_cases hkj : k = j.val
    · subst hkj
      simp [pf, hk]
    · have hne : (⟨k, hk⟩ : Fin m) ≠ j := fun h => hkj (congrArg Fin.val h)
      simp [pf, hk, Function.update_of_ne hne, Function.update_of_ne hkj]
  · have hne : k ≠ j.val := by
      have := j.isLt
      omega
    simp [pf, hk, Function.update_of_ne hne]

/-- **The action of a letter.**  If the tree `t` holds the row vector `u` up to the factor
`T ^ c`, then the tree `PT.app ε i t` holds the image of `u` under the matrix of the letter
`(i, ε)`, up to the factor `T ^ (c - 1)` for a generator and `T ^ (c - 3)` for the inverse of a
generator. -/
theorem vecMul_letterMatrix_two {m : ℕ} (i : Fin (m - 1)) (ε : Bool) (c : ℤ) (t : PT)
    (u : (Fin m → Fin 2) → ℤ[T;T⁻¹])
    (h : ∀ a, u a = T c * interp (T 2) (t.getAt (pf a) 0)) (a : Fin m → Fin 2) :
    Matrix.vecMul u (YangBaxter.letterMatrix (rPlus 2) (rMinus 2) m (i, ε)) a =
      T (c - (bif ε then 1 else 3)) * interp (T 2) ((PT.app ε i.val t).getAt (pf a) 0) := by
  rw [vecMul_letterMatrix, PT.getAt_app]
  have h0 : pf a i.val = decide (a ⟨i.val, by omega⟩ = 1) := by
    have hi : i.val < m := by omega
    simp [pf, hi]
  have h1 : pf a (i.val + 1) = decide (a ⟨i.val + 1, by omega⟩ = 1) := by
    have hi : i.val + 1 < m := by omega
    simp [pf, hi]
  simp only [Fin.sum_univ_two, h, pf_update, zero_add, h0, h1]
  generalize a ⟨i.val, _⟩ = x0
  generalize a ⟨i.val + 1, _⟩ = x1
  obtain ⟨G, hG⟩ : ∃ G : Bool → Bool → List ℤ,
      G = fun c d => PT.getAt (PT.upd (pf a) i.val c d) t 0 := ⟨_, rfl⟩
  have e00 : PT.getAt (Function.update (Function.update (pf a) i.val
      (decide ((0 : Fin 2) = 1))) (i.val + 1) (decide ((0 : Fin 2) = 1))) t 0 = G false false := by
    rw [hG]; rfl
  have e01 : PT.getAt (Function.update (Function.update (pf a) i.val
      (decide ((0 : Fin 2) = 1))) (i.val + 1) (decide True)) t 0 = G false true := by
    rw [hG]; rfl
  have e10 : PT.getAt (Function.update (Function.update (pf a) i.val
      (decide True)) (i.val + 1) (decide ((0 : Fin 2) = 1))) t 0 = G true false := by
    rw [hG]; rfl
  have e11 : PT.getAt (Function.update (Function.update (pf a) i.val
      (decide True)) (i.val + 1) (decide True)) t 0 = G true true := by
    rw [hG]; rfl
  rw [e00, e01, e10, e11, ← hG]
  clear e00 e01 e10 e11 hG h0 h1 h
  cases ε <;> fin_cases x0 <;> fin_cases x1 <;>
    simp [PT.mix, rPlus_two_apply, rMinus_two_apply, interp_padd, interp_pneg, interp_pshift]
  any_goals (left; exact congrArg T (by ring))
  · have k1 : (T c : ℤ[T;T⁻¹]) = T 3 * T (c - 3) := by
      rw [← T_add]; congr 1; ring
    have k2 : (T (c + -1) : ℤ[T;T⁻¹]) = T 2 * T (c - 3) := by
      rw [← T_add]; congr 1; ring
    have k3 : (T 3 * T 1 : ℤ[T;T⁻¹]) = T 4 := by
      rw [← T_add]; rfl
    have k4 : (T 3 * T (-3) : ℤ[T;T⁻¹]) = 1 := by
      rw [← T_add]; exact T_zero
    rw [k1, k2]
    linear_combination (interp (T 2) (G false true) * T (c - 3)) * k3 -
      (interp (T 2) (G false true) * T (c - 3)) * k4
  · have k1 : (T (c + 1) : ℤ[T;T⁻¹]) = T 2 * T (c - 1) := by
      rw [← T_add]; congr 1; ring
    have k2 : (T c : ℤ[T;T⁻¹]) = T 1 * T (c - 1) := by
      rw [← T_add]; congr 1; ring
    have k3 : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by
      rw [← T_add]; exact T_zero
    have k4 : (T 1 * T 3 : ℤ[T;T⁻¹]) = T 4 := by
      rw [← T_add]; rfl
    rw [k1, k2]
    linear_combination (interp (T 2) (G true false) * T (c - 1)) * k3 -
      (interp (T 2) (G true false) * T (c - 1)) * k4

/-! ### The action of a word -/

/-- The action of a word, given by the numbers of its generators, on a row vector: the letters
act in their order. -/
def run (w : List (ℕ × Bool)) (t : PT) : PT :=
  w.foldl (fun t x => PT.app x.2 x.1 t) t

/-- The exponent of the power of `T` that the action on trees leaves out: `1` for every
generator and `3` for every inverse of a generator. -/
def weight (w : List (ℕ × Bool)) : ℤ :=
  (w.map fun x => bif x.2 then (1 : ℤ) else 3).sum

/-- A braid word with the numbers of its generators in place of the generators. -/
def letters {m : ℕ} (w : List (Fin (m - 1) × Bool)) : List (ℕ × Bool) :=
  w.map fun x => (x.1.val, x.2)

/-- **The action of a word.**  If the tree `t` holds the row vector `u` up to the factor `T ^ c`,
then the tree `run (letters w) t` holds the image of `u` under the operator of the word `w`, up to
the factor `T ^ (c - weight (letters w))`. -/
theorem vecMul_braidMatrix_two {m : ℕ} (w : List (Fin (m - 1) × Bool)) (c : ℤ) (t : PT)
    (u : (Fin m → Fin 2) → ℤ[T;T⁻¹])
    (h : ∀ a, u a = T c * interp (T 2) (t.getAt (pf a) 0)) (a : Fin m → Fin 2) :
    Matrix.vecMul u (braidMatrix 2 m w) a =
      T (c - weight (letters w)) * interp (T 2) ((run (letters w) t).getAt (pf a) 0) := by
  induction w generalizing c t u a with
  | nil =>
    rw [braidMatrix, YangBaxter.wordMatrix_nil, Matrix.vecMul_one, h]
    simp [weight, letters, run]
  | cons x w ih =>
    rw [braidMatrix, YangBaxter.wordMatrix_cons, ← Matrix.vecMul_vecMul]
    have hx := vecMul_letterMatrix_two x.1 x.2 c t u h
    have key := ih (c - (bif x.2 then 1 else 3)) (PT.app x.2 x.1.val t) _ hx a
    rw [braidMatrix] at key
    rw [key]
    have e1 : c - (bif x.2 then 1 else 3) - weight (letters w) =
        c - weight (letters (x :: w)) := by
      simp only [weight, letters, List.map_cons, List.sum_cons]
      ring
    rw [e1]
    rfl

/-- An element of `Fin 2` is determined by whether it is `1`. -/
theorem fin_two_eq_of_decide : ∀ x y : Fin 2, decide (x = 1) = decide (y = 1) → x = y := by
  decide

/-- A diagonal entry of the operator of a word on the tensor power of the two-dimensional
representation, computed on trees. -/
theorem braidMatrix_two_apply_self {m : ℕ} (w : List (Fin (m - 1) × Bool)) (a : Fin m → Fin 2) :
    braidMatrix 2 m w a a =
      T (-weight (letters w)) *
        interp (T 2) ((run (letters w) (PT.basisAt (pf a) 0 m)).getAt (pf a) 0) := by
  classical
  have h : ∀ b, (Pi.single a 1 : (Fin m → Fin 2) → ℤ[T;T⁻¹]) b =
      T 0 * interp (T 2) ((PT.basisAt (pf a) 0 m).getAt (pf b) 0) := by
    intro b
    rw [PT.getAt_basisAt, T_zero, one_mul]
    by_cases hb : b = a
    · subst hb
      rw [if_pos fun _ _ _ => rfl]
      simp
    · rw [if_neg, Pi.single_apply, if_neg hb]
      · rfl
      · intro hall
        refine hb (funext fun j => fin_two_eq_of_decide _ _ ?_)
        have hj := hall j.val (Nat.zero_le _) (by simp)
        simpa [pf] using hj
  have key := vecMul_braidMatrix_two w 0 _ _ h a
  rw [Matrix.single_one_vecMul, zero_sub] at key
  exact key

/-! ### The sum over the basis vectors -/

/-- The number of the places `j < n` at which `f` holds. -/
def ones (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ones f n + bif f n then 1 else 0

/-- The number of the places below `n` at which a function holds depends only on its values
below `n`. -/
theorem ones_congr {f g : ℕ → Bool} (n : ℕ) (h : ∀ j, j < n → f j = g j) :
    ones f n = ones g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ones]
    rw [ih fun j hj => h j (by omega), h n (by omega)]

/-- The value of an element of `Fin 2` is `1` if it is `1` and `0` otherwise. -/
theorem fin_two_val_cast :
    ∀ x : Fin 2, ((x : ℕ) : ℤ) = ((bif decide (x = 1) then 1 else 0 : ℕ) : ℤ) := by
  decide

/-- The number of the tensor factors `e₁` of a basis vector. -/
theorem sum_val_eq_ones {m : ℕ} (a : Fin m → Fin 2) :
    ∑ j, (((a j : Fin 2) : ℕ) : ℤ) = (ones (pf a) m : ℤ) := by
  induction m with
  | zero => simp [ones]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, ih fun j => a j.castSucc]
    have h1 : ones (pf fun j => a j.castSucc) m = ones (pf a) m :=
      ones_congr m fun j hj => by
        have hj' : j < m + 1 := by omega
        simp [pf, hj, hj']
    have h2 : pf a m = decide (a (Fin.last m) = 1) := by
      simp [pf, Fin.last]
    rw [h1, ones, h2, fin_two_val_cast]
    push_cast
    rfl

/-- The lists of length `n` of Booleans. -/
def paths : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (paths n).map (false :: ·) ++ (paths n).map (true :: ·)

/-- The lists of `paths n` have length `n`. -/
theorem length_of_mem_paths {n : ℕ} {l : List Bool} (h : l ∈ paths n) : l.length = n := by
  induction n generalizing l with
  | zero =>
    simp only [paths, List.mem_singleton] at h
    rw [h]
    rfl
  | succ n ih =>
    simp only [paths, List.mem_append, List.mem_map] at h
    rcases h with ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩ <;> simp [ih hl']

/-- The basis vector of the `n`-th tensor power whose `j`-th tensor factor is `e₁` if the `j`-th
entry of the list holds and `e₀` otherwise. -/
def stateOf (n : ℕ) (l : List Bool) : Fin n → Fin 2 :=
  fun j => if l.getD j.val false then 1 else 0

/-- The basis vector of a list with one more entry in front has one more tensor factor in
front. -/
theorem stateOf_cons (n : ℕ) (b : Bool) (l : List Bool) :
    stateOf (n + 1) (b :: l) = Fin.cons (if b then 1 else 0) (stateOf n l) := by
  funext j
  refine Fin.cases ?_ (fun j' => ?_) j
  · simp [stateOf]
  · simp [stateOf]

/-- A sum over the basis vectors of the `n`-th tensor power is a sum over the lists of length
`n` of Booleans. -/
theorem sum_eq_sum_paths {M : Type*} [AddCommMonoid M] (n : ℕ) (K : (Fin n → Fin 2) → M) :
    ∑ a, K a = ((paths n).map fun l => K (stateOf n l)).sum := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [paths, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact congrArg K (Subsingleton.elim _ _)
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ => Fin 2) K, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    change ∑ a', K (Fin.cons 0 a') + ∑ a', K (Fin.cons 1 a') = _
    rw [ih fun a' => K (Fin.cons 0 a'), ih fun a' => K (Fin.cons 1 a')]
    simp only [paths, List.map_append, List.sum_append, List.map_map]
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
      simp [stateOf_cons]
    · refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
      simp [stateOf_cons]

/-- The function on the natural numbers given by a list of Booleans, with the value `false`
beyond the list. -/
def fl (l : List Bool) : ℕ → Bool :=
  fun k => l.getD k false

/-- The function of the basis vector of a list of length at most `n` is the function of the
list. -/
theorem pf_stateOf {n : ℕ} {l : List Bool} (h : l.length ≤ n) : pf (stateOf n l) = fl l := by
  funext k
  by_cases hk : k < n
  · simp only [pf, stateOf, fl, dif_pos hk]
    rcases Bool.eq_false_or_eq_true (l.getD k false) with hx | hx <;> simp only [hx] <;> rfl
  · have hk' : l.length ≤ k := by omega
    simp [pf, fl, hk, List.getElem?_eq_none hk']

/-! ### The broken trace -/

/-- The contribution of a basis vector, given by the list of its tensor factors, to the broken
trace of a word on `m` strands: its diagonal coefficient times `y ^ (2 * r)`, where `r` is the
number of its tensor factors `e₁`. -/
def diag (m : ℕ) (w : List (ℕ × Bool)) (l : List Bool) : List ℤ :=
  pshift (2 * ones (fl l) m) ((run w (PT.basisAt (fl l) 0 m)).getAt (fl l) 0)

/-- The list of coefficients, as a polynomial in `y = T²`, of the broken trace of a word on `m`
strands, given by the numbers of its generators, up to a power of `T`: the sum of the
contributions of the basis vectors whose first tensor factor is `e₀`. -/
def coeffs (m : ℕ) (w : List (ℕ × Bool)) : List ℤ :=
  ((paths (m - 1)).map fun l => diag m w (false :: l)).foldr padd []

/-- **The broken trace of a word for the colour 2**, computed on lists of integers. -/
theorem brokenTrace_two_eq (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    brokenTrace 2 (n + 1) w =
      T (3 * wordExponent w - weight (letters w) - 2 * n) *
        interp (T 2) (coeffs (n + 1) (letters w)) := by
  classical
  have hfalse : ∀ l : List Bool, ∀ j : Fin (n + 1), j.val = 0 →
      (stateOf (n + 1) (false :: l) j).val = 0 := by
    intro l j hj
    simp [stateOf, hj]
  have htrue : ∀ l : List Bool, ¬∀ j : Fin (n + 1), j.val = 0 →
      (stateOf (n + 1) (true :: l) j).val = 0 := by
    intro l h
    have := h 0 rfl
    simp [stateOf] at this
  have hfalse' : ∀ l : List Bool, (∀ j : Fin (n + 1), j.val = 0 →
      (stateOf (n + 1) (false :: l) j).val = 0) = True := fun l => eq_true (hfalse l)
  unfold brokenTrace
  rw [sum_eq_sum_paths]
  simp only [paths, List.map_append, List.sum_append, List.map_map, Function.comp_def, hfalse',
    htrue, if_true, if_false]
  have hzero : (List.map (fun _ : List Bool => (0 : ℤ[T;T⁻¹])) (paths n)).sum = 0 := by simp
  rw [hzero, add_zero]
  have hterm : ∀ l ∈ paths n,
      braidMatrix 2 (n + 1) w (stateOf (n + 1) (false :: l)) (stateOf (n + 1) (false :: l)) *
          T (-(2 * ((((2 : ℕ) : ℤ) - 1) * (((n + 1 : ℕ) : ℤ) - 1) -
            2 * ∑ j, (((stateOf (n + 1) (false :: l) j : Fin 2) : ℕ) : ℤ)))) =
        T (-weight (letters w) - 2 * n) *
          interp (T 2) (diag (n + 1) (letters w) (false :: l)) := by
    intro l hl
    have hpf : pf (stateOf (n + 1) (false :: l)) = fl (false :: l) :=
      pf_stateOf (by simp [length_of_mem_paths hl])
    rw [braidMatrix_two_apply_self, sum_val_eq_ones, hpf, diag, interp_pshift, T_pow,
      mul_right_comm, ← T_add, ← mul_assoc, ← T_add]
    congr 2
    push_cast
    ring
  rw [List.map_congr_left hterm, List.sum_map_mul_left, coeffs, interp_foldr_padd, List.map_map,
    ← mul_assoc, ← T_add]
  congr 2
  push_cast
  ring

/-! ### The Jones polynomial -/

/-- The exponent of the power of `-T` in the Jones polynomial of a word on `n + 1` strands,
given by the numbers of its generators: `p - 3 * q - n` for `p` generators and `q` inverses of
generators. -/
def degShift (n : ℕ) (w : List (ℕ × Bool)) : ℤ :=
  (w.map fun x => bif x.2 then (1 : ℤ) else -3).sum - n

/-- Three times the exponent sum of a word minus its weight is twice the number of its
generators minus six times the number of its inverses of generators. -/
theorem three_mul_wordExponent_sub_weight {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    3 * wordExponent w - weight (letters w) =
      2 * ((letters w).map fun x => bif x.2 then (1 : ℤ) else -3).sum := by
  induction w with
  | nil => simp [wordExponent, weight, letters]
  | cons x w ih =>
    have e : 3 * wordExponent (x :: w) - weight (letters (x :: w)) =
        3 * wordExponent w - weight (letters w) +
          (3 * (bif x.2 then (1 : ℤ) else -1) - bif x.2 then (1 : ℤ) else 3) := by
      simp only [wordExponent, weight, letters, List.map_cons, List.sum_cons]
      ring
    rw [e, ih]
    simp only [letters, List.map_cons, List.sum_cons]
    cases x.2 <;> simp <;> ring

/-- The Laurent polynomial `(-T) ^ s * ∑ j, l[j] * (-T) ^ j` given by an exponent `s` and a list
`l` of coefficients. -/
noncomputable def toLaurent (s : ℤ) (l : List ℤ) : ℤ[T;T⁻¹] :=
  (((-(isUnit_T (R := ℤ) 1).unit) ^ s : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * interp (-T 1) l

/-- The empty list gives zero. -/
theorem T_mul_interp_nil (s : ℤ) : (T (2 * s) : ℤ[T;T⁻¹]) * interp (T 2) [] = 0 := by
  rw [interp_nil, mul_zero]

/-- The first coefficient of the list gives the term of degree `2 * s`. -/
theorem T_mul_interp_cons (s c : ℤ) (l : List ℤ) :
    (T (2 * s) : ℤ[T;T⁻¹]) * interp (T 2) (c :: l) =
      C c * T (2 * s) + T (2 * (s + 1)) * interp (T 2) l := by
  rw [interp_cons, mul_add, ← mul_assoc, ← T_add, ← eq_intCast (C : ℤ →+* ℤ[T;T⁻¹]) c,
    mul_comm (T (2 * s)) (C c)]
  congr 3
  ring

/-- Leading zeros of the list shift the exponent. -/
theorem T_mul_interp_replicate_append (s : ℤ) (k : ℕ) (l : List ℤ) :
    (T (2 * s) : ℤ[T;T⁻¹]) * interp (T 2) (List.replicate k 0 ++ l) =
      T (2 * (s + k)) * interp (T 2) l := by
  rw [interp_replicate_append, T_pow, ← mul_assoc, ← T_add]
  congr 2
  ring

/-- The substitution of `-T²` for the variable of a Laurent polynomial. -/
noncomputable def substNegSq : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-v)

/-- The integer powers of the unit `-T²` of the ring of Laurent polynomials. -/
theorem neg_v_zpow (n : ℤ) :
    (((-v) ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = C (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) * T (2 * n) := by
  have h1 : (-v : ℤ[T;T⁻¹]ˣ) =
      Units.map ((C : ℤ →+* ℤ[T;T⁻¹]) : ℤ →* ℤ[T;T⁻¹]) (-1) * (isUnit_T 2).unit := by
    ext
    simp [v]
  rw [h1, mul_zpow, ← map_zpow, Units.val_mul, LinkPoly.val_unit_T_zpow]
  rfl

/-- The substitution of `-T²` for the variable, on a monomial. -/
theorem substNegSq_C_mul_T (a n : ℤ) :
    substNegSq (C a * T n) = .single (2 * n) (a * (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ)) := by
  rw [substNegSq, eval₂_C_mul_T, neg_v_zpow, eq_intCast,
    ← eq_intCast (C : ℤ →+* ℤ[T;T⁻¹]) a, ← mul_assoc, ← map_mul, ← single_eq_C_mul_T]

/-- The coefficient of `T ^ (2 * k)` after the substitution of `-T²` for the variable is, up
to the sign `(-1) ^ k`, the coefficient of `T ^ k`. -/
theorem coeff_substNegSq (p : ℤ[T;T⁻¹]) (k : ℤ) :
    (substNegSq p).coeff (2 * k) = (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) * p.coeff k := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [RingHom.map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]
  | C_mul_T n a =>
    rw [substNegSq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : n = k
    · subst h
      rw [if_pos rfl, if_pos rfl, mul_comm]
    · rw [if_neg h, if_neg (fun h' => h (by omega)), mul_zero]

/-- The substitution of `-T²` for the variable of a Laurent polynomial is injective. -/
theorem substNegSq_injective : Function.Injective substNegSq := by
  intro p q h
  ext k
  have hk := coeff_substNegSq p k
  rw [h, coeff_substNegSq q k] at hk
  have hu : IsUnit ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ)) := Units.isUnit _
  exact (hu.mul_right_inj.1 hk).symm

/-- The substitution of `-T²` for the variable carries `-T` to `T²`. -/
theorem substNegSq_neg_T_one : substNegSq (-T 1) = T 2 := by
  rw [map_neg, substNegSq, show (T 1 : ℤ[T;T⁻¹]) = T ((1 : ℕ) : ℤ) from rfl, eval₂_T_n, pow_one,
    Units.val_neg, neg_neg]
  rfl

/-- The substitution of `-T²` for the variable carries `T` to `-T²`. -/
theorem substNegSq_T_one : substNegSq (T 1) = -T 2 := by
  have h := substNegSq_neg_T_one
  rw [map_neg, neg_eq_iff_eq_neg] at h
  exact h

/-- The substitution of `-T²` for the variable carries `T⁻¹` to `-T⁻²`. -/
theorem substNegSq_T_neg_one : substNegSq (T (-1)) = -T (-2) := by
  have h : substNegSq (T (-1)) * substNegSq (T 1) = 1 := by
    rw [← map_mul, ← T_add]
    exact map_one _
  rw [substNegSq_T_one] at h
  have h2 : (-T (-2) : ℤ[T;T⁻¹]) * -T 2 = 1 := by
    rw [neg_mul_neg, ← T_add]
    exact T_zero
  calc substNegSq (T (-1)) = substNegSq (T (-1)) * (-T 2 * -T (-2)) := by
        rw [mul_comm (-T 2 : ℤ[T;T⁻¹]), h2, mul_one]
    _ = -T (-2) := by rw [← mul_assoc, h, one_mul]

/-- The substitution of `-T²` for the variable carries the Laurent polynomial of an exponent
`s` and a list `l` to `T ^ (2 * s)` times the value of `l` at `T²`. -/
theorem substNegSq_toLaurent (s : ℤ) (l : List ℤ) :
    substNegSq (toLaurent s l) = T (2 * s) * interp (T 2) l := by
  have hu : Units.map (substNegSq : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit) =
      (isUnit_T (R := ℤ) 2).unit := by
    apply Units.ext
    rw [Units.coe_map, Units.val_neg, IsUnit.unit_spec, IsUnit.unit_spec]
    exact substNegSq_neg_T_one
  have h1 : substNegSq (((-(isUnit_T (R := ℤ) 1).unit) ^ s : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      T (2 * s) := by
    rw [← LinkPoly.val_unit_T_zpow 2 s, ← hu, ← map_zpow]
    rfl
  rw [toLaurent, map_mul, map_interp, h1, substNegSq_neg_T_one]

/-- The integer powers of the unit `-T` of the ring of Laurent polynomials. -/
theorem neg_unit_T_zpow (s : ℤ) :
    (((-(isUnit_T (R := ℤ) 1).unit) ^ s : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      C (((-1 : ℤˣ) ^ s : ℤˣ) : ℤ) * T s := by
  have h1 : (-(isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) =
      Units.map ((C : ℤ →+* ℤ[T;T⁻¹]) : ℤ →* ℤ[T;T⁻¹]) (-1) * (isUnit_T 1).unit := by
    apply Units.ext
    simp
  rw [h1, mul_zpow, ← map_zpow, Units.val_mul, LinkPoly.val_unit_T_zpow, one_mul]
  rfl

/-- The integer powers of `-1`: `1` for an even exponent and `-1` for an odd one. -/
theorem neg_one_zpow_eq_ite (s : ℤ) :
    (((-1 : ℤˣ) ^ s : ℤˣ) : ℤ) = if s % 2 = 0 then 1 else -1 := by
  rcases Int.emod_two_eq_zero_or_one s with h | h
  · rw [if_pos h]
    have he : Even s := Int.even_iff.2 h
    rw [he.neg_one_zpow]
    rfl
  · rw [if_neg (by omega)]
    have ho : Odd s := Int.odd_iff.2 h
    rw [ho.neg_one_zpow]
    rfl

/-- The empty list gives zero. -/
@[simp]
theorem toLaurent_nil (s : ℤ) : toLaurent s [] = 0 := by
  simp [toLaurent]

/-- The first coefficient of the list gives the term of degree `s`, with the sign `(-1) ^ s`. -/
theorem toLaurent_cons (s c : ℤ) (l : List ℤ) :
    toLaurent s (c :: l) =
      C ((if s % 2 = 0 then 1 else -1) * c) * T s + toLaurent (s + 1) l := by
  have h1 : (((-(isUnit_T (R := ℤ) 1).unit) ^ (s + 1) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      (((-(isUnit_T (R := ℤ) 1).unit) ^ s : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * -T 1 := by
    rw [zpow_add_one, Units.val_mul, Units.val_neg, IsUnit.unit_spec]
  rw [toLaurent, toLaurent, interp_cons, h1, neg_unit_T_zpow, neg_one_zpow_eq_ite]
  simp only [eq_intCast, Int.cast_mul]
  ring

end JonesEval

open JonesEval ColoredJones in
/-- **The Jones polynomial of a closed braid**, computed on lists of integers.  Let `w` be a braid
word on `n + 1` strands with `p` generators and `q` inverses of generators among its letters.
The Jones polynomial of the closure diagram of `w`, in the variable `T = t ^ (1 / 2)`, is
`(-T) ^ (p - 3 * q - n) * ∑ j, l[j] * (-T) ^ j` for the list `l = JonesEval.coeffs (n + 1) _`
that is computed from the numbers of the generators of the letters of `w`. -/
theorem jones_closureDiagram_eq (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    LinkPoly.jones (closureDiagram w) (closureOrientation w) =
      toLaurent (degShift n (letters w)) (coeffs (n + 1) (letters w)) := by
  apply substNegSq_injective
  have h1 : substNegSq (LinkPoly.jones (closureDiagram w) (closureOrientation w)) =
      LinkPoly.jonesAt (-v) (closureDiagram w) (closureOrientation w) := by
    rw [LinkPoly.jones, substNegSq, LinkPoly.map_jonesAt]
    congr 1
    apply Units.ext
    rw [Units.coe_map, IsUnit.unit_spec]
    have h := substNegSq_neg_T_one
    rw [map_neg, neg_eq_iff_eq_neg] at h
    exact h
  rw [h1, ← normalized_two_eq_jonesAt, normalized_eq_brokenTrace 2 (Nat.succ_ne_zero n),
    brokenTrace_two_eq, substNegSq_toLaurent]
  congr 2
  rw [three_mul_wordExponent_sub_weight, degShift]
  ring

open JonesEval ColoredJones in
/-- **The coloured Jones polynomial of a braid word for the colour 2**, computed on lists of
integers: for a word `w` on `n + 1` strands with `p` generators and `q` inverses of generators
among its letters it is `T ^ (2 * (p - 3 * q - n)) * ∑ j, l[j] * T ^ (2 * j)` for the list
`l = JonesEval.coeffs (n + 1) _`. -/
theorem normalized_two_eq (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) :
    normalized 2 (n + 1) w =
      T (2 * degShift n (letters w)) * interp (T 2) (coeffs (n + 1) (letters w)) := by
  rw [normalized_eq_brokenTrace 2 (Nat.succ_ne_zero n), brokenTrace_two_eq]
  congr 2
  rw [three_mul_wordExponent_sub_weight, degShift]
  ring

open JonesEval ColoredJones in
/-- If the coloured Jones polynomial of a braid word on `n + 1` strands for the colour `2` is
obtained from a Laurent polynomial `p` by the substitution of `-T²` for the variable, then `p`
is the Jones polynomial of the closure diagram of the word. -/
theorem jones_closureDiagram_eq_of_normalized {n : ℕ} {w : List (Fin (n + 1 - 1) × Bool)}
    {p : ℤ[T;T⁻¹]} (h : normalized 2 (n + 1) w = substNegSq p) :
    LinkPoly.jones (closureDiagram w) (closureOrientation w) = p := by
  apply substNegSq_injective
  rw [jones_closureDiagram_eq, substNegSq_toLaurent, ← h, normalized_two_eq]

open JonesEval ColoredJones in
/-- If the coloured Jones polynomial of a braid word on `n + 1` strands for the colour `2` is
`(T² + T⁻²) ^ j`, then the Jones polynomial of the closure diagram of the word is
`(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ j`, the Jones polynomial of the unlink of `j + 1` components. -/
theorem jones_closureDiagram_eq_pow {n : ℕ} {w : List (Fin (n + 1 - 1) × Bool)} {j : ℕ}
    (h : normalized 2 (n + 1) w = (T 2 + T (-2)) ^ j) :
    LinkPoly.jones (closureDiagram w) (closureOrientation w) = (-T 1 - T (-1)) ^ j := by
  refine jones_closureDiagram_eq_of_normalized ?_
  rw [h, map_pow, map_sub, map_neg, substNegSq_T_one, substNegSq_T_neg_one, neg_neg,
    sub_neg_eq_add]

end Braid
