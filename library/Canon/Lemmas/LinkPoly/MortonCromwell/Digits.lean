import Canon.Lemmas.YangBaxter.OneTangle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Operators on blocks of digits

The labellings of `m` strands by `n` colours are numbered by `finFunctionFinEquiv`, the colour of
the strand `j` being the digit at `n ^ j`.  In this numbering the operator of a letter acts on a
block of two neighbouring digits: it is `digitOp (n ^ i) A`, which acts by `A` on the digit of
`k / n ^ i` modulo the size of `A` and keeps the digits below and above.  Blocks inside blocks are
blocks, so that a word on `3 m` strands whose letters stay inside two neighbouring groups of
three strands is a letter on `m` groups.
-/

namespace LinkPoly.MortonCromwell

open YangBaxter

variable {K : Type*} [CommRing K] {N p : ℕ}

/-- The matrix that acts by `A` on the block of digits of value `k / l % p` and by the identity
on the digits below and above it. -/
def digitOp [NeZero p] (N l : ℕ) (A : Matrix (Fin p) (Fin p) K) : Matrix (Fin N) (Fin N) K :=
  fun k a => if k.val % l = a.val % l ∧ k.val / (l * p) = a.val / (l * p) then
    A (Fin.ofNat p (k.val / l)) (Fin.ofNat p (a.val / l)) else 0

/-- A number is equal to another when their digits below, in and above a block agree. -/
theorem eq_of_digits {l p a b : ℕ} (h1 : a % l = b % l) (h2 : a / l % p = b / l % p)
    (h3 : a / (l * p) = b / (l * p)) : a = b := by
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h3
  have h : a / l = b / l := by
    rw [← Nat.mod_add_div (a / l) p, ← Nat.mod_add_div (b / l) p, h2, h3]
  rw [← Nat.mod_add_div a l, ← Nat.mod_add_div b l, h1, h]

/-- The digits of a number put together from the digits below, in and above a block. -/
theorem digits_mk {l p r x q : ℕ} (hr : r < l) (hx : x < p) :
    (r + l * (x + p * q)) % l = r ∧ (r + l * (x + p * q)) / l % p = x ∧
      (r + l * (x + p * q)) / (l * p) = q := by
  have hl : 0 < l := by omega
  have h1 : (r + l * (x + p * q)) / l = x + p * q := by
    rw [Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt hr, zero_add]
  refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr],
    by rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx], ?_⟩
  rw [← Nat.div_div_eq_div_mul, h1, Nat.add_mul_div_left _ _ (by grind), Nat.div_eq_of_lt hx,
    zero_add]

variable [NeZero p]

/-- The identity of a block gives the identity. -/
theorem digitOp_one (N l : ℕ) : digitOp N l (1 : Matrix (Fin p) (Fin p) K) = 1 := by
  ext k a
  unfold digitOp
  by_cases h : k = a
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    split_ifs with hc
    · refine Matrix.one_apply_ne fun e => h (Fin.ext ?_)
      have e' := congrArg Fin.val e
      simp only [Fin.val_ofNat] at e'
      exact eq_of_digits hc.1 e' hc.2
    · rfl

/-- A product of two operators of the same block is the operator of the product. -/
theorem digitOp_mul {l : ℕ} (hl : 0 < l) (hN : l * p ∣ N) (A B : Matrix (Fin p) (Fin p) K) :
    digitOp N l A * digitOp N l B = digitOp N l (A * B) := by
  obtain ⟨h, rfl⟩ := hN
  ext k a
  rw [Matrix.mul_apply]
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hq : k.val / (l * p) < h := Nat.div_lt_of_lt_mul k.isLt
  let c : Fin p → Fin (l * p * h) := fun x =>
    ⟨k.val % l + l * (x.val + p * (k.val / (l * p))), by
      have h1 := Nat.mod_lt k.val hl
      have h2 := x.isLt
      calc k.val % l + l * (x.val + p * (k.val / (l * p)))
          < l * (x.val + p * (k.val / (l * p)) + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ l * (p * (k.val / (l * p) + 1)) := by
            refine Nat.mul_le_mul_left l ?_
            rw [Nat.mul_succ]
            grind
        _ ≤ l * (p * h) := Nat.mul_le_mul_left l (Nat.mul_le_mul_left p hq)
        _ = l * p * h := by ring⟩
  have hc : ∀ x, (c x).val % l = k.val % l ∧ (c x).val / l % p = x.val ∧
      (c x).val / (l * p) = k.val / (l * p) := fun x => digits_mk (Nat.mod_lt _ hl) x.isLt
  have hcx : ∀ x, Fin.ofNat p ((c x).val / l) = x := fun x =>
    Fin.ext (by rw [Fin.val_ofNat]; exact (hc x).2.1)
  have hinj : Function.Injective c := fun x y e => by rw [← hcx x, ← hcx y, e]
  have hsum : ∑ b, digitOp _ l A k b * digitOp _ l B b a =
      ∑ x, digitOp _ l A k (c x) * digitOp _ l B (c x) a := by
    rw [← Finset.sum_image (fun x _ y _ e => hinj e) (g := c)
      (f := fun b => digitOp _ l A k b * digitOp _ l B b a)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_).symm
    unfold digitOp
    split_ifs with h1 h2
    · exfalso
      refine hb (Finset.mem_image.2 ⟨Fin.ofNat p (b.val / l), Finset.mem_univ _, Fin.ext ?_⟩)
      refine eq_of_digits ((hc _).1.trans h1.1) ?_ ((hc _).2.2.trans h1.2)
      rw [(hc _).2.1, Fin.val_ofNat]
    all_goals simp
  rw [hsum]
  unfold digitOp
  simp only [(hc _).1, (hc _).2.2, hcx, and_self, if_true]
  by_cases hka : k.val % l = a.val % l ∧ k.val / (l * p) = a.val / (l * p)
  · simp only [if_pos hka, Matrix.mul_apply]
  · simp [if_neg hka]

/-- A block inside a block is a block. -/
theorem digitOp_digitOp {q : ℕ} [NeZero q] {l l' : ℕ} (hN : l' * q ∣ p)
    (A : Matrix (Fin q) (Fin q) K) :
    digitOp N l (digitOp p l' A) = digitOp N (l * l') A := by
  obtain ⟨h, hh⟩ := hN
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  ext k a
  unfold digitOp
  simp only [Fin.val_ofNat]
  have hd : l' ∣ p := ⟨q * h, by rw [hh]; ring⟩
  have h1 : ∀ x : ℕ, x % (l * l') = x % l + l * (x / l % p % l') := fun x => by
    rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mul]
  have h2 : ∀ x : ℕ, x / (l * l' * q) = x / l % p / (l' * q) + h * (x / (l * p)) := fun x => by
    have hlq : 0 < l' * q := by
      rcases Nat.eq_zero_or_pos (l' * q) with e | e
      · rw [e, zero_mul] at hh
        omega
      · exact e
    rw [mul_assoc, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x l p]
    conv_lhs => rw [← Nat.mod_add_div (x / l) p]
    have e : p * (x / l / p) = l' * q * (h * (x / l / p)) := by rw [hh]; ring
    rw [e, Nat.add_mul_div_left _ _ hlq]
  have hcond : ((k.val % l = a.val % l ∧ k.val / (l * p) = a.val / (l * p)) ∧
      (k.val / l % p % l' = a.val / l % p % l' ∧
        k.val / l % p / (l' * q) = a.val / l % p / (l' * q))) ↔
      (k.val % (l * l') = a.val % (l * l') ∧ k.val / (l * l' * q) = a.val / (l * l' * q)) := by
    constructor
    · rintro ⟨⟨e1, e2⟩, e3, e4⟩
      exact ⟨by rw [h1, h1, e1, e3], by rw [h2, h2, e4, e2]⟩
    · rintro ⟨e1, e2⟩
      have e1' : k.val % l = a.val % l := by
        have := congrArg (· % l) e1
        simpa [Nat.mod_mul_right_mod] using this
      refine ⟨⟨e1', ?_⟩, ?_, ?_⟩
      · have e : ∀ x : ℕ, x / (l * p) = x / (l * l' * q) / h := fun x => by
          rw [Nat.div_div_eq_div_mul, hh]
          ring_nf
        rw [e, e, e2]
      · have e : ∀ x : ℕ, x / l % p % l' = x % (l * l') / l := fun x => by
          rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self]
        rw [e, e, e1]
      · have e : ∀ x : ℕ, x / l % p / (l' * q) = x / (l * l' * q) % h := fun x => by
          rw [hh, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
          ring_nf
        rw [e, e, e2]
  have hdig : ∀ x : ℕ, Fin.ofNat q (x / l % p / l') = Fin.ofNat q (x / (l * l')) := fun x => by
    refine Fin.ext ?_
    have e : p = l' * (q * h) := by rw [hh]; ring
    rw [Fin.val_ofNat, Fin.val_ofNat, e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod,
      Nat.div_div_eq_div_mul]
  simp only [hdig]
  rw [if_congr hcond.symm rfl rfl]
  simp only [ite_and]

/-- The numbering of the labellings, as an isomorphism of matrix algebras. -/
noncomputable def codeMatrix (n m : ℕ) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) K ≃ₐ[K] Matrix (Fin (n ^ m)) (Fin (n ^ m)) K :=
  Matrix.reindexAlgEquiv K K finFunctionFinEquiv

/-- The entries of a renumbered matrix. -/
theorem codeMatrix_apply {n m : ℕ} (M : Matrix (Fin m → Fin n) (Fin m → Fin n) K)
    (k a : Fin (n ^ m)) :
    codeMatrix n m M k a = M (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm a) := rfl

/-- An operator on a pair of colours as a matrix on the numbers `x + n y`. -/
def pairMatrix {n : ℕ} (R : Matrix (Fin n × Fin n) (Fin n × Fin n) K) :
    Matrix (Fin (n * n)) (Fin (n * n)) K :=
  R.submatrix (fun k => (finProdFinEquiv.symm k).swap) fun k => (finProdFinEquiv.symm k).swap

/-- Two numbers below `n ^ m` are equal when all their digits are equal. -/
theorem eq_iff_digits {n m a b : ℕ} (ha : a < n ^ m) (hb : b < n ^ m) :
    a = b ↔ ∀ j < m, a / n ^ j % n = b / n ^ j % n := by
  refine ⟨fun e _ _ => by rw [e], fun h => ?_⟩
  have e : finFunctionFinEquiv.symm (⟨a, ha⟩ : Fin (n ^ m)) =
      finFunctionFinEquiv.symm (⟨b, hb⟩ : Fin (n ^ m)) := by
    funext j
    refine Fin.ext ?_
    simpa [finFunctionFinEquiv_symm_apply_val] using h j.val j.isLt
  exact congrArg Fin.val (finFunctionFinEquiv.symm.injective e)

/-- **A letter is a block of two digits.** -/
theorem codeMatrix_letterMatrix {n m : ℕ} [NeZero (n * n)]
    (R R' : Matrix (Fin n × Fin n) (Fin n × Fin n) K) (x : Fin (m - 1) × Bool) :
    codeMatrix n m (letterMatrix R R' m x) =
      digitOp (n ^ m) (n ^ x.1.val) (pairMatrix (bif x.2 then R else R')) := by
  obtain ⟨i, e⟩ := x
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => NeZero.ne (n * n) (by rw [h, zero_mul])
  ext k a
  rw [codeMatrix_apply]
  unfold letterMatrix digitOp pairMatrix
  have hpair : ∀ b : Fin (n ^ m),
      (finProdFinEquiv.symm (Fin.ofNat (n * n) (b.val / n ^ i.val))).swap =
        (finFunctionFinEquiv.symm b ⟨i.val, by omega⟩,
          finFunctionFinEquiv.symm b ⟨i.val + 1, by omega⟩) := by
    intro b
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp [finFunctionFinEquiv_symm_apply_val, Fin.modNat]
    · simp [finFunctionFinEquiv_symm_apply_val, Fin.divNat, Nat.mod_mul_right_div_self,
        Nat.div_div_eq_div_mul, ← pow_succ]
  simp only [Matrix.submatrix_apply, hpair]
  refine if_congr ?_ rfl rfl
  have hsplit : n ^ m = n ^ (i.val + 2) * n ^ (m - (i.val + 2)) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow : n ^ i.val * (n * n) = n ^ (i.val + 2) := by ring
  rw [hpow, eq_iff_digits (m := i.val) (Nat.mod_lt _ (pow_pos hn _))
      (Nat.mod_lt _ (pow_pos hn _)),
    eq_iff_digits (m := m - (i.val + 2)) (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt hsplit))
      (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq a.isLt hsplit))]
  have hlow : ∀ (x j : ℕ), j < i.val → x % n ^ i.val / n ^ j % n = x / n ^ j % n := by
    intro x j hj
    have e : n ^ i.val = n ^ j * (n * n ^ (i.val - j - 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  have hhigh : ∀ (x j : ℕ), x / n ^ (i.val + 2) / n ^ j = x / n ^ (i.val + 2 + j) := by
    intro x j
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [hlow _ _ hj, hlow _ _ hj]
      simpa [finFunctionFinEquiv_symm_apply_val] using
        congrArg Fin.val (h ⟨j, by grind⟩ (by simp only; grind) (by simp only; grind))
    · rw [hhigh, hhigh]
      simpa [finFunctionFinEquiv_symm_apply_val] using
        congrArg Fin.val (h ⟨i.val + 2 + j, by omega⟩ (by simp only; grind) (by simp only; grind))
  · rintro ⟨h1, h2⟩ j hj hj'
    refine Fin.ext ?_
    simp only [finFunctionFinEquiv_symm_apply_val]
    rcases Nat.lt_or_ge j.val i.val with hlt | hge
    · have := h1 j.val hlt
      rwa [hlow _ _ hlt, hlow _ _ hlt] at this
    · have := h2 (j.val - (i.val + 2)) (by grind)
      rw [hhigh, hhigh] at this
      rwa [show i.val + 2 + (j.val - (i.val + 2)) = j.val from by grind] at this

end LinkPoly.MortonCromwell
