/-
The maps of the contracting homotopy between the words of a marked strand are homogeneous.
-/
import Canon.Lemmas.KLR.MarkedStrand

/-!
# Degrees of the maps between the words of a marked strand

In a ring with the relations `KLRAlgebra.IsMarkedHecke` of the quiver Hecke algebra of strands of
one colour and a marked strand of another colour, suppose that the products of the idempotents
`P j` with the dots and the crossings are homogeneous for a family of sets `G i` that is
compatible with the product (`KLRAlgebra.IsMarkedGraded`): the dots of the unmarked strands have
degree `a`, the crossings of two unmarked strands degree `-a`, and the crossings of the marked
strand degree `b`. Then the idempotents `KLRAlgebra.markedIdem` have degree zero and the maps
`KLRAlgebra.markedUp` and `KLRAlgebra.markedDown` between them are homogeneous
(`KLRAlgebra.IsMarkedHecke.markedUp_mem`, `KLRAlgebra.IsMarkedHecke.markedDown_mem`).
-/

namespace KLRAlgebra

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

section Pieces

variable {H : ℤ → Set A}

/-- The word `T (m - 1) * ⋯ * T 0` in letters of degree `b` has degree `m b`, for a family of
sets that contains one in degree zero and is compatible with the product. -/
theorem nilCyc_mem_piece (h1 : (1 : A) ∈ H 0)
    (hmul : ∀ i j x y, x ∈ H i → y ∈ H j → x * y ∈ H (i + j)) {T : ℕ → A} {b : ℤ} (m : ℕ)
    (hT : ∀ c, c < m → T c ∈ H b) : nilCyc T m ∈ H (m * b) := by
  induction m with
  | zero => rwa [Nat.cast_zero, zero_mul]
  | succ m ih =>
    have e : ((m + 1 : ℕ) : ℤ) * b = b + m * b := by push_cast; ring
    rw [e]
    exact hmul _ _ _ _ (hT m (by omega)) (ih fun c hc => hT c (by omega))

/-- The word `T 0 * ⋯ * T (m - 1)` in letters of degree `b` has degree `m b`. -/
theorem nilCycUp_mem_piece (h1 : (1 : A) ∈ H 0)
    (hmul : ∀ i j x y, x ∈ H i → y ∈ H j → x * y ∈ H (i + j)) {T : ℕ → A} {b : ℤ} (m : ℕ)
    (hT : ∀ c, c < m → T c ∈ H b) : nilCycUp T m ∈ H (m * b) := by
  induction m with
  | zero => rwa [Nat.cast_zero, zero_mul]
  | succ m ih =>
    have e : ((m + 1 : ℕ) : ℤ) * b = m * b + b := by push_cast; ring
    rw [e]
    exact hmul _ _ _ _ (ih fun c hc => hT c (by omega)) (hT m (by omega))

/-- The product `X 0 * ⋯ * X (m - 1)` of factors of degree `a` has degree `m a`. -/
theorem nilDots_mem_piece (h1 : (1 : A) ∈ H 0)
    (hmul : ∀ i j x y, x ∈ H i → y ∈ H j → x * y ∈ H (i + j)) {X : ℕ → A} {a : ℤ} (m : ℕ)
    (hX : ∀ c, c < m → X c ∈ H a) : nilDots X m ∈ H (m * a) := by
  induction m with
  | zero => rwa [Nat.cast_zero, zero_mul]
  | succ m ih =>
    have e : ((m + 1 : ℕ) : ℤ) * a = m * a + a := by push_cast; ring
    rw [e]
    exact hmul _ _ _ _ (ih fun c hc => hX c (by omega)) (hX m (by omega))

/-- The longest word in crossings of degree `b` on `N` strands has degree `N (N - 1) / 2 · b`. -/
theorem nilLong_mem_piece (h1 : (1 : A) ∈ H 0)
    (hmul : ∀ i j x y, x ∈ H i → y ∈ H j → x * y ∈ H (i + j)) {T : ℕ → A} {b : ℤ} (N : ℕ)
    (hT : ∀ c, c + 1 < N → T c ∈ H b) : nilLong T N ∈ H (N.choose 2 * b) := by
  induction N with
  | zero => rwa [Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
  | succ N ih =>
    have e : (((N + 1).choose 2 : ℕ) : ℤ) * b = N.choose 2 * b + N * b := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      ring
    rw [e]
    exact hmul _ _ _ _ (ih fun c hc => hT c (by omega))
      (nilCyc_mem_piece h1 hmul N fun c hc => hT c (by omega))

/-- The staircase of dots of degree `a` on `N` strands has degree `N (N - 1) / 2 · a`. -/
theorem nilStair_mem_piece (h1 : (1 : A) ∈ H 0)
    (hmul : ∀ i j x y, x ∈ H i → y ∈ H j → x * y ∈ H (i + j)) {X : ℕ → A} {a : ℤ} (N : ℕ)
    (hX : ∀ c, c + 1 < N → X c ∈ H a) : nilStair X N ∈ H (N.choose 2 * a) := by
  induction N with
  | zero => rwa [Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
  | succ N ih =>
    have e : (((N + 1).choose 2 : ℕ) : ℤ) * a = N * a + N.choose 2 * a := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      ring
    rw [e]
    exact hmul _ _ _ _ (nilDots_mem_piece h1 hmul N fun c hc => hX c (by omega))
      (ih fun c hc => hX c (by omega))

end Pieces

/-- The elements that commute with an element `e` and whose product with `e` lies in the set
`G i`. For an idempotent `e` and sets `G i` compatible with the product these sets are
compatible with the product and contain one in degree zero. -/
def commPiece (G : ℤ → Set A) (e : A) (i : ℤ) : Set A :=
  {x | Commute e x ∧ e * x ∈ G i}

/-- One lies in the set `KLRAlgebra.commPiece` of degree zero of an element of degree zero. -/
theorem one_mem_commPiece {G : ℤ → Set A} {e : A} (he : e ∈ G 0) : 1 ∈ commPiece G e 0 :=
  ⟨Commute.one_right e, by rwa [mul_one]⟩

/-- The sets `KLRAlgebra.commPiece` of an idempotent are compatible with the product. -/
theorem mul_mem_commPiece {G : ℤ → Set A} {e : A}
    (hmul : ∀ i j x y, x ∈ G i → y ∈ G j → x * y ∈ G (i + j)) (he : e * e = e) (i j : ℤ)
    (x y : A) (hx : x ∈ commPiece G e i) (hy : y ∈ commPiece G e j) :
    x * y ∈ commPiece G e (i + j) := by
  refine ⟨hx.1.mul_right hy.1, ?_⟩
  have e1 : e * (x * y) = e * x * (e * y) := by
    rw [mul_assoc e x, ← mul_assoc x e y, ← hx.1.eq, mul_assoc e x y, ← mul_assoc e e, he]
  rw [e1]
  exact hmul _ _ _ _ hx.2 hy.2

/-- Degrees for the relations `KLRAlgebra.IsMarkedHecke`: sets `G i` compatible with the
product such that, after the idempotent `P j` of a sequence, the dots of the unmarked strands
have degree `a`, the crossings of two unmarked strands have degree `-a` and the crossings of
the marked strand with a neighbour have degree `b`; the idempotents have degree zero. -/
structure IsMarkedGraded (P X T : ℕ → A) (n : ℕ) (G : ℤ → Set A) (a b : ℤ) : Prop where
  mul_mem : ∀ i j x y, x ∈ G i → y ∈ G j → x * y ∈ G (i + j)
  idem_mem : ∀ j, j < n → P j ∈ G 0
  dot_mem : ∀ j c, j < n → c < n → j ≠ c → P j * X c ∈ G a
  cross_mem : ∀ j c, j < n → c + 1 < n → j ≠ c → j ≠ c + 1 → P j * T c ∈ G (-a)
  cross_mem_lo : ∀ c, c + 1 < n → P c * T c ∈ G b
  cross_mem_hi : ∀ c, c + 1 < n → P (c + 1) * T c ∈ G b

namespace IsMarkedHecke

variable {p : MvPolynomial (Fin 2) k} {P X T : ℕ → A} {n : ℕ} (h : IsMarkedHecke p P X T n)
  {G : ℤ → Set A} {a b : ℤ} (hG : IsMarkedGraded P X T n G a b)

include h hG

/-- After the idempotent of a sequence, the idempotent of a block of unmarked strands has
degree zero, and it commutes with the idempotent of the sequence. -/
theorem blockIdem_mem_commPiece {j lo N : ℕ} (hj : j < n) (hN : lo + N ≤ n)
    (hjb : j < lo ∨ lo + N ≤ j) : blockIdem X T lo N ∈ commPiece G (P j) 0 := by
  have h1 := one_mem_commPiece (hG.idem_mem j hj)
  have hmul := mul_mem_commPiece hG.mul_mem (h.idem j hj)
  have hS := nilStair_mem_piece h1 hmul (X := fun c => X (lo + c)) (a := a) N fun c hc =>
    ⟨h.dot_idem j (lo + c) hj (by omega), hG.dot_mem j (lo + c) hj (by omega) (by omega)⟩
  have hL := nilLong_mem_piece h1 hmul (T := fun c => T (lo + c)) (b := -a) N fun c hc =>
    ⟨h.cross_idem j (lo + c) hj (by omega) (by omega) (by omega),
      hG.cross_mem j (lo + c) hj (by omega) (by omega) (by omega)⟩
  have e : (0 : ℤ) = N.choose 2 * a + N.choose 2 * -a := by ring
  rw [e]
  exact hmul _ _ _ _ hS hL

/-- The idempotent `KLRAlgebra.markedIdem` has degree zero. -/
theorem markedIdem_mem {j r : ℕ} (hjr : j + r < n) : markedIdem P X T j r ∈ G 0 := by
  have hj : j < n := by omega
  have h1 := h.blockIdem_mem_commPiece hG (lo := 0) (N := j) hj (by omega) (Or.inr (by omega))
  have h2 := h.blockIdem_mem_commPiece hG (lo := j + 1) (N := r) hj (by omega)
    (Or.inl (by omega))
  have h3 := (mul_mem_commPiece hG.mul_mem (h.idem j hj) _ _ _ _ h1 h2).2
  rwa [add_zero] at h3

/-- The map `KLRAlgebra.markedUp` is homogeneous: its degree is the degree `b` of the crossing
of the marked strand plus the degrees `-a` of the `j` crossings of unmarked strands. -/
theorem markedUp_mem {j r : ℕ} (hjr : j + r + 1 < n) : markedUp P X T j r ∈ G (b + j * -a) := by
  have hj : j < n := by omega
  have hc := nilCyc_mem_piece (one_mem_commPiece (hG.idem_mem (j + 1) (by omega)))
    (mul_mem_commPiece hG.mul_mem (h.idem (j + 1) (by omega))) (T := T) (b := -a) j fun c hc =>
    ⟨h.cross_idem (j + 1) c (by omega) (by omega) (by omega) (by omega),
      hG.cross_mem (j + 1) c (by omega) (by omega) (by omega) (by omega)⟩
  have hk : P j * T j * (P (j + 1) * nilCyc T j) = P j * (T j * nilCyc T j) := by
    rw [← mul_assoc, h.cross_idem_lo j (by omega), mul_assoc (T j), h.idem (j + 1) (by omega),
      ← h.cross_idem_lo j (by omega), mul_assoc]
  have e1 : markedUp P X T j r =
      markedIdem P X T j (r + 1) * (P j * T j * (P (j + 1) * nilCyc T j)) := by
    rw [hk, ← mul_assoc, h.markedIdem_mul_idem (by omega), markedUp, nilCyc_succ]
  have e2 : b + (j : ℤ) * -a = 0 + (b + j * -a) := (zero_add _).symm
  rw [e1, e2]
  exact hG.mul_mem _ _ _ _ (h.markedIdem_mem hG (by omega))
    (hG.mul_mem _ _ _ _ (hG.cross_mem_lo j (by omega)) hc.2)

/-- The map `KLRAlgebra.markedDown` is homogeneous: its degree is the degree `b` of the
crossing of the marked strand plus the degrees `-a` of the `r` crossings of unmarked
strands. -/
theorem markedDown_mem {j r : ℕ} (hjr : j + r + 1 < n) :
    markedDown P X T j r ∈ G (b + r * -a) := by
  have hj : j < n := by omega
  have hc := nilCycUp_mem_piece (one_mem_commPiece (hG.idem_mem j hj))
    (mul_mem_commPiece hG.mul_mem (h.idem j hj)) (T := fun c => T (j + 1 + c)) (b := -a) r
    fun c hc => ⟨h.cross_idem j (j + 1 + c) hj (by omega) (by omega) (by omega),
      hG.cross_mem j (j + 1 + c) hj (by omega) (by omega) (by omega)⟩
  have hk : P (j + 1) * T j * (P j * nilCycUp (fun c => T (j + 1 + c)) r) =
      P (j + 1) * (T j * nilCycUp (fun c => T (j + 1 + c)) r) := by
    rw [← mul_assoc, h.cross_idem_hi j (by omega), mul_assoc (T j), h.idem j hj,
      ← h.cross_idem_hi j (by omega), mul_assoc]
  have e1 : markedDown P X T j r = markedIdem P X T (j + 1) r *
      (P (j + 1) * T j * (P j * nilCycUp (fun c => T (j + 1 + c)) r)) := by
    rw [hk, ← mul_assoc, h.markedIdem_mul_idem (by omega), markedDown]
  have e2 : b + (r : ℤ) * -a = 0 + (b + r * -a) := (zero_add _).symm
  rw [e1, e2]
  exact hG.mul_mem _ _ _ _ (h.markedIdem_mem hG (by omega))
    (hG.mul_mem _ _ _ _ (hG.cross_mem_hi j (by omega)) hc.2)

end IsMarkedHecke

end KLRAlgebra
