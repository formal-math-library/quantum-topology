/-
A marked strand sliding through strands of one colour when the double crossing is linear.
-/
import Canon.Lemmas.KLR.BraidCorrection
import Canon.Lemmas.KLR.MarkedStrand

/-!
# A marked strand among strands of one colour, with a linear double crossing

Let `P j`, `X`, `T` satisfy `KLRAlgebra.IsMarkedHecke` for `p = a u + b v`, and let the dots slide
through the crossings of the marked strand (`FoamCat.IsLinearMarked`).  This file collects the
identities used in the contraction of the column of the half slide:

* `FoamCat.IsLinearMarked.cross_succ_mul_upRun`, `FoamCat.IsLinearMarked.cross_mul_downRun`: a
  crossing slides through a run of consecutive crossings;
* `FoamCat.IsLinearMarked.upRun_mul_downRun`, `FoamCat.IsLinearMarked.downRun_mul_upRun`: the
  marked strand taken across a block and back gives the product of the linear forms;
* `FoamCat.IsLinearMarked.mul_linProd_mul_upRun`: an element killed by a block, followed by the
  product of the linear forms and the run across the block, is `(-a) ^ m` times itself;
* `FoamCat.IsLinearMarked.cross_mul_linProd`: the product of the linear forms of a block
  commutes with its crossings.
-/

namespace FoamCat

open KLRAlgebra

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

section Runs

variable (T : ℕ → A)

/-- The run `T lo * T (lo + 1) * ⋯` of `m` crossings, moving one strand to the right. -/
def upRun (lo m : ℕ) : A := nilCycUp (fun c => T (lo + c)) m

/-- The run `⋯ * T (lo + 1) * T lo` of `m` crossings, moving one strand to the left. -/
def downRun (lo m : ℕ) : A := nilCyc (fun c => T (lo + c)) m

/-- The empty run to the right. -/
@[simp] theorem upRun_zero (lo : ℕ) : upRun T lo 0 = 1 := rfl

/-- The empty run to the left. -/
@[simp] theorem downRun_zero (lo : ℕ) : downRun T lo 0 = 1 := rfl

/-- A run to the right with its last crossing split off. -/
theorem upRun_succ (lo m : ℕ) : upRun T lo (m + 1) = upRun T lo m * T (lo + m) := rfl

/-- A run to the right with its first crossing split off. -/
theorem upRun_succ' (lo m : ℕ) : upRun T lo (m + 1) = T lo * upRun T (lo + 1) m :=
  nilCycUp_shift_succ T lo m

/-- A run to the left with its first crossing split off. -/
theorem downRun_succ (lo m : ℕ) : downRun T lo (m + 1) = T (lo + m) * downRun T lo m :=
  nilCyc_succ _ m

/-- A run to the left with its last crossing split off. -/
theorem downRun_succ' (lo m : ℕ) : downRun T lo (m + 1) = downRun T (lo + 1) m * T lo := by
  induction m with
  | zero => simp [downRun_succ]
  | succ m ih =>
    rw [downRun_succ, ih, downRun_succ T (lo + 1) m, mul_assoc, show lo + 1 + m = lo + (m + 1) by
      omega]

variable {T} (X : ℕ → A)

/-- A run to the right lies in the subring of the strands that it touches. -/
theorem upRun_mem (lo m : ℕ) : upRun T lo m ∈ blockRing X T lo (lo + m + 1) :=
  nilCycUp_shift_mem lo m

/-- A run to the left lies in the subring of the strands that it touches. -/
theorem downRun_mem (lo m : ℕ) : downRun T lo m ∈ blockRing X T lo (lo + m + 1) :=
  nilCyc_mem _ fun c hc => cross_mem_blockRing (Nat.le_add_right _ _) (by omega)

end Runs

section Forms

variable (a b : k)

/-- The linear form `a x + b y`. -/
def linForm (x y : A) : A := a • x + b • y

/-- The product of the linear forms `a (X c) + b y` for the `m` places from `lo`. -/
def linProd (X : ℕ → A) (y : A) : ℕ → ℕ → A
  | _, 0 => 1
  | lo, m + 1 => linForm a b (X lo) y * linProd X y (lo + 1) m

variable {a b} (X : ℕ → A) (y : A)

/-- The empty product of linear forms. -/
@[simp] theorem linProd_zero (lo : ℕ) : linProd a b X y lo 0 = 1 := rfl

/-- A product of linear forms with its first factor split off. -/
theorem linProd_succ (lo m : ℕ) :
    linProd a b X y lo (m + 1) = linForm a b (X lo) y * linProd a b X y (lo + 1) m := rfl

/-- A product of linear forms with its last factor split off. -/
theorem linProd_succ' (lo m : ℕ) :
    linProd a b X y lo (m + 1) = linProd a b X y lo m * linForm a b (X (lo + m)) y := by
  induction m generalizing lo with
  | zero => simp [linProd_succ]
  | succ m ih =>
    rw [linProd_succ, ih, linProd_succ, mul_assoc, show lo + 1 + m = lo + (m + 1) by omega]

variable {X y}

/-- An element commuting with both arguments commutes with a linear form. -/
theorem commute_linForm {z x y : A} (hx : Commute z x) (hy : Commute z y) :
    Commute z (linForm a b x y) :=
  (hx.smul_right a).add_right (hy.smul_right b)

/-- An element commuting with the dots concerned commutes with a product of linear forms. -/
theorem commute_linProd {z : A} {lo m : ℕ} (hy : Commute z y)
    (hX : ∀ c, lo ≤ c → c < lo + m → Commute z (X c)) : Commute z (linProd a b X y lo m) := by
  induction m generalizing lo with
  | zero => exact Commute.one_right z
  | succ m ih =>
    exact (commute_linForm (hX lo le_rfl (by omega)) hy).mul_right
      (ih fun c h1 h2 => hX c (by omega) (by omega))

end Forms

section RightModule

variable {R : Type*} [Ring R] {e : R} {X T : ℕ → R} {n : ℕ}

/-- An element ending in `e` that the first crossings kill on its right is fixed by the dots
and the run back of those strands. -/
theorem mul_nilDots_mul_nilCyc_of_mul_eq (h : IsNilHeckeAt e X T n) {j : ℕ} (hj : j < n) {y : R}
    (hy : y * e = y) (hT : ∀ c, c < j → y * T c = 0) : y * nilDots X j * nilCyc T j = y := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hD : T j * nilDots X j = nilDots X j * T j := by
      have : ∀ i, i ≤ j → Commute (T j) (nilDots X i) := fun i hi => by
        induction i with
        | zero => exact Commute.one_right _
        | succ i ihi =>
          exact (ihi (by omega)).mul_right
            (h.cross_dot j i hj (by omega) (by omega) (by omega))
      exact this j le_rfl
    have hDe : e * nilDots X j = nilDots X j * e :=
      (IsCut.nilDots (he := h.isIdempotentElem) fun c hc => h.isCut_dot (by omega)).comm
    have hX : y * nilDots X j * (X j * T j) = y * nilDots X j * (T j * X (j + 1) + 1) := by
      rw [← hy, mul_assoc y e, hDe, ← mul_assoc y, mul_assoc _ e, h.dot_cross_lo j hj,
        ← mul_assoc]
    calc y * nilDots X (j + 1) * nilCyc T (j + 1)
        = y * nilDots X j * (X j * T j) * nilCyc T j := by
          rw [nilDots_succ, nilCyc_succ]
          simp only [mul_assoc]
      _ = y * T j * (nilDots X j * X (j + 1) * nilCyc T j) + y * nilDots X j * nilCyc T j := by
          rw [hX]
          simp only [mul_add, add_mul, mul_one, mul_assoc]
          rw [← mul_assoc (nilDots X j) (T j), ← hD, mul_assoc]
      _ = y := by rw [hT j (by omega), zero_mul, zero_add, ih (by omega) fun c hc =>
          hT c (by omega)]

/-- An element ending in `e` that the crossings of the first `m` strands kill on its right is
fixed by the idempotent of those strands. -/
theorem mul_stair_mul_long_of_mul_eq (h : IsNilHeckeAt e X T n) {m : ℕ} (hm : m ≤ n) {y : R}
    (hy : y * e = y) (hT : ∀ c, c + 1 < m → y * T c = 0) :
    y * (nilStair X m * nilLong T m) = y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    have hD : IsCut h.isIdempotentElem _ (nilDots X m) :=
      IsCut.nilDots fun c hc => h.isCut_dot (by omega)
    have hy' : y * nilDots X m * e = y * nilDots X m := by
      rw [mul_assoc, ← hD.comm, ← mul_assoc, hy]
    calc y * (nilStair X (m + 1) * nilLong T (m + 1))
        = y * nilDots X m * (nilStair X m * nilLong T m) * nilCyc T m := by
          rw [nilStair_succ, nilLong_succ]
          simp only [mul_assoc]
      _ = y * nilDots X m * nilCyc T m := by
          rw [ih (by omega) hy' fun c hc => ?_]
          have hcm := (hD.mul (h.isCut_cross (a := c) (by omega))).eq
            ((h.isCut_cross (a := c) (by omega)).mul hD)
            (h.isNilHecke.cross_mul_nilDots (by omega) (by omega)).symm
          rw [← hy, mul_assoc, mul_assoc, hcm, ← mul_assoc, hy, ← mul_assoc, hT c (by omega),
            zero_mul]
      _ = y := mul_nilDots_mul_nilCyc_of_mul_eq h (by omega) hy fun c hc => hT c (by omega)

end RightModule

/-- The relations of a marked strand among strands of one colour, for the double crossing
`a u + b v`, together with the slides of dots through the crossings of the marked strand. -/
structure IsLinearMarked (a b : k) (P X T : ℕ → A) (n : ℕ) : Prop
    extends IsMarkedHecke (MvPolynomial.C a * MvPolynomial.X 0 +
      MvPolynomial.C b * MvPolynomial.X 1) P X T n where
  dot_slide : ∀ j c, c + 1 < n → (j = c ∨ j = c + 1) →
    P j * (T c * X c) = P j * (X (c + 1) * T c)
  dot_slide' : ∀ j c, c + 1 < n → (j = c ∨ j = c + 1) →
    P j * (T c * X (c + 1)) = P j * (X c * T c)

/-- The value of the polynomial `a u + b v` is the linear form. -/
theorem evalTwo_eq_linForm (a b : k) (e x y : A) :
    evalTwo (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) e x y =
      e * linForm a b x y := by
  rw [evalTwo_add, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.C_mul_X_eq_monomial,
    evalTwo_monomial, evalTwo_monomial]
  simp [linForm, mul_add]

/-- The divided difference of the polynomial `a u + b v` is `a`. -/
theorem divDiff_eq_smul (a b : k) (e x y z : A) :
    divDiff (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) e x y z =
      a • e := by
  rw [divDiff_add, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.C_mul_X_eq_monomial,
    divDiff_monomial, divDiff_monomial]
  simp

/-- An equation at a sequence may be used behind an element that moves the sequence. -/
theorem idem_mul_congr {R : Type*} [Semigroup R] {e f z x y : R} (hz : e * z = z * f)
    (hxy : f * x = f * y) : e * (z * x) = e * (z * y) := by
  rw [← mul_assoc, hz, mul_assoc, hxy, ← mul_assoc, ← hz, mul_assoc]

namespace IsLinearMarked

variable {a b : k} {P X T : ℕ → A} {n : ℕ} (h : IsLinearMarked a b P X T n)

include h

/-- The double crossing of the marked strand with the strand on its right. -/
theorem cross_sq_marked_left {c : ℕ} (hc : c + 1 < n) :
    P c * (T c * T c) = P c * linForm a b (X (c + 1)) (X c) := by
  rw [h.cross_sq_lo c hc, evalTwo_eq_linForm]

/-- The double crossing of the marked strand with the strand on its left. -/
theorem cross_sq_marked_right {c : ℕ} (hc : c + 1 < n) :
    P (c + 1) * (T c * T c) = P (c + 1) * linForm a b (X c) (X (c + 1)) := by
  rw [h.cross_sq_hi c hc, evalTwo_eq_linForm]

/-- The correction of the braid relation at the marked strand is `a`. -/
theorem braid_marked {c : ℕ} (hc : c + 2 < n) :
    P (c + 1) * (T c * T (c + 1) * T c) =
      P (c + 1) * (T (c + 1) * T c * T (c + 1) + a • 1) := by
  rw [h.braid_mid c hc, divDiff_eq_smul, mul_add, mul_smul_comm, mul_one]

/-- The sequence follows the marked strand along a run to the right. -/
theorem idem_mul_upRun {lo m : ℕ} (hm : lo + m < n) :
    P lo * upRun T lo m = upRun T lo m * P (lo + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [upRun_succ, ← mul_assoc, ih (by omega), mul_assoc,
      h.cross_idem_lo (lo + m) (by omega), mul_assoc]
    rfl

/-- The sequence follows the marked strand along a run to the left. -/
theorem idem_mul_downRun {lo m : ℕ} (hm : lo + m < n) :
    P (lo + m) * downRun T lo m = downRun T lo m * P lo := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [downRun_succ, ← mul_assoc, show lo + (m + 1) = lo + m + 1 by omega,
      h.cross_idem_hi (lo + m) (by omega), mul_assoc, ih (by omega), mul_assoc]

/-- A crossing slides through a run to the right, which may move the marked strand. -/
theorem cross_succ_mul_upRun {j lo m c : ℕ} (hm : lo + m < n) (hc : lo ≤ c) (hcm : c + 1 < lo + m)
    (hj : j = lo ∨ j < lo ∨ lo + m < j) (hjn : j < n) :
    P j * (T (c + 1) * upRun T lo m) = P j * (upRun T lo m * T c) := by
  induction m generalizing j lo with
  | zero => omega
  | succ m ih =>
    -- the run with its first crossing split off
    rw [upRun_succ']
    rcases hc.eq_or_lt with rfl | hc
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [upRun_succ']
      have hU : Commute (T lo) (upRun T (lo + 1 + 1) m) := h.commute_block
        (cross_mem_blockRing le_rfl (Nat.lt_succ_self _)) (upRun_mem X (lo + 1 + 1) m)
        le_rfl (by omega)
      have hb : P j * (T (lo + 1) * T lo * T (lo + 1)) = P j * (T lo * T (lo + 1) * T lo) :=
        (h.braid j lo hjn (by omega) (by omega)).symm
      calc P j * (T (lo + 1) * (T lo * (T (lo + 1) * upRun T (lo + 1 + 1) m)))
          = P j * (T (lo + 1) * T lo * T (lo + 1)) * upRun T (lo + 1 + 1) m := by
            simp only [mul_assoc]
        _ = P j * (T lo * T (lo + 1) * T lo) * upRun T (lo + 1 + 1) m := by rw [hb]
        _ = P j * (T lo * (T (lo + 1) * upRun T (lo + 1 + 1) m) * T lo) := by
            simp only [mul_assoc, hU.eq]
    · have h1 : T (c + 1) * T lo = T lo * T (c + 1) :=
        (h.cross_comm lo (c + 1) (by omega) (by omega)).symm
      obtain ⟨j', hj', hz, hjn'⟩ : ∃ j', (j' = lo + 1 ∨ j' < lo + 1 ∨ lo + 1 + m < j') ∧
          P j * T lo = T lo * P j' ∧ j' < n := by
        rcases hj with rfl | hj
        · exact ⟨j + 1, Or.inl rfl, h.cross_idem_lo j (by omega), by omega⟩
        · exact ⟨j, by omega, h.cross_idem j lo hjn (by omega) (by omega) (by omega), hjn⟩
      have := idem_mul_congr hz (ih (by omega) (by omega : lo + 1 ≤ c) (by omega) hj' hjn')
      rw [← mul_assoc (T (c + 1)), h1, mul_assoc, mul_assoc, this]

/-- A crossing slides through a run to the left, which may move the marked strand. -/
theorem cross_mul_downRun {j lo m c : ℕ} (hm : lo + m < n) (hc : lo ≤ c) (hcm : c + 1 < lo + m)
    (hj : j = lo + m ∨ j < lo ∨ lo + m < j) (hjn : j < n) :
    P j * (T c * downRun T lo m) = P j * (downRun T lo m * T (c + 1)) := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    -- the run with its first crossing split off
    rw [downRun_succ]
    by_cases hcl : c + 1 < lo + m
    · obtain ⟨j', hj', hz, hjn'⟩ : ∃ j', (j' = lo + m ∨ j' < lo ∨ lo + m < j') ∧
          P j * T (lo + m) = T (lo + m) * P j' ∧ j' < n := by
        rcases hj with rfl | hj
        · exact ⟨lo + m, Or.inl rfl, h.cross_idem_hi (lo + m) (by omega), by omega⟩
        · exact ⟨j, by omega, h.cross_idem j (lo + m) hjn (by omega) (by omega) (by omega), hjn⟩
      have := idem_mul_congr hz (ih (by omega) hcl hj' hjn')
      rw [← mul_assoc (T c), h.cross_comm c (lo + m) hcl (by omega), mul_assoc, mul_assoc, this]
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain rfl : c = lo + m := by omega
      rw [downRun_succ, ← add_assoc]
      have hU : Commute (T (lo + m + 1)) (downRun T lo m) := (h.commute_block
        (downRun_mem X lo m) (cross_mem_blockRing le_rfl (Nat.lt_succ_self _))
        le_rfl (by omega)).symm
      have hb : P j * (T (lo + m) * T (lo + m + 1) * T (lo + m)) =
          P j * (T (lo + m + 1) * T (lo + m) * T (lo + m + 1)) :=
        h.braid j (lo + m) hjn (by omega) (by omega)
      calc P j * (T (lo + m) * (T (lo + m + 1) * (T (lo + m) * downRun T lo m)))
          = P j * (T (lo + m) * T (lo + m + 1) * T (lo + m)) * downRun T lo m := by
            simp only [mul_assoc]
        _ = P j * (T (lo + m + 1) * T (lo + m) * T (lo + m + 1)) * downRun T lo m := by rw [hb]
        _ = P j * (T (lo + m + 1) * (T (lo + m) * downRun T lo m) * T (lo + m + 1)) := by
            simp only [mul_assoc, hU.eq]

/-- A run to the right slides through a longer one that starts before it. -/
theorem upRun_mul_upRun {j lo m r : ℕ} (hm : lo + m < n) (hr : r < m)
    (hj : j = lo ∨ j < lo ∨ lo + m < j) (hjn : j < n) :
    P j * (upRun T (lo + 1) r * upRun T lo m) = P j * (upRun T lo m * upRun T lo r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hz : P j * upRun T (lo + 1) r = upRun T (lo + 1) r * P j :=
      h.commute_idem (upRun_mem X (lo + 1) r) (by omega) hjn (by omega)
    have h1 := idem_mul_congr hz (h.cross_succ_mul_upRun hm (Nat.le_add_right lo r)
      (by omega : lo + r + 1 < lo + m) hj hjn)
    rw [upRun_succ, mul_assoc, show lo + 1 + r = lo + r + 1 by omega, h1, ← mul_assoc,
      ← mul_assoc, mul_assoc (P j), ih (by omega), upRun_succ]
    simp only [mul_assoc]

/-- A run to the left slides through a run to the right that starts before it. -/
theorem downRun_mul_upRun_shift {j lo m r : ℕ} (hm : lo + m < n) (hr : r < m)
    (hj : j = lo ∨ j < lo ∨ lo + m < j) (hjn : j < n) :
    P j * (downRun T (lo + 1) r * upRun T lo m) = P j * (upRun T lo m * downRun T lo r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hz : P j * T (lo + r + 1) = T (lo + r + 1) * P j :=
      h.cross_idem j _ hjn (by omega) (by omega) (by omega)
    rw [downRun_succ, mul_assoc, show lo + 1 + r = lo + r + 1 by omega,
      idem_mul_congr hz (ih (by omega)), ← mul_assoc, ← mul_assoc, mul_assoc (P j),
      h.cross_succ_mul_upRun hm (Nat.le_add_right lo r) (by omega) hj hjn, downRun_succ]
    simp only [mul_assoc]

/-- A run to the right slides through a longer run to the left. -/
theorem upRun_mul_downRun_shift {j lo m r : ℕ} (hm : lo + m < n) (hr : r < m)
    (hj : j = lo + m ∨ j < lo ∨ lo + m < j) (hjn : j < n) :
    P j * (upRun T lo r * downRun T lo m) = P j * (downRun T lo m * upRun T (lo + 1) r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hz : P j * upRun T lo r = upRun T lo r * P j :=
      h.commute_idem (upRun_mem X lo r) (by omega) hjn (by omega)
    have h1 := idem_mul_congr hz (h.cross_mul_downRun hm (Nat.le_add_right lo r)
      (by omega : lo + r + 1 < lo + m) hj hjn)
    rw [upRun_succ, mul_assoc, h1, ← mul_assoc, ← mul_assoc, mul_assoc (P j), ih (by omega),
      upRun_succ, show lo + 1 + r = lo + r + 1 by omega]
    simp only [mul_assoc]

/-- Two dots commute with a crossing in their symmetric combinations: the product of two linear
forms commutes with the crossing of their strands. -/
theorem cross_mul_linForm_mul_linForm {j c : ℕ} (hc : c + 1 < n) (hjn : j < n) (h1 : j ≠ c)
    (h2 : j ≠ c + 1) {y : A} (hyT : Commute (T c) y) (hyX : Commute (X (c + 1)) y) :
    P j * (T c * (linForm a b (X c) y * linForm a b (X (c + 1)) y)) =
      P j * (linForm a b (X c) y * linForm a b (X (c + 1)) y * T c) := by
  have e1 : P j * (T c * X c) = P j * (X (c + 1) * T c + 1) := h.cross_dot_lo j c hjn hc h1 h2
  have e2 : P j * (X c * T c) = P j * (T c * X (c + 1) + 1) := h.dot_cross_lo j c hjn hc h1 h2
  have hz : P j * X (c + 1) = X (c + 1) * P j := h.dot_idem j _ hjn hc
  -- the sum
  have es : P j * (T c * (X c + X (c + 1))) = P j * ((X c + X (c + 1)) * T c) := by
    rw [mul_add, mul_add, e1, add_mul, mul_add (P j) (X c * T c), e2]
    simp only [mul_add]
    abel
  -- the product
  have ep : P j * (T c * (X c * X (c + 1))) = P j * (X c * X (c + 1) * T c) := by
    have hxx : X c * X (c + 1) = X (c + 1) * X c :=
      h.dot_comm c (c + 1) (by omega) hc
    calc P j * (T c * (X c * X (c + 1)))
        = P j * (T c * X c) * X (c + 1) := by simp only [mul_assoc]
      _ = P j * (X (c + 1) * (T c * X (c + 1) + 1)) := by
          rw [e1]
          simp only [mul_add, add_mul, mul_assoc, mul_one]
      _ = P j * (X (c + 1) * (X c * T c)) := by rw [idem_mul_congr hz e2.symm]
      _ = P j * (X c * X (c + 1) * T c) := by rw [hxx, mul_assoc]
  have hP : Commute (P j) (T c) := h.cross_idem j c hjn hc h1 h2
  have ex : linForm a b (X c) y * linForm a b (X (c + 1)) y =
      (a * a) • (X c * X (c + 1)) + (a * b) • ((X c + X (c + 1)) * y) + (b * b) • (y * y) := by
    simp only [linForm, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
      hyX.eq]
    rw [mul_comm b a]
    abel
  have ey : P j * (T c * ((X c + X (c + 1)) * y)) = P j * ((X c + X (c + 1)) * y * T c) := by
    rw [← mul_assoc (T c), ← mul_assoc, es]
    simp only [mul_assoc, hyT.eq]
  rw [ex]
  simp only [mul_add, mul_smul_comm, smul_mul_assoc, add_mul (R := A) (_ + _), add_mul (R := A),
    ep] at ey ⊢
  rw [ey, (hyT.mul_right hyT).eq]

/-- The product of the linear forms of a block commutes with the crossings of the block. -/
theorem cross_mul_linProd {j c lo m : ℕ} {y : A} (hm : lo + m ≤ n) (hc : lo ≤ c)
    (hcm : c + 1 < lo + m) (hjn : j < n) (h1 : j ≠ c) (h2 : j ≠ c + 1)
    (hyP : Commute (P j) y) (hyT : Commute (T c) y)
    (hyX : ∀ e, e < n → Commute (X e) y) :
    P j * (T c * linProd a b X y lo m) = P j * (linProd a b X y lo m * T c) := by
  induction m generalizing lo with
  | zero => omega
  | succ m ih =>
    rcases hc.eq_or_lt with rfl | hc
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hrest : Commute (T lo) (linProd a b X y (lo + 1 + 1) m) :=
        commute_linProd hyT fun e h3 h4 =>
          h.cross_dot lo e (by omega) (by omega) (by omega) (by omega)
      rw [linProd_succ, linProd_succ, ← mul_assoc (linForm a b (X lo) y), ← mul_assoc (T lo),
        ← mul_assoc, h.cross_mul_linForm_mul_linForm (by omega) hjn h1 h2 hyT
          (hyX (lo + 1) (by omega))]
      simp only [mul_assoc, hrest.eq]
    · have hz : Commute (P j) (linForm a b (X lo) y) :=
        commute_linForm (h.dot_idem j lo hjn (by omega)) hyP
      have hT : Commute (T c) (linForm a b (X lo) y) :=
        commute_linForm (h.cross_dot c lo (by omega) (by omega) (by omega) (by omega)) hyT
      rw [linProd_succ, ← mul_assoc (T c), hT.eq, mul_assoc, mul_assoc,
        idem_mul_congr hz (ih (lo := lo + 1) (by omega) (by omega) (by omega))]

/-- The product of the linear forms of a block moves through a crossing of the marked strand
that is outside the block. -/
theorem cross_mul_linProd_marked {j c lo m : ℕ} (hc : c + 1 < n) (hj : j = c ∨ j = c + 1)
    (hm : lo + m ≤ n) (hout : ∀ e, lo ≤ e → e < lo + m → e ≠ c ∧ e ≠ c + 1) {y y' : A}
    (hyP : Commute (P j) y') (hy : P j * (T c * y) = P j * (y' * T c)) :
    P j * (T c * linProd a b X y lo m) = P j * (linProd a b X y' lo m * T c) := by
  have hjn : j < n := by omega
  induction m generalizing lo with
  | zero => simp
  | succ m ih =>
    obtain ⟨he1, he2⟩ := hout lo le_rfl (by omega)
    have hx : P j * (T c * X lo) = P j * (X lo * T c) := by
      rw [h.cross_dot c lo hc (by omega) he1 he2]
    have hf : P j * (T c * linForm a b (X lo) y) = P j * (linForm a b (X lo) y' * T c) := by
      simp only [linForm, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hx, hy]
    -- the first factor commutes with the sequence up to the crossing
    have hPy : P j * (linForm a b (X lo) y' * (T c * linProd a b X y (lo + 1) m)) =
        P j * (linForm a b (X lo) y' * (linProd a b X y' (lo + 1) m * T c)) := by
      exact idem_mul_congr (commute_linForm (h.dot_idem j lo hjn (by omega)) hyP).eq
        (ih (by omega) fun e h3 h4 => hout e (by omega) (by omega))
    rw [linProd_succ, linProd_succ, ← mul_assoc (T c), ← mul_assoc, hf, mul_assoc, mul_assoc,
      hPy]
    simp only [mul_assoc]

/-- Taken to the right across a block and back, the marked strand leaves the product of the
linear forms of the block. -/
theorem upRun_mul_downRun {lo m : ℕ} (hm : lo + m < n) :
    P lo * (upRun T lo m * downRun T lo m) = P lo * linProd a b X (X lo) (lo + 1) m := by
  induction m generalizing lo with
  | zero => simp
  | succ m ih =>
    have hz : P lo * T lo = T lo * P (lo + 1) := h.cross_idem_lo lo (by omega)
    have hy : P lo * (T lo * X (lo + 1)) = P lo * (X lo * T lo) :=
      h.dot_slide' lo lo (by omega) (Or.inl rfl)
    have hF : Commute (linProd a b X (X lo) (lo + 1 + 1) m) (P lo) :=
      (commute_linProd (h.dot_idem lo lo (by omega) (by omega))
        fun e _ h4 => h.dot_idem lo e (by omega) (by omega)).symm
    have h2 : Commute (linProd a b X (X lo) (lo + 1 + 1) m) (linForm a b (X (lo + 1)) (X lo)) := by
      have hd : ∀ e f, e < n → f < n → Commute (X e) (X f) := fun e f he hf =>
        h.dot_comm e f he hf
      exact commute_linForm
        (commute_linProd (hd _ _ (by omega) (by omega))
          fun e _ h4 => hd _ _ (by omega) (by omega)).symm
        (commute_linProd (hd _ _ (by omega) (by omega))
          fun e _ h4 => hd _ _ (by omega) (by omega)).symm
    calc P lo * (upRun T lo (m + 1) * downRun T lo (m + 1))
        = P lo * (T lo * (upRun T (lo + 1) m * downRun T (lo + 1) m)) * T lo := by
          rw [upRun_succ', downRun_succ']
          simp only [mul_assoc]
      _ = P lo * (T lo * linProd a b X (X (lo + 1)) (lo + 1 + 1) m) * T lo := by
          rw [idem_mul_congr hz (ih (by omega))]
      _ = P lo * (linProd a b X (X lo) (lo + 1 + 1) m * (T lo * T lo)) := by
          rw [h.cross_mul_linProd_marked (by omega) (Or.inl rfl) (by omega)
            (fun e h3 _ => ⟨by omega, by omega⟩)
            (h.dot_idem lo lo (by omega) (by omega)) hy]
          simp only [mul_assoc]
      _ = P lo * linProd a b X (X lo) (lo + 1) (m + 1) := by
          rw [idem_mul_congr hF.eq.symm (h.cross_sq_marked_left (by omega)), h2.eq, linProd_succ]

/-- Taken to the left across a block and back, the marked strand leaves the product of the
linear forms of the block. -/
theorem downRun_mul_upRun {lo m : ℕ} (hm : lo + m < n) :
    P (lo + m) * (downRun T lo m * upRun T lo m) =
      P (lo + m) * linProd a b X (X (lo + m)) lo m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc]
    have hz : P (lo + m + 1) * T (lo + m) = T (lo + m) * P (lo + m) :=
      h.cross_idem_hi (lo + m) (by omega)
    have hy : P (lo + m + 1) * (T (lo + m) * X (lo + m)) =
        P (lo + m + 1) * (X (lo + m + 1) * T (lo + m)) :=
      h.dot_slide (lo + m + 1) (lo + m) (by omega) (Or.inr rfl)
    have hF : Commute (linProd a b X (X (lo + m + 1)) lo m) (P (lo + m + 1)) :=
      (commute_linProd (h.dot_idem (lo + m + 1) _ (by omega) (by omega))
        fun e _ h4 => h.dot_idem _ e (by omega) (by omega)).symm
    calc P (lo + m + 1) * (downRun T lo (m + 1) * upRun T lo (m + 1))
        = P (lo + m + 1) * (T (lo + m) * (downRun T lo m * upRun T lo m)) * T (lo + m) := by
          rw [upRun_succ, downRun_succ]
          simp only [mul_assoc]
      _ = P (lo + m + 1) * (T (lo + m) * linProd a b X (X (lo + m)) lo m) * T (lo + m) := by
          rw [idem_mul_congr hz (ih (by omega))]
      _ = P (lo + m + 1) * (linProd a b X (X (lo + m + 1)) lo m * (T (lo + m) * T (lo + m))) := by
          rw [h.cross_mul_linProd_marked (by omega) (Or.inr rfl) (by omega)
            (fun e _ h4 => ⟨by omega, by omega⟩)
            (h.dot_idem (lo + m + 1) _ (by omega) (by omega)) hy]
          simp only [mul_assoc]
      _ = P (lo + m + 1) * linProd a b X (X (lo + m + 1)) lo (m + 1) := by
          rw [idem_mul_congr hF.eq.symm (h.cross_sq_marked_right (by omega)), linProd_succ']

/-- An element that the crossings of a block kill, followed by the product of the linear forms
of the block and the run across it, is `(-a) ^ m` times itself. -/
theorem mul_linProd_mul_upRun {j lo m : ℕ} {y M : A} (hjn : j < n) (hm : lo + m < n)
    (hjo : j < lo ∨ lo + m < j) (hyP : Commute (P j) y) (hyX : ∀ e, e < n → Commute (X e) y)
    (hy : ∀ e, lo ≤ e → e < lo + m → Commute (T e) y)
    (hMP : Commute (P j) M) (hM : ∀ c, lo ≤ c → c < lo + m → P j * (M * T c) = 0) :
    P j * (M * (linProd a b X y (lo + 1) m * upRun T lo m)) = (-a) ^ m • (P j * M) := by
  induction m generalizing lo with
  | zero => simp
  | succ m ih =>
    have e2 : P j * (X (lo + 1) * T lo) = P j * (T lo * X lo - 1) := by
      rw [mul_sub, h.cross_dot_lo j lo hjn (by omega) (by omega) (by omega), mul_add,
        add_sub_cancel_right]
    have hT : Commute (P j) (T lo) := h.cross_idem j lo hjn (by omega) (by omega) (by omega)
    -- the first form moves through the first crossing
    have hf : P j * (linForm a b (X (lo + 1)) y * T lo) =
        P j * (T lo * linForm a b (X lo) y - a • 1) := by
      simp only [linForm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, e2, mul_sub,
        smul_sub, mul_one, (hy lo le_rfl (by omega)).eq]
      abel
    have hF : Commute (linProd a b X y (lo + 1 + 1) m) (T lo) :=
      (commute_linProd (hy lo le_rfl (by omega)) fun e h3 h4 =>
        h.cross_dot lo e (by omega) (by omega) (by omega) (by omega)).symm
    have hFP : Commute (P j) (linProd a b X y (lo + 1 + 1) m) :=
      commute_linProd hyP fun e _ h4 => h.dot_idem j e hjn (by omega)
    have hfF : Commute (linForm a b (X (lo + 1)) y) (linProd a b X y (lo + 1 + 1) m) :=
      (commute_linForm
        (commute_linProd (hyX _ (by omega)) fun e _ _ => h.dot_comm _ e (by omega) (by omega)).symm
        (commute_linProd (Commute.refl y) fun e _ _ => (hyX e (by omega)).symm).symm).symm
    calc P j * (M * (linProd a b X y (lo + 1) (m + 1) * upRun T lo (m + 1)))
        = P j * (M * linProd a b X y (lo + 1 + 1) m *
            (linForm a b (X (lo + 1)) y * T lo)) * upRun T (lo + 1) m := by
          rw [linProd_succ, upRun_succ', hfF.eq]
          simp only [mul_assoc]
      _ = P j * (M * linProd a b X y (lo + 1 + 1) m *
            (T lo * linForm a b (X lo) y - a • 1)) * upRun T (lo + 1) m := by
          rw [idem_mul_congr (hMP.mul_right hFP) hf]
      _ = P j * (M * T lo) * (linProd a b X y (lo + 1 + 1) m * linForm a b (X lo) y *
            upRun T (lo + 1) m) -
          a • (P j * (M * (linProd a b X y (lo + 1 + 1) m * upRun T (lo + 1) m))) := by
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc,
            hF.left_comm]
      _ = (-a) ^ (m + 1) • (P j * M) := by
          rw [hM lo le_rfl (by omega), zero_mul, zero_sub,
            ih (by omega) (by omega) (fun e h3 h4 => hy e (by omega) (by omega))
              (fun c h3 h4 => hM c (by omega) (by omega)), smul_smul, ← neg_smul, pow_succ']
          congr 1
          ring

end IsLinearMarked

end FoamCat
