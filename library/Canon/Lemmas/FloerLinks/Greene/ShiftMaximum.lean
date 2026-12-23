/-
The greatest shifts of the classes of a linear lattice.
-/
import Canon.Lemmas.Greene.StringLattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Field.Basic

/-!
# The greatest shifts of a linear lattice

For a string `l` of length `n` with numerator `p` and denominator `q`, a covector `ξ` of the
linear lattice has the class `N = ∑ num (l.drop (j + 1)) ξ_j` modulo `2 p` and the shift
`(n - ξ G⁻¹ ξ) / 4`.  Completing the square at the first vertex gives the greatest shift
`maxShift l N` of the characteristic covectors of each class by recursion on the string, which is
the recursion of Ozsváth and Szabó for the correction terms of lens spaces.  It satisfies
`M (J + q) - M (J - q) = -J / p` for `|J| < p`, which determines it up to a constant.

## Main definitions

* `FloerLinks.Greene.classOf`, `FloerLinks.Greene.covectorSquare`: the class and the square
  of a covector.
* `FloerLinks.Greene.maxShift`: the greatest shift.

## Main results

* `FloerLinks.Greene.maxShift_sub_maxShift`: the difference identity.
* `FloerLinks.Greene.sub_covectorSquare_le_maxShift`,
  `FloerLinks.Greene.exists_covectorSquare_eq_maxShift`: it is the greatest shift of its class.
* `FloerLinks.Greene.exists_mulVec_eq`, `FloerLinks.Greene.exists_mulVec_eq_of_dvd`: the
  covector square is the square for the inverse Gram matrix.
-/

namespace FloerLinks.Greene

open Matrix _root_.Greene

/-- The class of a covector: the sum of its values weighted by the numerators of the suffixes. -/
def classOf {R : Type*} [CommRing R] : (l : List ℤ) → (Fin l.length → R) → R
  | [], _ => 0
  | _ :: l, ξ => (num l : R) * ξ 0 + classOf l (Fin.tail ξ)

/-- The square of a covector for the inverse Gram matrix, by completing squares. -/
def covectorSquare : (l : List ℤ) → (Fin l.length → ℚ) → ℚ
  | [], _ => 0
  | a :: l, ξ =>
    classOf (a :: l) ξ ^ 2 / (num (a :: l) * num l) + covectorSquare l (Fin.tail ξ)

/-- The representative in `(-m, m]` of `N` modulo `2 m`. -/
def balancedMod (N m : ℤ) : ℤ :=
  (N + m - 1) % (2 * m) - m + 1

/-- The greatest shift of the characteristic covectors of the class `N`. -/
def maxShift : List ℤ → ℤ → ℚ
  | [], _ => 0
  | a :: l, N =>
    (1 - (balancedMod N (num (a :: l)) : ℚ) ^ 2 / (num (a :: l) * num l)) / 4 +
      maxShift l (balancedMod N (num (a :: l)) + a * num l)

/-- The balanced remainder lies in `(-m, m]`. -/
theorem balancedMod_mem {m : ℤ} (hm : 0 < m) (N : ℤ) :
    -m < balancedMod N m ∧ balancedMod N m ≤ m := by
  have h0 := Int.emod_nonneg (N + m - 1) (by omega : 2 * m ≠ 0)
  have h1 := Int.emod_lt_of_pos (N + m - 1) (by omega : 0 < 2 * m)
  constructor <;> simp only [balancedMod] <;> omega

/-- A number is congruent to its balanced remainder modulo `2 m`. -/
theorem dvd_sub_balancedMod (N m : ℤ) : 2 * m ∣ N - balancedMod N m := by
  have h := Int.dvd_self_sub_emod (x := N + m - 1) (m := 2 * m)
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by simp only [balancedMod]; linear_combination hc⟩

/-- Numbers congruent modulo `2 m` have the same balanced remainder. -/
theorem balancedMod_eq_of_dvd {m N N' : ℤ} (h : 2 * m ∣ N - N') :
    balancedMod N m = balancedMod N' m := by
  have e : (N + m - 1) % (2 * m) = (N' + m - 1) % (2 * m) := by
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd ?_)
    convert h using 1
    ring
  simp only [balancedMod, e]

variable {a : ℤ} {l : List ℤ}

/-- The greatest shift only depends on the class modulo twice the numerator. -/
theorem maxShift_congr {N N' : ℤ} (h : 2 * num l ∣ N - N') : maxShift l N = maxShift l N' := by
  cases l with
  | nil => rfl
  | cons a l => simp only [maxShift, balancedMod_eq_of_dvd h]

/-- The value that the first square gives to `N`. -/
def firstSquareShift (a : ℤ) (l : List ℤ) (N : ℤ) : ℚ :=
  (1 - (N : ℚ) ^ 2 / (num (a :: l) * num l)) / 4 + maxShift l (N + a * num l)

/-- The parity of the characteristic classes. -/
theorem even_of_cons {a : ℤ} {l : List ℤ} {N : ℤ}
    (hN : Even (N + num (a :: l) + den (a :: l) + 1)) :
    Even (N + a * num l + num l + den l + 1) := by
  rw [num_cons, den_cons] at hN
  rw [Int.even_iff] at hN ⊢
  omega

/-- The change of the value of the first square under a translation by twice the numerator, given
the difference identity of the tail. -/
theorem firstSquareShift_add_sub (hl : ∀ x ∈ l, (2 : ℤ) ≤ x)
    (hp : 0 < num (a :: l))
    (hid : ∀ J, |J| < num l → Even (J + num l + 1) →
      maxShift l (J + den l) - maxShift l (J - den l) = -(J : ℚ) / num l)
    {N : ℤ} (hN : Even (N + num (a :: l) + den (a :: l) + 1)) :
    firstSquareShift a l (N + 2 * num (a :: l)) - firstSquareShift a l N =
      ((balancedMod (N + num (a :: l)) (num l) : ℚ) - (N + num (a :: l) : ℤ)) / num l := by
  have hq := num_pos l hl
  set J := balancedMod (N + num (a :: l)) (num l) with hJ
  obtain ⟨c, hc⟩ := dvd_sub_balancedMod (N + num (a :: l)) (num l)
  obtain ⟨h1, h2⟩ := balancedMod_mem hq (N + num (a :: l))
  rw [← hJ] at hc h1 h2
  have hpar : Even (J + num l + 1) := by
    rw [den_cons] at hN
    rw [Int.even_iff] at hN ⊢
    have : (num l * c * 2) % 2 = 0 := Int.mul_emod_left ..
    have : N + num (a :: l) - J = num l * c * 2 := by rw [hc]; ring
    omega
  have hlt : |J| < num l := by
    have : J ≠ num l := fun h => by rw [h, Int.even_iff] at hpar; omega
    rw [abs_lt]; omega
  have e₁ : maxShift l (N + 2 * num (a :: l) + a * num l) = maxShift l (J - den l) :=
    maxShift_congr ⟨c + a, by rw [num_cons] at hc ⊢; linear_combination hc⟩
  have e₂ : maxShift l (N + a * num l) = maxShift l (J + den l) :=
    maxShift_congr ⟨c, by rw [num_cons] at hc; linear_combination hc⟩
  have h := hid J hlt hpar
  have hp' : (num (a :: l) : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (num l : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [firstSquareShift, e₁, e₂]
  push_cast
  field_simp at h ⊢
  linear_combination (-4 * (num (a :: l) : ℚ)) * h

/-- The greatest shift is the value of the first square on the whole window. -/
theorem maxShift_cons_of_identity (hl : ∀ x ∈ a :: l, (2 : ℤ) ≤ x)
    (hid : ∀ J, |J| < num l → Even (J + num l + 1) →
      maxShift l (J + den l) - maxShift l (J - den l) = -(J : ℚ) / num l)
    {N : ℤ} (hN : Even (N + num (a :: l) + den (a :: l) + 1))
    (hlt : |N| < num (a :: l) + den (a :: l)) :
    maxShift (a :: l) N = firstSquareShift a l N := by
  have hl' : ∀ x ∈ l, (2 : ℤ) ≤ x := fun x hx => hl x (List.mem_cons_of_mem a hx)
  have hp := num_pos _ hl
  have hq := num_pos l hl'
  have hqp : num l < num (a :: l) := den_cons a l ▸ (den_nonneg_and_lt_num _ hl).2
  obtain ⟨h1, h2⟩ := balancedMod_mem hp N
  obtain ⟨k, hk⟩ := dvd_sub_balancedMod N (num (a :: l))
  rw [abs_lt, den_cons] at hlt
  -- the overlap of the window with its translate
  have hover : ∀ N₀, Even (N₀ + num (a :: l) + den (a :: l) + 1) →
      |N₀ + num (a :: l)| < num l →
      firstSquareShift a l (N₀ + 2 * num (a :: l)) = firstSquareShift a l N₀ := fun N₀ he hs => by
    have h := firstSquareShift_add_sub hl' hp hid he
    obtain ⟨h1, h2⟩ := balancedMod_mem hq (N₀ + num (a :: l))
    obtain ⟨c, hc⟩ := dvd_sub_balancedMod (N₀ + num (a :: l)) (num l)
    rw [abs_lt] at hs
    have : c = 0 := by nlinarith
    rw [show balancedMod (N₀ + num (a :: l)) (num l) = N₀ + num (a :: l) by
      rw [this] at hc; omega, sub_self, zero_div, sub_eq_zero] at h
    exact h
  show firstSquareShift a l (balancedMod N (num (a :: l))) = _
  have hk' : -1 ≤ k ∧ k ≤ 1 := by constructor <;> nlinarith
  have hev : Even (balancedMod N (num (a :: l)) + num (a :: l) + den (a :: l) + 1) := by
    rw [Int.even_iff] at hN ⊢
    have : (2 * num (a :: l) * k) % 2 = 0 := by rw [mul_assoc, Int.mul_emod_right]
    omega
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · rw [show balancedMod N (num (a :: l)) = N + 2 * num (a :: l) by omega]
    exact hover N hN (by rw [abs_lt]; omega)
  · rw [show balancedMod N (num (a :: l)) = N by omega]
  · set R := balancedMod N (num (a :: l))
    rw [show N = R + 2 * num (a :: l) by omega]
    exact (hover R hev (by rw [abs_lt]; omega)).symm

/-- **The difference identity** of the greatest shifts. -/
theorem maxShift_sub_maxShift : ∀ (l : List ℤ), (∀ x ∈ l, (2 : ℤ) ≤ x) → ∀ J, |J| < num l →
    Even (J + num l + 1) → maxShift l (J + den l) - maxShift l (J - den l) = -(J : ℚ) / num l
  | [], _, J, hJ, _ => by
    rw [num_nil, Int.abs_lt_one_iff] at hJ
    simp [maxShift, hJ]
  | a :: l, hl, J, hJ, hpar => by
    have hl' : ∀ x ∈ l, (2 : ℤ) ≤ x := fun x hx => hl x (List.mem_cons_of_mem a hx)
    have hid := maxShift_sub_maxShift l hl'
    have hp := num_pos _ hl
    have hq := num_pos l hl'
    rw [abs_lt] at hJ
    rw [maxShift_cons_of_identity hl hid, maxShift_cons_of_identity hl hid]
    · have e : maxShift l (J + den (a :: l) + a * num l) =
          maxShift l (J - den (a :: l) + a * num l) :=
        maxShift_congr ⟨1, by rw [den_cons]; ring⟩
      have hp' : (num (a :: l) : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
      have hq' : (num l : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
      simp only [firstSquareShift]
      rw [e]
      simp only [den_cons]
      push_cast
      field_simp
      ring
    all_goals first
      | (rw [den_cons, abs_lt]; omega)
      | (rw [Int.even_iff] at hpar ⊢; omega)

/-- On the whole window the greatest shift is the value of the first square. -/
theorem maxShift_cons (hl : ∀ x ∈ a :: l, (2 : ℤ) ≤ x) {N : ℤ}
    (hN : Even (N + num (a :: l) + den (a :: l) + 1))
    (hlt : |N| < num (a :: l) + den (a :: l)) :
    maxShift (a :: l) N = firstSquareShift a l N :=
  maxShift_cons_of_identity hl
    (maxShift_sub_maxShift l fun x hx => hl x (List.mem_cons_of_mem a hx)) hN hlt

/-- Outside the window the first square gives less. -/
theorem firstSquareShift_le_maxShift (hl : ∀ x ∈ a :: l, (2 : ℤ) ≤ x) :
    ∀ {N : ℤ}, Even (N + num (a :: l) + den (a :: l) + 1) →
      firstSquareShift a l N ≤ maxShift (a :: l) N := by
  have hl' : ∀ x ∈ l, (2 : ℤ) ≤ x := fun x hx => hl x (List.mem_cons_of_mem a hx)
  have hp := num_pos _ hl
  have hq := num_pos l hl'
  have hqp : num l < num (a :: l) := den_cons a l ▸ (den_nonneg_and_lt_num _ hl).2
  intro N
  induction hn : N.natAbs using Nat.strong_induction_on generalizing N with
  | _ m ih =>
    intro hN
    rcases lt_or_ge |N| (num (a :: l) + den (a :: l)) with h | h
    · exact (maxShift_cons hl hN h).ge
    rw [den_cons] at h
    have hd := fun M hM => firstSquareShift_add_sub (a := a) (N := M) hl' hp
      (maxShift_sub_maxShift l hl') hM
    have hq' : (0 : ℚ) < num l := by exact_mod_cast hq
    rcases le_abs.1 h with h | h
    · have hN' : Even (N - 2 * num (a :: l) + num (a :: l) + den (a :: l) + 1) := by
        rw [Int.even_iff] at hN ⊢; omega
      have e := hd _ hN'
      rw [sub_add_cancel] at e
      have hle : firstSquareShift a l N ≤ firstSquareShift a l (N - 2 * num (a :: l)) := by
        rw [← sub_nonpos, e]
        refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) hq'.le
        have := (balancedMod_mem hq (N - 2 * num (a :: l) + num (a :: l))).2
        exact_mod_cast le_trans this (by omega)
      exact hle.trans ((ih _ (by omega) rfl hN').trans_eq (maxShift_congr ⟨-1, by ring⟩))
    · have hN' : Even (N + 2 * num (a :: l) + num (a :: l) + den (a :: l) + 1) := by
        rw [Int.even_iff] at hN ⊢; omega
      have e := hd _ hN
      have hle : firstSquareShift a l N ≤ firstSquareShift a l (N + 2 * num (a :: l)) := by
        rw [← sub_nonneg, e]
        refine div_nonneg (sub_nonneg.2 ?_) hq'.le
        have := (balancedMod_mem hq (N + num (a :: l))).1
        exact_mod_cast le_trans (by omega : N + num (a :: l) ≤ -num l) this.le
      exact hle.trans ((ih _ (by omega) rfl hN').trans_eq (maxShift_congr ⟨1, by ring⟩))

/-- The greatest shift is even in the class. -/
theorem maxShift_neg : ∀ {l : List ℤ}, (∀ x ∈ l, (2 : ℤ) ≤ x) → ∀ {N : ℤ},
    Even (N + num l + den l + 1) → maxShift l (-N) = maxShift l N
  | [], _, _, _ => rfl
  | a :: l, hl, N, hN => by
    have hl' : ∀ x ∈ l, (2 : ℤ) ≤ x := fun x hx => hl x (List.mem_cons_of_mem a hx)
    obtain ⟨c, hc⟩ := dvd_sub_balancedMod N (num (a :: l))
    set R := balancedMod N (num (a :: l)) with hR
    obtain ⟨h1, h2⟩ := balancedMod_mem (num_pos _ hl) N
    have hev : Even (R + num (a :: l) + den (a :: l) + 1) := by
      rw [Int.even_iff] at hN ⊢
      have : (2 * num (a :: l) * c) % 2 = 0 := by rw [mul_assoc, Int.mul_emod_right]
      omega
    have hd := num_pos l hl'
    rw [maxShift_congr (N' := -R) (l := a :: l) ⟨-c, by linear_combination -hc⟩,
      maxShift_congr (N := N) (N' := R) (l := a :: l) ⟨c, hc⟩,
      maxShift_cons hl (by rw [Int.even_iff] at hev ⊢; omega)
        (by rw [abs_lt, den_cons]; omega),
      maxShift_cons hl hev (by rw [abs_lt, den_cons]; omega)]
    simp only [firstSquareShift, Int.cast_neg, neg_sq]
    rw [maxShift_congr (N := -R + a * num l) (N' := -(R + a * num l)) ⟨a, by ring⟩,
      maxShift_neg hl' (even_of_cons hev)]

/-! ### Covectors -/

/-- The class of an integral covector, as a rational. -/
theorem classOf_cast : ∀ (l : List ℤ) (ξ : Fin l.length → ℤ),
    classOf (R := ℚ) l (fun j => ξ j) = ((classOf (R := ℤ) l ξ : ℤ) : ℚ)
  | [], _ => by simp [classOf]
  | _ :: l, ξ => by
    simp only [classOf, Int.cast_add, Int.cast_mul, Int.cast_id,
      ← classOf_cast l (Fin.tail ξ)]
    rfl

/-- The class of a characteristic covector has the parity of `p + q + 1`. -/
theorem even_classOf : ∀ (l : List ℤ) (ξ : Fin l.length → ℤ), (∀ j, Even (ξ j + l.get j)) →
    Even (classOf l ξ + num l + den l + 1)
  | [], _, _ => by simp [classOf, num, den, contMat]
  | a :: l, ξ, hξ => by
    obtain ⟨c, hc⟩ := hξ 0
    obtain ⟨d, hd⟩ := even_classOf l (Fin.tail ξ) fun j => hξ j.succ
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero] at hc
    refine ⟨num l * c + d - den l, ?_⟩
    simp only [classOf, num_cons, den_cons, Int.cast_id]
    linear_combination num l * hc + hd

/-- **The greatest shift bounds the shifts of its class.** -/
theorem sub_covectorSquare_le_maxShift : ∀ (l : List ℤ), (∀ x ∈ l, (2 : ℤ) ≤ x) →
    ∀ ξ : Fin l.length → ℤ, (∀ j, Even (ξ j + l.get j)) →
      ((l.length : ℚ) - covectorSquare l (fun j => ξ j)) / 4 ≤ maxShift l (classOf l ξ)
  | [], _, _, _ => by simp [covectorSquare, maxShift]
  | a :: l, hl, ξ, hξ => by
    refine le_trans ?_ (firstSquareShift_le_maxShift hl (even_classOf _ ξ hξ))
    have ih := sub_covectorSquare_le_maxShift l (fun x hx => hl x (List.mem_cons_of_mem a hx))
      (Fin.tail ξ) fun j => hξ j.succ
    obtain ⟨c, hc⟩ := hξ 0
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero] at hc
    rw [maxShift_congr (N' := classOf (a :: l) ξ + a * num l) ⟨-c, by
      simp only [classOf, Int.cast_id]; linear_combination (-num l) * hc⟩] at ih
    rw [firstSquareShift, covectorSquare, classOf_cast (a :: l) ξ,
      show ((a :: l).length : ℚ) = l.length + 1 by simp]
    have e : (Fin.tail fun j => (ξ j : ℚ)) = fun j => (Fin.tail ξ j : ℚ) := rfl
    erw [e]
    linarith

/-- **The greatest shift is attained.** -/
theorem exists_covectorSquare_eq_maxShift : ∀ (l : List ℤ), (∀ x ∈ l, (2 : ℤ) ≤ x) → ∀ N : ℤ,
    Even (N + num l + den l + 1) →
      ∃ ξ : Fin l.length → ℤ, (∀ j, Even (ξ j + l.get j)) ∧ 2 * num l ∣ classOf l ξ - N ∧
        ((l.length : ℚ) - covectorSquare l (fun j => ξ j)) / 4 = maxShift l N
  | [], _, N, hN => ⟨fun j => j.elim0, fun j => j.elim0, by
      simp only [num_nil, den_nil, Int.even_iff] at hN
      simp only [classOf, num_nil]
      omega, by simp [covectorSquare, maxShift]⟩
  | a :: l, hl, N, hN => by
    obtain ⟨k, hk⟩ := dvd_sub_balancedMod N (num (a :: l))
    set R := balancedMod N (num (a :: l)) with hR
    have hev : Even (R + num (a :: l) + den (a :: l) + 1) := by
      rw [Int.even_iff] at hN ⊢
      have : (2 * num (a :: l) * k) % 2 = 0 := by rw [mul_assoc, Int.mul_emod_right]
      omega
    obtain ⟨ξ, hξ, ⟨c, hc⟩, hval⟩ := exists_covectorSquare_eq_maxShift l
      (fun x hx => hl x (List.mem_cons_of_mem a hx)) (R + a * num l) (even_of_cons hev)
    let ζ : Fin (a :: l).length → ℤ := Fin.cons (-a - 2 * c) ξ
    have hcl : classOf (a :: l) ζ = R := by
      simp only [classOf, ζ, Fin.cons_zero, Fin.tail_cons, Int.cast_id]
      linear_combination hc
    refine ⟨ζ, fun j => Fin.cases ?_ (fun i => ?_) j, ⟨-k, by rw [hcl]; linear_combination -hk⟩, ?_⟩
    · exact ⟨-c, by simp [ζ]; ring⟩
    · simpa [ζ] using hξ i
    · rw [covectorSquare, classOf_cast (a :: l) ζ, hcl, maxShift, ← hR, ← hval,
        show ((a :: l).length : ℚ) = l.length + 1 by simp]
      have e : (Fin.tail fun j => (ζ j : ℚ)) = fun j => (ξ j : ℚ) := by
        funext j; simp [Fin.tail, ζ]
      erw [e]
      ring

/-! ### The system of the chain matrix -/

section System

variable {R : Type*} [CommRing R]

/-- The vector with the value `x` at the first position and `0` elsewhere. -/
def atFirst (n : ℕ) (x : R) : Fin n → R := fun j => if (j : ℕ) = 0 then x else 0

/-- The first coordinate, `0` for the empty vector. -/
def firstCoord : (n : ℕ) → (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, z => z 0

/-- The vector concentrated at the first entry pairs with a vector through its first entry. -/
theorem dotProduct_atFirst {n : ℕ} (z : Fin n → R) (x : R) :
    atFirst n x ⬝ᵥ z = x * firstCoord n z := by
  cases n with
  | zero => simp [dotProduct, firstCoord]
  | succ n => simp [dotProduct, firstCoord, atFirst]

/-- The class of a covector changed at the first vertex. -/
theorem classOf_add_atFirst : ∀ (l : List ℤ) (ξ : Fin l.length → R) (x : R),
    classOf l (ξ + atFirst l.length x) = classOf l ξ + (den l : R) * x
  | [], _, _ => by simp [classOf]
  | b :: l, ξ, x => by
    have e : Fin.tail (ξ + atFirst (b :: l).length x) = Fin.tail ξ := by
      funext j; simp [Fin.tail, atFirst]
    simp only [classOf, e, den_cons, Pi.add_apply, atFirst, Fin.val_zero, if_true]
    ring

/-- The chain matrix by its first row and column. -/
theorem chainMatrix_cons_mulVec (a : ℤ) (l : List ℤ) (x : R) (w : Fin l.length → R) :
    ((chainMatrix (a :: l)).map (Int.cast : ℤ → R)) *ᵥ Fin.cons x w =
      Fin.cons ((a : R) * x - firstCoord l.length w)
        (((chainMatrix l).map (Int.cast : ℤ → R)) *ᵥ w - atFirst l.length x) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · show ∑ j : Fin (l.length + 1), _ = _
    rw [Fin.sum_univ_succ, Fin.cons_zero, sub_eq_add_neg]
    congr 1
    · cases l with
      | nil => simp [firstCoord]
      | cons b l =>
        refine (Fintype.sum_eq_single (0 : Fin (l.length + 1)) fun j hj => ?_).trans ?_
        · have : (j : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 hj
          simp [chainMatrix, Fin.ext_iff, this]
        · simp [chainMatrix, firstCoord, Fin.ext_iff]
  · show ∑ j : Fin (l.length + 1), _ = _
    rw [Fin.sum_univ_succ, Fin.cons_succ, Pi.sub_apply, sub_eq_add_neg, add_comm]
    congr 1
    · simp [chainMatrix, mulVec, dotProduct, Fin.ext_iff]
    · by_cases hi : (i : ℕ) = 0 <;> simp [chainMatrix, atFirst, Fin.ext_iff, hi]

end System

/-- The square of a covector changed at the first vertex. -/
theorem covectorSquare_add_atFirst : ∀ (l : List ℤ), (∀ y ∈ l, (2 : ℤ) ≤ y) →
    ∀ (ξ : Fin l.length → ℚ) (x : ℚ), covectorSquare l (ξ + atFirst l.length x) =
      covectorSquare l ξ + (2 * x * classOf l ξ + (den l : ℚ) * x ^ 2) / num l
  | [], _, _, _ => by simp [covectorSquare, classOf]
  | b :: l, hl, ξ, x => by
    have hp : (num (b :: l) : ℚ) ≠ 0 := by exact_mod_cast (num_pos _ hl).ne'
    have hq : (num l : ℚ) ≠ 0 := by
      exact_mod_cast (num_pos l fun y hy => hl y (List.mem_cons_of_mem b hy)).ne'
    have e : Fin.tail (ξ + atFirst (b :: l).length x) = Fin.tail ξ := by
      funext j; simp [Fin.tail, atFirst]
    rw [covectorSquare, covectorSquare, classOf_add_atFirst, den_cons, e]
    field_simp
    ring

/-- The system of the chain matrix has a solution, whose pairing with the right hand side is the
square. -/
theorem exists_mulVec_eq : ∀ (l : List ℤ), (∀ x ∈ l, (2 : ℤ) ≤ x) → ∀ ξ : Fin l.length → ℚ,
    ∃ z : Fin l.length → ℚ, (chainMatrix l).map (Int.cast : ℤ → ℚ) *ᵥ z = ξ ∧
      ξ ⬝ᵥ z = covectorSquare l ξ ∧ (num l : ℚ) * firstCoord l.length z = classOf l ξ
  | [], _, ξ => ⟨ξ, funext fun j => j.elim0, by simp [covectorSquare],
      by simp [firstCoord, classOf]⟩
  | a :: l, hl, ξ => by
    have hl' : ∀ x ∈ l, (2 : ℤ) ≤ x := fun x hx => hl x (List.mem_cons_of_mem a hx)
    have hp : (num (a :: l) : ℚ) ≠ 0 := by exact_mod_cast (num_pos _ hl).ne'
    have hq : (num l : ℚ) ≠ 0 := by exact_mod_cast (num_pos _ hl').ne'
    set x := classOf (a :: l) ξ / (num (a :: l) : ℚ) with hx
    have h2 : (num (a :: l) : ℚ) * x = (num l : ℚ) * ξ 0 + classOf l (Fin.tail ξ) := by
      rw [hx, mul_div_cancel₀ _ hp]; rfl
    obtain ⟨w, hw, hsq, hfst⟩ := exists_mulVec_eq l hl' (Fin.tail ξ + atFirst l.length x)
    rw [classOf_add_atFirst] at hfst
    rw [covectorSquare_add_atFirst l hl', add_dotProduct, dotProduct_atFirst] at hsq
    refine ⟨Fin.cons x w, ?_, ?_, mul_div_cancel₀ _ hp⟩
    · rw [chainMatrix_cons_mulVec, hw, add_sub_cancel_right]
      refine (congrArg (Fin.cons (α := fun _ => ℚ) · (Fin.tail ξ)) ?_).trans (Fin.cons_self_tail ξ)
      rw [num_cons] at h2
      push_cast at h2
      refine mul_left_cancel₀ hq ?_
      linear_combination h2 - hfst
    · rw [covectorSquare]
      show ∑ j : Fin (l.length + 1), _ = _
      rw [Fin.sum_univ_succ]
      have e : (∑ j : Fin l.length, ξ j.succ * (Fin.cons x w : Fin (l.length + 1) → ℚ) j.succ) =
          Fin.tail ξ ⬝ᵥ w := by simp [dotProduct, Fin.tail]
      rw [e, Fin.cons_zero]
      have h3 : classOf (a :: l) ξ = (num (a :: l) : ℚ) * x := by rw [h2]; rfl
      rw [h3]
      field_simp at hsq ⊢
      rw [num_cons] at h2 ⊢
      push_cast at h2 ⊢
      linear_combination hsq - x * hfst - x * h2

/-- An integral covector whose class is divisible by the numerator is the image of an integral
vector. -/
theorem exists_mulVec_eq_of_dvd : ∀ (l : List ℤ), (∀ x ∈ l, (2 : ℤ) ≤ x) →
    ∀ ξ : Fin l.length → ℤ, num l ∣ classOf l ξ →
      ∃ z : Fin l.length → ℤ, chainMatrix l *ᵥ z = ξ ∧
        num l * firstCoord l.length z = classOf l ξ
  | [], _, ξ, _ => ⟨ξ, funext fun j => j.elim0, by simp [firstCoord, classOf]⟩
  | a :: l, hl, ξ, ⟨x, hx⟩ => by
    have hl' : ∀ y ∈ l, (2 : ℤ) ≤ y := fun y hy => hl y (List.mem_cons_of_mem a hy)
    have hq : num l ≠ 0 := (num_pos _ hl').ne'
    have hx' : num l * ξ 0 + classOf l (Fin.tail ξ) = (a * num l - den l) * x := by
      rw [← num_cons, ← hx]; rfl
    obtain ⟨w, hw, hfst⟩ := exists_mulVec_eq_of_dvd l hl' (Fin.tail ξ + atFirst l.length x) <| by
      rw [classOf_add_atFirst]
      exact ⟨a * x - ξ 0, by simp only [Int.cast_id]; linear_combination hx'⟩
    rw [classOf_add_atFirst] at hfst
    refine ⟨Fin.cons x w, ?_, hx.symm⟩
    have e := chainMatrix_cons_mulVec (R := ℤ) a l x w
    simp only [Int.cast_id] at e
    change chainMatrix (a :: l) *ᵥ Fin.cons x w =
      Fin.cons (a * x - firstCoord l.length w) (chainMatrix l *ᵥ w - atFirst l.length x) at e
    rw [e, hw, add_sub_cancel_right]
    refine (congrArg (Fin.cons (α := fun _ => ℤ) · (Fin.tail ξ)) ?_).trans (Fin.cons_self_tail ξ)
    refine mul_left_cancel₀ hq ?_
    simp only [Int.cast_id] at hfst
    linear_combination -hx' - hfst

end FloerLinks.Greene
