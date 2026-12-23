/-
The transition matrices between the frames of the sides of positive triangles of flags.
-/
import Canon.Lemmas.FockGoncharov.Crossing
import Mathlib.Analysis.Complex.Basic

/-!
# Transitions between the frames of sides

If the vertex ratios of a triangle of flags are positive, the frame of each of the two other sides
is a real matrix times the frame of the first one, triangular after a reversal of the rows and with
one sign in each row, alternating from row to row.  If the edge ratios of two triangles along a
side are positive, the two frames of the side differ by an antidiagonal real matrix of alternating
signs.  The proof is the three-term relation between the minors.

## Main statements

* `FockGoncharov.IsPositiveFrames.exists_lowerTurn`, `exists_upperTurn`: the turns.
* `FockGoncharov.exists_crossing`: the crossing of a side.
-/

open Matrix
open scoped MatrixGroups

namespace FockGoncharov

variable {m : ℕ}

/-- A real matrix as a complex one. -/
noncomputable def complexMatrix (N : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  N.map Complex.ofRealHom

/-- A real antidiagonal matrix of alternating signs. -/
def IsCrossing (N : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j : Fin m, if j = i.rev then 0 < (-1) ^ (i : ℕ) * N i j else N i j = 0

/-- A real matrix supported above the antidiagonal with rows of alternating signs. -/
def IsLowerTurn (N : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j : Fin m, if j ≤ i.rev then 0 < (-1) ^ (i : ℕ) * N i j else N i j = 0

/-- A real matrix supported below the antidiagonal with rows of alternating signs. -/
def IsUpperTurn (N : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j : Fin m, if i.rev ≤ j then 0 < (-1) ^ (i : ℕ) * N i j else N i j = 0

/-- Three frames are positive: generic, with positive vertex ratios. -/
def IsPositiveFrames (g : Fin 3 → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  IsGenericFrames g ∧ ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = m →
    ∃ r : ℝ, 0 < r ∧ frameVertexRatio g a b c = r

theorem IsPositiveFrames.rotate {g : Fin 3 → Matrix (Fin m) (Fin m) ℂ} (hg : IsPositiveFrames g) :
    IsPositiveFrames (rotateFrames g) := by
  refine ⟨hg.1.rotate, fun a b c ha hb hc h => ?_⟩
  rw [frameVertexRatio_rotateFrames g hc ha hb (by omega)]
  exact hg.2 c a b hc ha hb (by omega)

section relation

variable {K : Type*} [Field K] (g : Fin 3 → Matrix (Fin m) (Fin m) K)

/-- The factor of the three-term relation. -/
def rowFactor (a b c : ℕ) : K :=
  frameMinor g (a + 1) b (c + 1) * frameMinor g a (b + 1) (c + 1) /
    (frameMinor g (a + 1) (b + 1) c * frameMinor g a b (c + 2))

variable {g}

/-- **The three-term relation between forms.** -/
theorem frameRow_succ (hg : IsGenericFrames g) {a b c : ℕ} (h : a + b + c + 2 = m) :
    frameRow g a b (c + 1) =
      rowFactor g a b c • (frameRow g a (b + 1) c + frameRow g (a + 1) b c) := by
  set A := prefixCols (g 0) a
  set C := prefixCols (g 1) b
  set D := prefixCols (g 2) c
  set p := colVec (g 0) a
  set q := colVec (g 1) b
  set r := colVec (g 2) c
  set l := A ++ (C ++ D)
  have hl : l.length + 2 = m := by simp [l, A, C, D]; omega
  have sq : ∀ n : ℕ, ((-1 : K) ^ n) ^ 2 = 1 := fun n => by rw [← pow_mul, mul_comm, pow_mul]; simp
  have e110 : frameMinor g (a + 1) (b + 1) c = (-1) ^ b * rowsDet (l ++ [p, q]) := by
    have h1 := rowsDet_move (A ++ p :: C) D [] q (by simp [A, C, D]; omega)
    have h2 := rowsDet_move A (C ++ D) [q] p (by simp [A, C, D]; omega)
    simp only [List.append_assoc, List.cons_append, List.length_append,
      length_prefixCols, A, C, D, List.append_nil] at h1 h2
    simp only [frameMinor, prefixCols_succ, List.append_assoc, List.cons_append, List.nil_append,
      l, A, C, D, p, q] at h1 h2 ⊢
    rw [h1, h2, pow_add]
    linear_combination ((-1 : K) ^ b * rowsDet (A ++ (C ++ (D ++ [p, q])))) * sq c
  have e011 : frameMinor g a (b + 1) (c + 1) = (-1) ^ c * rowsDet (l ++ [q, r]) := by
    have h1 := rowsDet_move (A ++ C) D [r] q (by simp [A, C, D]; omega)
    simp only [frameMinor, prefixCols_succ, List.append_assoc, List.cons_append, List.nil_append,
      length_prefixCols, l, A, C, D, q, r] at h1 ⊢
    exact h1
  have e101 : frameMinor g (a + 1) b (c + 1) = (-1) ^ (b + c) * rowsDet (l ++ [p, r]) := by
    have h1 := rowsDet_move A (C ++ D) [r] p (by simp [A, C, D]; omega)
    simp only [frameMinor, prefixCols_succ, List.append_assoc, List.cons_append, List.nil_append,
      List.length_append, length_prefixCols, l, A, C, D, p, r] at h1 ⊢
    exact h1
  have f001 : ∀ j, frameCovector g a b (c + 1) j = rowsDet (l ++ [r, Pi.single j 1]) := fun j => by
    simp only [frameCovector, prefixCols_succ, List.append_assoc, List.cons_append,
      List.nil_append, l, A, C, D, r]
  have f010 : ∀ j, frameCovector g a (b + 1) c j =
      (-1) ^ c * rowsDet (l ++ [q, Pi.single j 1]) := fun j => by
    have h1 := rowsDet_move (A ++ C) D [Pi.single j 1] q (by simp [A, C, D]; omega)
    simp only [frameCovector, prefixCols_succ, List.append_assoc, List.cons_append,
      List.nil_append, length_prefixCols, l, A, C, D, q] at h1 ⊢
    exact h1
  have f100 : ∀ j, frameCovector g (a + 1) b c j =
      (-1) ^ (b + c) * rowsDet (l ++ [p, Pi.single j 1]) := fun j => by
    have h1 := rowsDet_move A (C ++ D) [Pi.single j 1] p (by simp [A, C, D]; omega)
    simp only [frameCovector, prefixCols_succ, List.append_assoc, List.cons_append,
      List.nil_append, List.length_append, length_prefixCols, l, A, C, D, p] at h1 ⊢
    exact h1
  have hpq : rowsDet (l ++ [p, q]) ≠ 0 := by
    intro h0
    exact hg (a + 1) (b + 1) c (by omega) (by rw [e110, h0, mul_zero])
  have n110 := hg (a + 1) (b + 1) c (by omega)
  have n101 := hg (a + 1) b (c + 1) (by omega)
  have n011 := hg a (b + 1) (c + 1) (by omega)
  have n002 := hg a b (c + 2) (by omega)
  funext j
  have hpl := rowsDet_plucker l hl p q r (Pi.single j 1) hpq
  rw [rowsDet_swap l [] r p (by omega)] at hpl
  have key : frameMinor g (a + 1) (b + 1) c * frameCovector g a b (c + 1) j =
      frameMinor g (a + 1) b (c + 1) * frameCovector g a (b + 1) c j -
        frameMinor g a (b + 1) (c + 1) * frameCovector g (a + 1) b c j := by
    rw [e110, e101, e011, f001, f010, f100, pow_add]
    linear_combination (-1 : K) ^ b * hpl +
      (-1 : K) ^ b * (rowsDet (l ++ [q, r]) * rowsDet (l ++ [p, Pi.single j 1]) -
        rowsDet (l ++ [p, r]) * rowsDet (l ++ [q, Pi.single j 1])) * sq c
  simp only [frameRow, rowFactor, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    show c + 1 + 1 = c + 2 from rfl, pow_succ]
  field_simp
  linear_combination key

/-- Neighbouring factors differ by a vertex ratio. -/
theorem rowFactor_succ (hg : IsGenericFrames g) {a b c : ℕ} (h : a + b + c + 3 = m) :
    rowFactor g (a + 1) b c * frameVertexRatio g (a + 1) (b + 1) (c + 1) =
      rowFactor g a (b + 1) c := by
  simp only [rowFactor, frameVertexRatio, Nat.add_sub_cancel]
  have h1 := hg (a + 1 + 1) b (c + 1) (by omega)
  have h2 := hg (a + 1) (b + 1) (c + 1) (by omega)
  have h3 := hg (a + 1 + 1) (b + 1) c (by omega)
  have h4 := hg (a + 1) b (c + 2) (by omega)
  have h5 := hg (a + 1) (b + 1 + 1) c (by omega)
  have h6 := hg a (b + 1) (c + 1 + 1) (by omega)
  field_simp

end relation

variable {g : Fin 3 → Matrix (Fin m) (Fin m) ℂ}

/-- The factors of one row have one phase. -/
theorem exists_rowFactor_eq (hg : IsPositiveFrames g) {a b c : ℕ} (h : a + b + c + 2 = m) :
    ∃ r : ℝ, 0 < r ∧ rowFactor g a b c = rowFactor g 0 (a + b) c * r := by
  induction a generalizing b with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ a ih =>
    obtain ⟨r, hr, hr'⟩ := ih (b := b + 1) (by omega)
    obtain ⟨x, hx, hx'⟩ := hg.2 (a + 1) (b + 1) (c + 1) (by omega) (by omega) (by omega) (by omega)
    refine ⟨r / x, div_pos hr hx, ?_⟩
    have h1 := rowFactor_succ hg.1 (show a + b + c + 3 = m by omega)
    rw [hx', hr'] at h1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [Complex.ofReal_div, show a + 1 + b = a + (b + 1) by omega]
    field_simp
    exact h1

/-- **Expansion of the forms.**  The form `(a, b, c)` is a positive combination of the basis forms
`a, …, a + c`, up to a factor depending on `c`. -/
theorem exists_frameRow_eq (hg : IsPositiveFrames g) {c : ℕ} (hc : c < m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ a b, a + b + c + 1 = m → ∃ w : Fin m → ℝ,
      (∀ j : Fin m, if a ≤ j ∧ (j : ℕ) ≤ a + c then 0 < w j else w j = 0) ∧
        frameRow g a b c = κ • ((fun j => (w j : ℂ)) ᵥ* frameMatrix g) := by
  induction c with
  | zero =>
    refine ⟨1, one_ne_zero, fun a b h => ⟨Pi.single ⟨a, by omega⟩ 1, fun j => ?_, ?_⟩⟩
    · split_ifs with hj
      · have e : j = ⟨a, by omega⟩ := Fin.ext (by simp only; omega)
        simp [e]
      · refine Pi.single_eq_of_ne (fun hj' => hj ?_) _
        simp [hj']
    · have e : (fun j : Fin m => ((Pi.single (⟨a, by omega⟩ : Fin m) (1 : ℝ) : Fin m → ℝ) j : ℂ))
          = Pi.single (⟨a, by omega⟩ : Fin m) (1 : ℂ) := funext fun j => by
        by_cases hj : j = ⟨a, by omega⟩
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      rw [e, one_smul, Matrix.single_one_vecMul]
      show frameRow g a b 0 = frameRow g a (m - 1 - a) 0
      rw [show m - 1 - a = b by omega]
  | succ c ih =>
    obtain ⟨κ, hκ, hκ'⟩ := ih (by omega)
    refine ⟨rowFactor g 0 (m - 2 - c) c * κ, mul_ne_zero ?_ hκ, fun a b h => ?_⟩
    · exact div_ne_zero (mul_ne_zero (hg.1 _ _ _ (by omega)) (hg.1 _ _ _ (by omega)))
        (mul_ne_zero (hg.1 _ _ _ (by omega)) (hg.1 _ _ _ (by omega)))
    obtain ⟨w, hw, hw'⟩ := hκ' a (b + 1) (by omega)
    obtain ⟨v, hv, hv'⟩ := hκ' (a + 1) b (by omega)
    obtain ⟨r, hr, hr'⟩ := exists_rowFactor_eq hg (show a + b + c + 2 = m by omega)
    refine ⟨fun j => r * (w j + v j), fun j => ?_, ?_⟩
    · have h1 := hw j
      have h2 := hv j
      split_ifs with hj
      · refine mul_pos hr ?_
        split_ifs at h1 h2 with h3 h4
        · positivity
        · linarith
        · linarith
        · exfalso; omega
      · rw [if_neg (fun h3 => hj (by omega))] at h1 h2
        simp [h1, h2]
    · have e : (fun j => ((r * (w j + v j) : ℝ) : ℂ)) =
          (r : ℂ) • ((fun j => (w j : ℂ)) + fun j => (v j : ℂ)) := funext fun j => by simp
      rw [frameRow_succ hg.1 (by omega), hw', hv', e, hr', show a + b = m - 2 - c by omega,
        Matrix.smul_vecMul, Matrix.add_vecMul]
      module

/-- A form with the expansion `w`, normalised to `s` at a vector that goes to the basis vector
`p`. -/
theorem normalised_form_eq {F : Matrix (Fin m) (Fin m) ℂ} {v u : Fin m → ℂ} {p : Fin m}
    {κ₀ k : ℂ} (hv : F *ᵥ v = Pi.single p κ₀) (w : Fin m → ℝ) (hw : w p ≠ 0)
    (hk : k ≠ 0) (hκ : κ₀ ≠ 0) (hu : u = k • ((fun j => (w j : ℂ)) ᵥ* F)) (s : ℂ) :
    (s / (u ⬝ᵥ v)) • u = κ₀⁻¹ • (s • ((fun j => ((w j / w p : ℝ) : ℂ)) ᵥ* F)) := by
  have h1 : u ⬝ᵥ v = k * ((w p : ℂ) * κ₀) := by
    rw [hu, smul_dotProduct, ← Matrix.dotProduct_mulVec, hv, dotProduct_single, smul_eq_mul]
  have e : (fun j => ((w j / w p : ℝ) : ℂ)) = (w p : ℂ)⁻¹ • fun j => (w j : ℂ) :=
    funext fun j => by simp [div_eq_inv_mul]
  have hwp : (w p : ℂ) ≠ 0 := by exact_mod_cast hw
  rw [h1, e, Matrix.smul_vecMul, hu, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

/-- **The turn to the next side.** -/
theorem IsPositiveFrames.exists_lowerTurn (hg : IsPositiveFrames g) (hm : 0 < m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∃ N, IsLowerTurn N ∧
      frameMatrix (rotateFrames g) = κ • (complexMatrix N * frameMatrix g) := by
  obtain ⟨κ₀, hκ₀, hv⟩ := frameMatrix_mulVec_first hg.1 hm
  have key : ∀ i : Fin m, ∃ w : Fin m → ℝ,
      (∀ j : Fin m, if j ≤ i.rev then 0 < w j else w j = 0) ∧
      frameMatrix (rotateFrames g) i =
        κ₀⁻¹ • ((-1 : ℂ) ^ (i : ℕ) • ((fun j => (w j : ℂ)) ᵥ* frameMatrix g)) := by
    intro i
    obtain ⟨κ, hκ, hκ'⟩ := exists_frameRow_eq hg (c := m - 1 - i) (by omega)
    obtain ⟨w, hw, hw'⟩ := hκ' 0 i (by omega)
    have hw0 : 0 < w ⟨0, hm⟩ := by
      have h1 := hw ⟨0, hm⟩
      rwa [if_pos ⟨le_rfl, Nat.zero_le _⟩] at h1
    refine ⟨fun j => w j / w ⟨0, hm⟩, fun j => ?_, ?_⟩
    · have h1 := hw j
      have hrev : (i.rev : ℕ) = m - 1 - i := by simp [Fin.val_rev]; omega
      split_ifs at h1 ⊢ with h2 h3
      · exact div_pos h1 hw0
      · exfalso; rw [Fin.le_def] at h2; omega
      · exfalso; rw [Fin.le_def] at *; omega
      · simp [h1]
    have hu : frameCovector g 0 i (m - 1 - i) =
        (frameMinor g 0 i (m - 1 - i + 1) * κ) • ((fun j => (w j : ℂ)) ᵥ* frameMatrix g) := by
      rw [mul_smul, ← hw', frameRow, smul_smul, pow_zero,
        mul_one_div_cancel (hg.1 _ _ _ (by omega)), one_smul]
    have e := normalised_form_eq hv w hw0.ne'
      (mul_ne_zero (hg.1 _ _ _ (by omega)) hκ) hκ₀ hu ((-1 : ℂ) ^ (i : ℕ))
    rw [frameCovector_dotProduct g (by omega)] at e
    refine Eq.trans ?_ e
    show frameRow (rotateFrames g) i (m - 1 - i) 0 = _
    simp only [frameRow, frameMinor, rotateFrames_zero, rotateFrames_one,
      rotateFrames_two, prefixCols_succ, prefixCols_zero, List.nil_append]
    rfl
  choose w hw hrow using key
  refine ⟨κ₀⁻¹, inv_ne_zero hκ₀, Matrix.of fun i j => (-1) ^ (i : ℕ) * w i j, fun i j => ?_, ?_⟩
  · have h1 := hw i j
    simp only [Matrix.of_apply]
    split_ifs at h1 ⊢
    · rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      exact h1
    · simp [h1]
  · ext i j
    rw [hrow]
    simp [complexMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

/-- **The turn to the previous side.** -/
theorem IsPositiveFrames.exists_upperTurn (hg : IsPositiveFrames g) (hm : 0 < m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∃ N, IsUpperTurn N ∧
      frameMatrix (rotateFrames (rotateFrames g)) = κ • (complexMatrix N * frameMatrix g) := by
  obtain ⟨κ₀, hκ₀, hv⟩ := frameMatrix_mulVec_second hg.1 hm
  have key : ∀ i : Fin m, ∃ w : Fin m → ℝ,
      (∀ j : Fin m, if i.rev ≤ j then 0 < w j else w j = 0) ∧
      frameMatrix (rotateFrames (rotateFrames g)) i =
        κ₀⁻¹ • ((-1 : ℂ) ^ (i : ℕ) • ((fun j => (w j : ℂ)) ᵥ* frameMatrix g)) := by
    intro i
    set a := m - 1 - (i : ℕ) with ha
    obtain ⟨κ, hκ, hκ'⟩ := exists_frameRow_eq hg (c := (i : ℕ)) i.2
    obtain ⟨w, hw, hw'⟩ := hκ' a 0 (by omega)
    have hw0 : 0 < w ⟨m - 1, by omega⟩ := by
      have h1 := hw ⟨m - 1, by omega⟩
      rwa [if_pos ⟨by simp only; omega, by simp only; omega⟩] at h1
    refine ⟨fun j => w j / w ⟨m - 1, by omega⟩, fun j => ?_, ?_⟩
    · have h1 := hw j
      have hrev : (i.rev : ℕ) = a := by simp [Fin.val_rev]; omega
      split_ifs at h1 ⊢ with h2 h3
      · exact div_pos h1 hw0
      · exfalso; rw [Fin.le_def] at h2; omega
      · exfalso; rw [Fin.le_def] at *; omega
      · simp [h1]
    have hu : frameCovector g a 0 i =
        (frameMinor g a 0 ((i : ℕ) + 1) / (-1) ^ a * κ) •
          ((fun j => (w j : ℂ)) ᵥ* frameMatrix g) := by
      rw [mul_smul, ← hw', frameRow, smul_smul]
      convert (one_smul ℂ (frameCovector g a 0 i)).symm using 2
      have := hg.1 a 0 ((i : ℕ) + 1) (by omega)
      field_simp
    have e := normalised_form_eq hv w hw0.ne'
      (mul_ne_zero (div_ne_zero (hg.1 _ _ _ (by omega)) (pow_ne_zero _ (by norm_num))) hκ) hκ₀ hu
      ((-1 : ℂ) ^ (i : ℕ))
    refine Eq.trans ?_ e
    have hswap : ∀ x : Fin m → ℂ,
        rowsDet (prefixCols (g 2) i ++ (prefixCols (g 0) a ++ [x])) =
          (-1) ^ ((i : ℕ) * a) * rowsDet (prefixCols (g 0) a ++ (prefixCols (g 2) i ++ [x])) :=
      fun x => by
        have h1 := rowsDet_append_comm [] (prefixCols (g 2) i) (prefixCols (g 0) a) [x]
          (by simp; omega)
        simpa using h1
    show frameRow (rotateFrames (rotateFrames g)) i a 0 = _
    rw [frameCovector_dotProduct g (by omega)]
    ext j
    simp only [frameRow, frameMinor, frameCovector, Pi.smul_apply, smul_eq_mul, rotateFrames,
      prefixCols_succ, prefixCols_zero, List.nil_append, Fin.isValue,
      show (0 : Fin 3) + 1 + 1 = 2 from rfl, show (1 : Fin 3) + 1 + 1 = 0 from rfl,
      show (2 : Fin 3) + 1 + 1 = 1 from rfl]
    rw [hswap, hswap]
    have h1 : ((-1 : ℂ) ^ ((i : ℕ) * a)) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  choose w hw hrow using key
  refine ⟨κ₀⁻¹, inv_ne_zero hκ₀, Matrix.of fun i j => (-1) ^ (i : ℕ) * w i j, fun i j => ?_, ?_⟩
  · have h1 := hw i j
    simp only [Matrix.of_apply]
    split_ifs at h1 ⊢
    · rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      exact h1
    · simp [h1]
  · ext i j
    rw [hrow]
    simp [complexMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

/-- **The crossing of a side.** -/
theorem exists_crossing {t : Matrix (Fin m) (Fin m) ℂ} (hg : IsGenericFrames g)
    (hg' : IsGenericFrames ![g 1, g 0, t]) (hm : 0 < m)
    (hX : ∀ a, 0 < a → a < m → ∃ x : ℝ, 0 < x ∧ frameEdgeRatio g t a = x) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∃ N, IsCrossing N ∧
      frameMatrix ![g 1, g 0, t] = κ • (complexMatrix N * frameMatrix g) := by
  obtain ⟨κ, hκ, h⟩ := frameMatrix_crossing hg hg' hm
  choose! x hx hx' using hX
  refine ⟨κ, hκ, crossMatrix x, fun i j => ?_, ?_⟩
  · simp only [crossMatrix, Matrix.of_apply]
    split_ifs
    · rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      exact Finset.prod_pos fun k hk =>
        hx _ (Nat.succ_pos k) (by have := Finset.mem_range.1 hk; omega)
    · rfl
  · rw [h]
    congr 2
    ext i j
    simp only [complexMatrix, crossMatrix, Matrix.of_apply, Matrix.map_apply]
    split_ifs
    · simp only [map_mul, map_pow, map_neg, map_one, map_prod, Complex.ofRealHom_eq_coe]
      congr 1
      exact Finset.prod_congr rfl fun k hk =>
        hx' _ (Nat.succ_pos k) (by have := Finset.mem_range.1 hk; omega)
    · simp

end FockGoncharov
