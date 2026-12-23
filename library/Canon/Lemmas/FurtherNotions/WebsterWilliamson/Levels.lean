import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Vectors
import Canon.StatementNotions.WebsterWilliamson.DiagramSpace

/-!
# Vectors between the letters, and matrices with given second rows

The coordinates of a braid word give a vector for every strand between two letters. With their help
every second row extends to a matrix of determinant one on which the numbers of the strands act.
-/

open scoped lp ComplexConjugate MatrixGroups
open Soergel WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ}

section Row

variable (r : ℂ × ℂ) (u v : ℓ²(ℕ, ℂ))

/-- The first row of the matrix with a given second row. -/
def upperRow : ℂ × ℂ :=
  (conj r.2 * ‖v‖ ^ 2 / ‖hiVector r u v‖ ^ 2, -(conj r.1 * ‖u‖ ^ 2) / ‖hiVector r u v‖ ^ 2)

variable {r u v}

/-- The matrix has determinant one. -/
theorem upperRow_mul_sub (hr : r ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    (upperRow r u v).1 * r.2 - (upperRow r u v).2 * r.1 = 1 := by
  have h : (‖hiVector r u v‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by simpa using hiVector_ne_zero hr hu hv)
  have h' : (‖hiVector r u v‖ : ℂ) ^ 2 = conj r.1 * r.1 * ‖u‖ ^ 2 + conj r.2 * r.2 * ‖v‖ ^ 2 := by
    rw [Complex.conj_mul', Complex.conj_mul']
    exact_mod_cast norm_sq_copy_add r.1 r.2 u v
  rw [upperRow, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_one_iff_eq h, h']
  ring

/-- The action of the numbers of the strands on the first row. -/
theorem upperRow_smul (r : ℂ × ℂ) (u v : ℓ²(ℕ, ℂ)) (a b c : ℂˣ) :
    upperRow (c * r.1 / a, c * r.2 / b) ((a : ℂ) • u) ((b : ℂ) • v) =
      (b / c * (upperRow r u v).1, a / c * (upperRow r u v).2) := by
  have ha := a.ne_zero
  have hb := b.ne_zero
  have hc := c.ne_zero
  have ha' : conj (a : ℂ) ≠ 0 := by simp
  have hb' : conj (b : ℂ) ≠ 0 := by simp
  have hc' : conj (c : ℂ) ≠ 0 := by simp
  rw [upperRow, upperRow, hiVector_smul]
  simp only [norm_smul]
  push_cast
  simp only [mul_pow, ← Complex.mul_conj', map_div₀, map_mul]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp

/-- The first row depends continuously on the second row and the vectors. -/
theorem continuous_upperRow {X : Type*} [TopologicalSpace X] {r : X → ℂ × ℂ} {u v : X → ℓ²(ℕ, ℂ)}
    (hr : Continuous r) (hu : Continuous u) (hv : Continuous v) (hr₀ : ∀ x, r x ≠ 0)
    (hu₀ : ∀ x, u x ≠ 0) (hv₀ : ∀ x, v x ≠ 0) :
    Continuous fun x ↦ upperRow (r x) (u x) (v x) := by
  have h := continuous_hiVector hr hu hv
  have h₀ (x : X) : ((‖hiVector (r x) (u x) (v x)‖ : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (by simpa using hiVector_ne_zero (hr₀ x) (hu₀ x) (hv₀ x))
  have h₁ := Complex.continuous_conj.comp hr.fst
  have h₂ := Complex.continuous_conj.comp hr.snd
  exact (Continuous.div (by fun_prop) (by fun_prop) h₀).prodMk
    (Continuous.div (by fun_prop) (by fun_prop) h₀)

end Row

/-- The vectors of the strands between two letters. -/
def level : ∀ {w : List (Fin (n - 1) × Bool)}, Coordinates w → Fin (w.length + 1) → Fin n →
    ℓ²(ℕ, ℂ)
  | [], x, _ => x.first
  | _ :: _, x, a => Fin.cases x.first (level x.tail) a

variable {w : List (Fin (n - 1) × Bool)}

/-- The vectors after the last letter are the given ones. -/
theorem level_last (x : Coordinates w) (q : Fin n) : level x (Fin.last _) q = (x.2 q).1 := by
  induction w with
  | nil => rfl
  | cons l w ih => exact ih x.tail

/-- No vector is zero. -/
theorem level_ne_zero (x : Coordinates w) (a : Fin (w.length + 1)) (q : Fin n) :
    level x a q ≠ 0 := by
  induction w with
  | nil => exact x.first_ne_zero q
  | cons l w ih =>
    cases a using Fin.cases with
    | zero => exact x.first_ne_zero q
    | succ a => exact ih x.tail a

/-- The vectors depend continuously on the coordinates. -/
theorem continuous_level (a : Fin (w.length + 1)) (q : Fin n) :
    Continuous fun x : Coordinates w ↦ level x a q := by
  induction w with
  | nil => exact Coordinates.continuous_first q
  | cons l w ih =>
    cases a using Fin.cases with
    | zero => exact Coordinates.continuous_first q
    | succ a => exact (ih a).comp Coordinates.continuous_tail

/-- The numbers of the strands act on the vectors. -/
theorem level_smul (t : torus w) (x : Coordinates w) (a : Fin (w.length + 1)) (q : Fin n) :
    level (t • x) a q = (t.1 a q : ℂ) • level x a q := by
  induction w with
  | nil =>
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 a
    exact x.first_smul t q
  | cons l w ih =>
    cases a using Fin.cases with
    | zero => exact x.first_smul t q
    | succ a => exact ih (tailTorus t) x.tail a

/-- The first row of the matrix of a letter. -/
def firstRow (x : Coordinates w) (a : Fin w.length) : ℂ × ℂ :=
  upperRow (x.1 a).1 (level x a.succ (lo n (w.get a).1)) (level x a.succ (hi n (w.get a).1))

/-- The matrices of determinant one with a given second row. -/
def letterMatrix (x : Coordinates w) (a : Fin w.length) (u : ℂ) : SL(2, ℂ) :=
  ⟨!![(firstRow x a).1 + u * (x.1 a).1.1, (firstRow x a).2 + u * (x.1 a).1.2;
      (x.1 a).1.1, (x.1 a).1.2], by
    rw [Matrix.det_fin_two_of, ← upperRow_mul_sub (x.1 a).2 (level_ne_zero x a.succ _)
      (level_ne_zero x a.succ _), firstRow]
    ring⟩

/-- The first row depends continuously on the coordinates. -/
theorem continuous_firstRow (a : Fin w.length) : Continuous fun x : Coordinates w ↦ firstRow x a :=
  continuous_upperRow (Coordinates.continuous_row a) (continuous_level _ _) (continuous_level _ _)
    (fun x ↦ (x.1 a).2) (fun x ↦ level_ne_zero x _ _) fun x ↦ level_ne_zero x _ _

/-- The matrices depend continuously on the coordinates and the number. -/
theorem continuous_letterMatrix (a : Fin w.length) :
    Continuous fun p : Coordinates w × ℂ ↦ letterMatrix p.1 a p.2 := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  have h₁ := (continuous_firstRow a).comp (continuous_fst (X := Coordinates w) (Y := ℂ))
  have h₂ := (Coordinates.continuous_row a).comp (continuous_fst (X := Coordinates w) (Y := ℂ))
  fin_cases i <;> fin_cases j
  · exact h₁.fst.add (continuous_snd.mul h₂.fst)
  · exact h₁.snd.add (continuous_snd.mul h₂.snd)
  · exact h₂.fst
  · exact h₂.snd

/-- The numbers of the two strands of a letter have the same product before and after it. -/
theorem mul_eq_mul (t : torus w) (a : Fin w.length) :
    (t.1 a.castSucc (lo n (w.get a).1) : ℂ) * t.1 a.castSucc (hi n (w.get a).1) =
      t.1 a.succ (lo n (w.get a).1) * t.1 a.succ (hi n (w.get a).1) := by
  exact_mod_cast congrArg Units.val (t.2 a).2

/-- The action of the numbers of the strands on the first row of the matrix of a letter. -/
theorem firstRow_smul (t : torus w) (x : Coordinates w) (a : Fin w.length) :
    firstRow (t • x) a = (t.1 a.castSucc (lo n (w.get a).1) / t.1 a.succ (lo n (w.get a).1) *
      (firstRow x a).1, t.1 a.castSucc (lo n (w.get a).1) / t.1 a.succ (hi n (w.get a).1) *
        (firstRow x a).2) := by
  have h := mul_eq_mul t a
  have h₁ := (t.1 a.castSucc (hi n (w.get a).1)).ne_zero
  have h₂ := (t.1 a.succ (lo n (w.get a).1)).ne_zero
  have h₃ := (t.1 a.succ (hi n (w.get a).1)).ne_zero
  have h₄ : ((t • x).1 a).1 = (t.1 a.castSucc (hi n (w.get a).1) * (x.1 a).1.1 /
    t.1 a.succ (lo n (w.get a).1), t.1 a.castSucc (hi n (w.get a).1) * (x.1 a).1.2 /
      t.1 a.succ (hi n (w.get a).1)) := rfl
  rw [firstRow, level_smul, level_smul, h₄, upperRow_smul, firstRow]
  congr 2
  · rw [div_eq_div_iff h₁ h₂, h, mul_comm]
  · rw [div_eq_div_iff h₁ h₃, h]

/-- The numbers of the strands act on the matrices. -/
theorem letterMatrix_smul (t : torus w) (x : Coordinates w) (a : Fin w.length) (u : ℂ) :
    (letterMatrix (t • x) a (t.1 a.castSucc (lo n (w.get a).1) /
      t.1 a.castSucc (hi n (w.get a).1) * u) : GL (Fin 2) ℂ) =
      block (w.get a).1 (t.1 a.castSucc) * letterMatrix x a u *
        (block (w.get a).1 (t.1 a.succ))⁻¹ := by
  have h₁ := (t.1 a.castSucc (hi n (w.get a).1)).ne_zero
  ext i j
  simp_rw [block_mul_apply, Units.val_inv_eq_inv_val]
  fin_cases i <;> fin_cases j
  · change (firstRow (t • x) a).1 + _ * (_ * _ / _) =
      t.1 a.castSucc (lo n (w.get a).1) * (_ + _) * (t.1 a.succ (lo n (w.get a).1) : ℂ)⁻¹
    rw [firstRow_smul]
    dsimp only
    field_simp
  · change (firstRow (t • x) a).2 + _ * (_ * _ / _) =
      t.1 a.castSucc (lo n (w.get a).1) * (_ + _) * (t.1 a.succ (hi n (w.get a).1) : ℂ)⁻¹
    rw [firstRow_smul]
    dsimp only
    field_simp
  · exact div_eq_mul_inv _ _
  · exact div_eq_mul_inv _ _

/-- The number that takes the matrix of a letter to another matrix with the same second row. -/
def coefficient (x : Coordinates w) (a : Fin w.length) (M : GL (Fin 2) ℂ) : ℂ :=
  M 0 1 * (firstRow x a).1 - M 0 0 * (firstRow x a).2

/-- The action of the numbers of the strands on the number of a matrix. -/
theorem coefficient_smul (t : torus w) (x : Coordinates w) (a : Fin w.length) (M : GL (Fin 2) ℂ) :
    coefficient (t • x) a (block (w.get a).1 (t.1 a.castSucc) * M *
      (block (w.get a).1 (t.1 a.succ))⁻¹) = t.1 a.castSucc (lo n (w.get a).1) /
        t.1 a.castSucc (hi n (w.get a).1) * coefficient x a M := by
  have h := mul_eq_mul t a
  have h₁ := (t.1 a.castSucc (hi n (w.get a).1)).ne_zero
  have h₂ := (t.1 a.succ (lo n (w.get a).1)).ne_zero
  have h₃ := (t.1 a.succ (hi n (w.get a).1)).ne_zero
  simp_rw [coefficient, block_mul_apply, firstRow_smul, Units.val_inv_eq_inv_val]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  linear_combination (M 0 1 * (firstRow x a).1 - M 0 0 * (firstRow x a).2) * h

/-- Every matrix of determinant one is determined by its second row and a number. -/
theorem letterMatrix_coefficient {x : Coordinates w} {a : Fin w.length} {M : GL (Fin 2) ℂ}
    (hM : M.det = 1) (h₀ : M 1 0 = (x.1 a).1.1) (h₁ : M 1 1 = (x.1 a).1.2) :
    letterMatrix x a (coefficient x a M) = M := by
  have h : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 :=
    (Matrix.det_fin_two M.1).symm.trans (congrArg Units.val hM)
  have h' : (firstRow x a).1 * M 1 1 - (firstRow x a).2 * M 1 0 = 1 := by
    rw [h₀, h₁]
    exact upperRow_mul_sub (x.1 a).2 (level_ne_zero x _ _) (level_ne_zero x _ _)
  ext i j
  fin_cases i <;> fin_cases j
  · change (firstRow x a).1 + (M 0 1 * _ - M 0 0 * _) * (x.1 a).1.1 = M 0 0
    rw [← h₀]
    linear_combination M 0 0 * h' - (firstRow x a).1 * h
  · change (firstRow x a).2 + (M 0 1 * _ - M 0 0 * _) * (x.1 a).1.2 = M 0 1
    rw [← h₁]
    linear_combination M 0 1 * h' - (firstRow x a).2 * h
  · exact h₀.symm
  · exact h₁.symm

end FurtherNotions.WebsterWilliamson
