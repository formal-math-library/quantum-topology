/-
Integral matrices over the finite quotients of a group that are made of translations.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Approximable
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Integral matrices made of translations

Families of integral matrices over the finite quotients of a group that are sums of right
translations by elements of the group.  Their operators commute with left translations, are
bounded uniformly and approximable.

## Main definitions

* `Canon.ProfiniteBoundary.step`, `Canon.ProfiniteBoundary.stencils`: the matrices;
* `Canon.ProfiniteBoundary.op`: the operator of an integral matrix;
* `Canon.ProfiniteBoundary.shift`: left translations.
-/

open Finset Module
open scoped RealInnerProductSpace

namespace Canon.ProfiniteBoundary

variable {J : Type*} {G : J → Type*} [∀ j, Group (G j)] [∀ j, DecidableEq (G j)]
  {Y : Type*} [Group Y] (φ : ∀ j, Y →* G j)
  {ι κ ρ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]

/-- The integral matrix that sends the vector at `(i, g)` to that at `(k, g * φ y)`. -/
def step (i : ι) (k : κ) (y : Y) (j : J) : Matrix (κ × G j) (ι × G j) ℤ :=
  Matrix.of fun p q => if p.1 = k ∧ q.1 = i ∧ p.2 = q.2 * φ j y then 1 else 0

/-- The families of integral matrices made of steps. -/
def stencils : AddSubgroup (∀ j, Matrix (κ × G j) (ι × G j) ℤ) :=
  AddSubgroup.closure (Set.range fun a : ι × κ × Y => step φ a.1 a.2.1 a.2.2)

/-- The operator of an integral matrix. -/
noncomputable def op {m n : Type*} [Fintype n] [DecidableEq n] (D : Matrix m n ℤ) :
    EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m :=
  Matrix.toEuclideanLin (D.map (Int.cast : ℤ → ℝ))

variable {φ}

/-- The entries of a step. -/
theorem step_apply (i : ι) (k : κ) (y : Y) (j : J) (p : κ × G j) (q : ι × G j) :
    step φ i k y j p q = if p.1 = k ∧ q.1 = i ∧ p.2 = q.2 * φ j y then 1 else 0 := rfl

/-- Steps are made of steps. -/
theorem step_mem (i : ι) (k : κ) (y : Y) : step φ i k y ∈ stencils φ :=
  AddSubgroup.subset_closure ⟨(i, k, y), rfl⟩

/-- The transpose of a step is a step. -/
theorem transpose_step (i : ι) (k : κ) (y : Y) (j : J) :
    (step φ i k y j).transpose = step φ k i y⁻¹ j := by
  ext p q
  simp only [step, Matrix.transpose_apply, Matrix.of_apply, map_inv, eq_mul_inv_iff_mul_eq]
  congr 1
  exact propext ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

/-- Transposes of families made of steps are made of steps. -/
theorem transpose_mem {D : ∀ j, Matrix (κ × G j) (ι × G j) ℤ} (hD : D ∈ stencils φ) :
    (fun j => (D j).transpose) ∈ stencils φ := by
  induction hD using AddSubgroup.closure_induction with
  | mem D h =>
    obtain ⟨⟨i, k, y⟩, rfl⟩ := h
    simp_rw [transpose_step]
    exact step_mem _ _ _
  | zero => exact zero_mem _
  | add D D' _ _ h h' => exact add_mem h h'
  | neg D _ h => exact neg_mem h

variable [∀ j, Fintype (G j)] [Fintype ι] 

/-- The operator of a sum. -/
theorem op_add {m n : Type*} [Fintype n] [DecidableEq n] (D D' : Matrix m n ℤ) :
    op (D + D') = op D + op D' := by
  rw [op, op, op, Matrix.map_add _ Int.cast_add, map_add]

/-- The operator of a negative. -/
theorem op_neg {m n : Type*} [Fintype n] [DecidableEq n] (D : Matrix m n ℤ) :
    op (-D) = -op D := by
  rw [op, op, Matrix.map_neg _ Int.cast_neg, map_neg]

/-- The operator of zero. -/
theorem op_zero {m n : Type*} [Fintype n] [DecidableEq n] :
    op (0 : Matrix m n ℤ) = 0 := by
  simp [op]

/-- The entries of the image of a vector. -/
theorem op_apply {m n : Type*} [Fintype n] [DecidableEq n] (D : Matrix m n ℤ)
    (v : EuclideanSpace ℝ n) (p : m) : op D v p = ∑ q, (D p q : ℝ) * v q := by
  simp [op, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- A step takes a coordinate to another one and translates it. -/
theorem op_step_apply (i : ι) (k : κ) (y : Y) (j : J) (v : EuclideanSpace ℝ (ι × G j))
    (p : κ × G j) :
    op (step φ i k y j) v p = if p.1 = k then v (i, p.2 * (φ j y)⁻¹) else 0 := by
  rw [op_apply, Finset.sum_eq_single (i, p.2 * (φ j y)⁻¹)]
  · simp [step]
  · intro q _ hq
    have : ¬ (p.1 = k ∧ q.1 = i ∧ p.2 = q.2 * φ j y) := fun h =>
      hq (Prod.ext h.2.1 (by rw [h.2.2, mul_inv_cancel_right]))
    simp [step, this]
  · simp

/-- A step on a basis vector. -/
theorem op_step_single (i i' : ι) (k : κ) (y : Y) (j : J) (g : G j) :
    op (step φ i k y j) (EuclideanSpace.single (i', g) 1) =
      if i' = i then EuclideanSpace.single (k, g * φ j y) 1 else 0 := by
  ext p
  rw [op_step_apply]
  rcases eq_or_ne i' i with rfl | h
  · simp only [if_true, PiLp.single_apply, Prod.ext_iff, true_and, mul_inv_eq_iff_eq_mul]
    split_ifs <;> simp_all
  · simp [h, h.symm]

/-- Left translation on the functions of a quotient. -/
noncomputable def shift {j : J} (h : G j) :
    EuclideanSpace ℝ (ι × G j) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × G j) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((Equiv.refl ι).prodCongr (Equiv.mulLeft h))

/-- Left translation of a basis vector. -/
theorem shift_single {j : J} (h : G j) (i : ι) (g : G j) :
    shift h (EuclideanSpace.single (i, g) 1) = EuclideanSpace.single (i, h * g) 1 := by
  simp [shift]

omit [DecidableEq ι] [∀ j, DecidableEq (G j)] in
/-- The entries of a translated vector. -/
theorem shift_apply {j : J} (h : G j) (v : EuclideanSpace ℝ (ι × G j)) (p : ι × G j) :
    shift h v p = v (p.1, h⁻¹ * p.2) := by
  simp [shift, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Prod.map]

variable [Fintype κ]

/-- Operators made of steps commute with left translations. -/
theorem op_shift {D : ∀ j, Matrix (κ × G j) (ι × G j) ℤ} (hD : D ∈ stencils φ) (j : J) (h : G j)
    (v : EuclideanSpace ℝ (ι × G j)) : op (D j) (shift h v) = shift h (op (D j) v) := by
  induction hD using AddSubgroup.closure_induction with
  | mem D hD =>
    obtain ⟨⟨i, k, y⟩, rfl⟩ := hD
    ext p
    simp [op_step_apply, shift_apply, mul_assoc]
  | zero => simp [op_zero]
  | add D D' _ _ h h' => simp [op_add, h, h']
  | neg D _ h => simp [op_neg, h]

/-- Operators made of steps are bounded uniformly. -/
theorem exists_norm_op_le {D : ∀ j, Matrix (κ × G j) (ι × G j) ℤ} (hD : D ∈ stencils φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j v, ‖op (D j) v‖ ≤ C * ‖v‖ := by
  induction hD using AddSubgroup.closure_induction with
  | mem D hD =>
    obtain ⟨⟨i, k, y⟩, rfl⟩ := hD
    refine ⟨1, zero_le_one, fun j v => ?_⟩
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ p, ‖op (step φ i k y j) v p‖ ^ 2
        = ∑ g, ‖v (i, g * (φ j y)⁻¹)‖ ^ 2 := by
          simp_rw [op_step_apply, Fintype.sum_prod_type]
          rw [sum_eq_single k (fun k' _ hk => by simp [hk]) (by simp)]
          simp
      _ = ∑ g, ‖v (i, g)‖ ^ 2 := 
          Equiv.sum_comp (Equiv.mulRight (φ j y)⁻¹) fun g => ‖v (i, g)‖ ^ 2
      _ ≤ ∑ i, ∑ g, ‖v (i, g)‖ ^ 2 :=
          single_le_sum (f := fun i => ∑ g, ‖v (i, g)‖ ^ 2)
            (fun i _ => sum_nonneg fun g _ => sq_nonneg _) (mem_univ i)
      _ = _ := (Fintype.sum_prod_type fun q => ‖v q‖ ^ 2).symm
  | zero => exact ⟨0, le_rfl, fun j v => by simp [op_zero]⟩
  | add D D' _ _ h h' =>
    obtain ⟨C, hC, h⟩ := h
    obtain ⟨C', hC', h'⟩ := h'
    refine ⟨C + C', add_nonneg hC hC', fun j v => ?_⟩
    simp only [Pi.add_apply, op_add, LinearMap.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h j v) (h' j v))
  | neg D _ h => simpa [op_neg] using h

omit [Fintype ι] in
/-- The product of two steps. -/
theorem step_mul_step (i : ι) (k k' : κ) (r : ρ) (y y' : Y) (j : J) :
    step φ k' r y' j * step φ i k y j = if k = k' then step φ i r (y * y') j else 0 := by
  ext p q
  rw [Matrix.mul_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single (k, q.2 * φ j y)]
    · simp only [step_apply, map_mul, mul_assoc]
      split_ifs <;> simp_all
    · intro a _ ha
      have : ¬ (a.1 = k ∧ q.1 = i ∧ a.2 = q.2 * φ j y) := fun h => ha (Prod.ext h.1 h.2.2)
      simp [step_apply, this]
    · simp
  · refine Finset.sum_eq_zero fun a _ => ?_
    simp only [step_apply]
    split_ifs <;> simp_all

omit [Fintype ι] in
/-- Products of families made of steps are made of steps. -/
theorem mul_mem_stencils {D : ∀ j, Matrix (ρ × G j) (κ × G j) ℤ} (hD : D ∈ stencils φ)
    {D' : ∀ j, Matrix (κ × G j) (ι × G j) ℤ} (hD' : D' ∈ stencils φ) :
    (fun j => D j * D' j) ∈ stencils φ := by
  induction hD using AddSubgroup.closure_induction with
  | mem D hD =>
    obtain ⟨⟨k', r, y'⟩, rfl⟩ := hD
    induction hD' using AddSubgroup.closure_induction with
    | mem D hD =>
      obtain ⟨⟨i, k, y⟩, rfl⟩ := hD
      simp_rw [step_mul_step]
      split_ifs
      exacts [step_mem _ _ _, zero_mem _]
    | zero =>
      simp only [Pi.zero_apply, Matrix.mul_zero]
      exact zero_mem _
    | add D D' _ _ h h' =>
      simp only [Pi.add_apply, Matrix.mul_add]
      exact add_mem h h'
    | neg D _ h =>
      simp only [Pi.neg_apply, Matrix.mul_neg]
      exact neg_mem h
  | zero =>
    simp only [Pi.zero_apply, Matrix.zero_mul]
    exact zero_mem _
  | add D D' _ _ h h' =>
    simp only [Pi.add_apply, Matrix.add_mul]
    exact add_mem h h'
  | neg D _ h =>
    simp only [Pi.neg_apply, Matrix.neg_mul]
    exact neg_mem h

end Canon.ProfiniteBoundary
