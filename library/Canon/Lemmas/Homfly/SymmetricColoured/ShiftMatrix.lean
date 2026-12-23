/-
Matrices that translate the vectors indexing a basis.
-/
import Mathlib.Data.Matrix.Mul

/-!
# Shift matrices

Let the basis of a space be indexed by a finite type `ι` with a map `x` to an additive group `A`.
`shiftMatrix x d α` sends the basis vector of `c` to `α (x c)` times the one of the index `r` with
`x r = x c + d`.  For an injective `x` these compose by adding the shifts, as long as a shift
leaves the index set only with coefficient zero (`IsShiftClosed`).

## Main results

* `shiftMatrix_mul_shiftMatrix`, `IsShiftClosed.add`: composition.
* `shiftMatrix_congr`, `shiftMatrix_mulVec_apply`.
-/

namespace Matrix

variable {K ι A : Type*} [CommRing K] [AddCommGroup A] (x : ι → A)

open Classical in
/-- The matrix that sends `c` to `α (x c)` times the index over `x c + d`. -/
noncomputable def shiftMatrix (d : A) (α : A → K) : Matrix ι ι K :=
  of fun r c => if x r = x c + d then α (x c) else 0

/-- The shift by `d` stays in the index set wherever the coefficient is not zero. -/
def IsShiftClosed (d : A) (α : A → K) : Prop :=
  ∀ c, α (x c) ≠ 0 → ∃ r, x r = x c + d

variable {x}

/-- A shift matrix depends on the coefficient at the indices only. -/
theorem shiftMatrix_congr {d d' : A} {α β : A → K} (hd : d = d') (h : ∀ c, α (x c) = β (x c)) :
    shiftMatrix x d α = shiftMatrix x d' β := by
  ext r c
  subst hd
  simp only [shiftMatrix, of_apply, h c]

/-- The sum of two shift matrices of one shift. -/
theorem shiftMatrix_add (d : A) (α β : A → K) :
    shiftMatrix x d α + shiftMatrix x d β = shiftMatrix x d fun a => α a + β a := by
  ext r c
  simp only [shiftMatrix, of_apply, add_apply]
  split_ifs <;> simp

/-- The difference of two shift matrices of one shift. -/
theorem shiftMatrix_sub (d : A) (α β : A → K) :
    shiftMatrix x d α - shiftMatrix x d β = shiftMatrix x d fun a => α a - β a := by
  ext r c
  simp only [shiftMatrix, of_apply, sub_apply]
  split_ifs <;> simp

/-- A multiple of a shift matrix. -/
theorem smul_shiftMatrix (t : K) (d : A) (α : A → K) :
    t • shiftMatrix x d α = shiftMatrix x d fun a => t * α a := by
  ext r c
  simp only [shiftMatrix, of_apply, smul_apply]
  split_ifs <;> simp

/-- A shift matrix with coefficient zero. -/
theorem shiftMatrix_eq_zero {d : A} {α : A → K} (h : ∀ c, α (x c) = 0) :
    shiftMatrix x d α = 0 := by
  ext r c
  simp [shiftMatrix, h c]

/-- The shift by zero with coefficient one is the identity. -/
theorem shiftMatrix_zero_one [DecidableEq ι] (hx : Function.Injective x) :
    shiftMatrix x (0 : A) (fun _ => (1 : K)) = 1 := by
  ext r c
  simp only [shiftMatrix, of_apply, one_apply, add_zero, hx.eq_iff]

variable [Fintype ι]

/-- Two shift matrices compose to the shift by the sum. -/
theorem shiftMatrix_mul_shiftMatrix (hx : Function.Injective x) {d e : A} {α β : A → K}
    (hβ : IsShiftClosed x e β) :
    shiftMatrix x d α * shiftMatrix x e β = shiftMatrix x (d + e) fun a => α (a + e) * β a := by
  ext r c
  simp only [mul_apply, shiftMatrix, of_apply]
  by_cases hc : β (x c) = 0
  · simp [hc]
  · obtain ⟨y, hy⟩ := hβ c hc
    rw [Finset.sum_eq_single y (fun z _ hz => by
      rw [if_neg fun h : x z = x c + e => hz (hx (h.trans hy.symm)), mul_zero])
      (fun h => absurd (Finset.mem_univ y) h), if_pos hy, hy, add_assoc, add_comm e d]
    split_ifs <;> simp

omit [Fintype ι] in
/-- The composite of two closed shifts is closed. -/
theorem IsShiftClosed.add {d e : A} {α β : A → K} (hα : IsShiftClosed x d α)
    (hβ : IsShiftClosed x e β) : IsShiftClosed x (d + e) fun a => α (a + e) * β a := by
  intro c hc
  obtain ⟨y, hy⟩ := hβ c (right_ne_zero_of_mul hc)
  obtain ⟨r, hr⟩ := hα y (by rw [hy]; exact left_ne_zero_of_mul hc)
  exact ⟨r, by rw [hr, hy, add_assoc, add_comm e d]⟩

omit [Fintype ι] in
/-- A shift by zero is closed. -/
theorem isShiftClosed_zero (α : A → K) : IsShiftClosed x 0 α :=
  fun c _ => ⟨c, (add_zero _).symm⟩

/-- A shift matrix applied to a vector, at an index that is a shift. -/
theorem shiftMatrix_mulVec_apply (hx : Function.Injective x) {d : A} (α : A → K) (y : ι → K)
    {r c : ι} (h : x r = x c + d) : (shiftMatrix x d α *ᵥ y) r = α (x c) * y c := by
  simp only [mulVec, dotProduct, shiftMatrix, of_apply]
  rw [Finset.sum_eq_single c (fun z _ hz => by
    rw [if_neg fun h' : x r = x z + d => hz (hx (add_right_cancel (h'.symm.trans h))), zero_mul])
    (fun h => absurd (Finset.mem_univ c) h), if_pos h]

/-- A shift matrix applied to a vector, at an index that is no shift. -/
theorem shiftMatrix_mulVec_apply_eq_zero {d : A} (α : A → K) (y : ι → K) {r : ι}
    (h : ∀ c, x r ≠ x c + d) : (shiftMatrix x d α *ᵥ y) r = 0 := by
  simp only [mulVec, dotProduct, shiftMatrix, of_apply]
  exact Finset.sum_eq_zero fun z _ => by rw [if_neg (h z), zero_mul]

end Matrix
