import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Bounded separated families for positive definite forms

* `GarsideBaxter.sq_dotProduct_mulVec_le`: the Cauchy–Schwarz inequality of a positive
  semidefinite real matrix.
* `GarsideBaxter.finite_of_bounded_of_separated`: a family of vectors that is bounded and
  separated for a positive definite form is finite.
-/

open Matrix

namespace GarsideBaxter

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- The form of a symmetric real matrix is symmetric. -/
theorem dotProduct_mulVec_comm (hA : A.IsHermitian) (x y : ι → ℝ) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  conv_rhs => rw [dotProduct_mulVec, ← mulVec_transpose, show Aᵀ = A by simpa using hA.eq,
    dotProduct_comm]

/-- The **Cauchy–Schwarz inequality** of a positive semidefinite real matrix. -/
theorem sq_dotProduct_mulVec_le (hA : A.PosSemidef) (x y : ι → ℝ) :
    (x ⬝ᵥ A *ᵥ y) ^ 2 ≤ (x ⬝ᵥ A *ᵥ x) * (y ⬝ᵥ A *ᵥ y) := by
  have h : ∀ c : ℝ,
      0 ≤ x ⬝ᵥ A *ᵥ x * (c * c) + 2 * (x ⬝ᵥ A *ᵥ y) * c + y ⬝ᵥ A *ᵥ y := fun c => by
    have := hA.dotProduct_mulVec_nonneg (c • x + y)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_comm hA.1 y x] at this
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  linarith

/-- A small value of a positive semidefinite form has a small image under the matrix. -/
theorem sq_mulVec_apply_le [DecidableEq ι] (hA : A.PosSemidef) (y : ι → ℝ) (t : ι) :
    (A *ᵥ y) t ^ 2 ≤ A t t * (y ⬝ᵥ A *ᵥ y) := by
  simpa [mulVec_single] using sq_dotProduct_mulVec_le hA (Pi.single t 1) y

/-- **Bounded separated families are finite**: for a positive definite form `q`, a family with
`q (f a) ≤ C`, two members of which are equal as soon as `q (f a - f b) < ε`, is finite. -/
theorem finite_of_bounded_of_separated {α : Type*} (hA : A.PosDef) (f : α → ι → ℝ) {C ε : ℝ}
    (hε : 0 < ε) (hC : ∀ a, f a ⬝ᵥ A *ᵥ f a ≤ C)
    (hsep : ∀ a b, (f a - f b) ⬝ᵥ A *ᵥ (f a - f b) < ε → a = b) : Finite α := by
  classical
  set z : ι → ι → ℝ := fun s => A⁻¹ s
  have hcoord : ∀ (y : ι → ℝ) (s : ι), y s ^ 2 ≤ (z s ⬝ᵥ A *ᵥ z s) * (y ⬝ᵥ A *ᵥ y) := by
    intro y s
    have : z s ⬝ᵥ A *ᵥ y = y s := by
      rw [show z s ⬝ᵥ A *ᵥ y = (A⁻¹ *ᵥ (A *ᵥ y)) s from rfl, mulVec_mulVec,
        nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.1 hA.isUnit), one_mulVec]
    exact this ▸ sq_dotProduct_mulVec_le hA.posSemidef (z s) y
  set K : ℝ := ∑ s, ∑ t, |A s t| + 1
  have hK : 0 < K :=
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
  set η : ℝ := min 1 (ε / K)
  have hη : 0 < η := lt_min one_pos (div_pos hε hK)
  have hbound : ∀ s, ∃ R : ℤ, ∀ a, |⌊f a s / η⌋| ≤ R := fun s => by
    refine ⟨⌈Real.sqrt ((z s ⬝ᵥ A *ᵥ z s) * C) / η⌉ + 1, fun a => ?_⟩
    have h1 : |f a s| ≤ Real.sqrt ((z s ⬝ᵥ A *ᵥ z s) * C) :=
      Real.abs_le_sqrt ((hcoord _ s).trans
        (mul_le_mul_of_nonneg_left (hC a)
          (by simpa using hA.posSemidef.dotProduct_mulVec_nonneg (z s))))
    have h2 : |f a s / η| ≤ Real.sqrt ((z s ⬝ᵥ A *ᵥ z s) * C) / η := by
      rw [abs_div, abs_of_pos hη]; gcongr
    have h3 := Int.le_ceil (Real.sqrt ((z s ⬝ᵥ A *ᵥ z s) * C) / η)
    rw [abs_le] at h2 ⊢
    constructor
    · rw [Int.le_floor]; push_cast; linarith [h2.1]
    · have h4 : ((⌊f a s / η⌋ : ℤ) : ℝ) ≤ f a s / η := Int.floor_le _
      rw [← Int.cast_le (R := ℝ)]
      push_cast
      linarith [h2.2]
  choose R hR using hbound
  refine Finite.of_injective
    (fun a (s : ι) => (⟨⌊f a s / η⌋, Finset.mem_Icc.2 (abs_le.1 (hR s a))⟩ :
      Finset.Icc (-R s) (R s))) fun a b hab => hsep a b ?_
  set d := f a - f b
  have hd : ∀ s, |d s| ≤ η := fun s => by
    have h1 : ⌊f a s / η⌋ = ⌊f b s / η⌋ := congrArg Subtype.val (congrFun hab s)
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
    rw [← sub_div, abs_div, abs_of_pos hη, div_lt_one hη] at h2
    exact h2.le
  have hq : d ⬝ᵥ A *ᵥ d ≤ (∑ s, ∑ t, |A s t|) * η := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
    calc d s * (A s t * d t) ≤ |d s * (A s t * d t)| := le_abs_self _
      _ = |A s t| * (|d s| * |d t|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |A s t| * (1 * η) := by
          gcongr
          · exact (hd s).trans (min_le_left _ _)
          · exact hd t
      _ = |A s t| * η := by ring
  calc d ⬝ᵥ A *ᵥ d ≤ (∑ s, ∑ t, |A s t|) * η := hq
    _ < K * η := by gcongr; simp [K]
    _ ≤ K * (ε / K) := by gcongr; exact min_le_right _ _
    _ = ε := by field_simp

end GarsideBaxter
