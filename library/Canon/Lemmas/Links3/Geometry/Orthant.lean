/-
The orthants of a real coordinate space.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Convex.Cone.Simplicial

/-!
# The orthants of a real coordinate space

* `Published3.orthant ε`: the vectors `ε i • e i` that span the orthant with the signs `ε`.
* `Published3.mem_hull_orthant`: the orthant consists of the vectors whose coordinates have these
  signs.
* `Published3.hull_orthant_inf_hull_orthant`: two orthants meet in the cone spanned by the common
  vectors.
-/

namespace Published3

open PointedCone

variable {ι : Type*} [DecidableEq ι]

/-- The vectors `ε i • e i` that span the orthant of `ℝⁿ` with the signs `ε`. -/
def orthant (ε : ι → ℤˣ) : Set (ι → ℝ) :=
  Set.range fun i => Pi.single i ((ε i : ℤ) : ℝ)

/-- The square of a sign is 1. -/
theorem sign_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * (u : ℤ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

variable [Fintype ι]

/-- The coordinates of a linear combination of the vectors `ε i • e i`. -/
theorem sum_smul_single_apply (ε : ι → ℤˣ) (c : ι → ℝ) (i : ι) :
    (∑ j, c j • (Pi.single j ((ε j : ℤ) : ℝ) : ι → ℝ)) i = c i * (ε i : ℤ) := by
  simp [Finset.sum_apply, Pi.single_apply]

/-- The orthant with the signs `ε` consists of the vectors whose coordinates have these signs. -/
theorem mem_hull_orthant {ε : ι → ℤˣ} {x : ι → ℝ} :
    x ∈ hull ℝ (orthant ε) ↔ ∀ i, 0 ≤ (ε i : ℤ) * x i := by
  rw [orthant, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩ i
    rw [show (∑ j, c j • (Pi.single j ((ε j : ℤ) : ℝ) : ι → ℝ)) i = c i * (ε i : ℤ) from
      sum_smul_single_apply ε (fun j => c j) i, mul_left_comm, sign_mul_self, mul_one]
    exact (c i).2
  · intro hx
    refine ⟨fun i => ⟨(ε i : ℤ) * x i, hx i⟩, funext fun i => ?_⟩
    refine (sum_smul_single_apply ε (fun j => (ε j : ℤ) * x j) i).trans ?_
    rw [mul_right_comm, sign_mul_self, one_mul]

/-- The vectors that span an orthant are linearly independent. -/
theorem linearIndepOn_orthant (ε : ι → ℤˣ) : LinearIndepOn ℝ id (orthant ε) := by
  refine LinearIndependent.linearIndepOn_id (Fintype.linearIndependent_iff.2 fun c hc i => ?_)
  have h : c i * (ε i : ℤ) = 0 := by rw [← sum_smul_single_apply, hc, Pi.zero_apply]
  rw [← mul_one (c i), ← sign_mul_self (ε i), ← mul_assoc, h, zero_mul]

/-- Two orthants meet in the cone spanned by the common vectors. -/
theorem hull_orthant_inf_hull_orthant (ε δ : ι → ℤˣ) :
    hull ℝ (orthant ε) ⊓ hull ℝ (orthant δ) ≤ hull ℝ (orthant ε ∩ orthant δ) := by
  rintro x ⟨hε, hδ⟩
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun i _ => ?_
  have h1 := mem_hull_orthant.1 hε i
  have h2 := mem_hull_orthant.1 hδ i
  by_cases hi : x i = 0
  · rw [hi, Pi.single_zero]
    exact zero_mem _
  · have hεδ : ε i = δ i := by
      by_contra hne
      rw [Int.units_ne_iff_eq_neg.1 hne, Units.val_neg, Int.cast_neg, neg_mul,
        Left.nonneg_neg_iff] at h1
      have h3 := (mul_eq_zero.1 (le_antisymm h1 h2)).resolve_right hi
      simpa [h3] using sign_mul_self (δ i)
    have hx : (Pi.single i (x i) : ι → ℝ) =
        ((ε i : ℤ) * x i) • Pi.single i ((ε i : ℤ) : ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_right_comm, sign_mul_self, one_mul]
    rw [hx]
    exact (hull ℝ _).smul_mem (mem_hull_orthant.1 hε i)
      (subset_hull ⟨⟨i, rfl⟩, ⟨i, by rw [hεδ]⟩⟩)

/-- Every vector lies in an orthant. -/
theorem exists_mem_hull_orthant (x : ι → ℝ) : ∃ ε : ι → ℤˣ, x ∈ hull ℝ (orthant ε) := by
  refine ⟨fun i => if 0 ≤ x i then 1 else -1, mem_hull_orthant.2 fun i => ?_⟩
  split_ifs with h
  · simpa using h
  · simpa using (not_le.1 h).le

end Published3
