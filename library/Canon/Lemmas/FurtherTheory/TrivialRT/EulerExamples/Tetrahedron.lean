import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarAlgebra

/-!
# Contractions around a tetrahedron

The state sum of the boundary of a tetrahedron in a surface contracts four trivalent vertices along
six edges.

## Main results

* `FurtherTheory.EulerExamples.sum_tetrahedron`: what is left is the counit of the insertion.
-/

universe u

open Finset DefectTQFT

noncomputable section

namespace FurtherTheory.EulerExamples

variable {k : Type u} [Field k] (A : SurfaceAlgebra k)

theorem sum_mul_coord (f : A.carrier →ₗ[k] k) (y : A.carrier) :
    ∑ i : Fin A.rank, f (A.vec i) * A.coord i y = f y := by
  conv_rhs => rw [← A.sum_coord_smul_vec y, map_sum, ← Fin.sum_univ_eq_sum_range fun i =>
    f (A.coord i y • A.vec i)]
  exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- Two factors joined by an edge. -/
theorem sum_counit_mul_counit (p q : A.carrier) :
    ∑ i : Fin A.rank, A.frobenius.counit (p * A.vec i) * A.frobenius.counit (A.copairingVec i * q) =
      A.frobenius.counit (p * q) := by
  have h := A.sum_counit_smul_copairingVec p 1
  rw [one_mul, ← Fin.sum_univ_eq_sum_range fun i => A.frobenius.counit (p * A.vec i * 1) •
    A.copairingVec i] at h
  conv_rhs => rw [← h, sum_mul, map_sum]
  exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_one]

/-- The basis indices at the edges of a triangle. -/
abbrev Triple : Type := Fin A.rank × Fin A.rank × Fin A.rank

theorem sum_triple₀ (x y w : A.carrier) :
    ∑ r : Triple A, A.frobenius.counit (A.vec r.1 * A.vec r.2.1 * A.vec r.2.2) *
      (A.coord r.1 x * A.coord r.2.1 y * A.coord r.2.2 w) = A.frobenius.counit (x * y * w) := by
  let ε := A.frobenius.counit
  calc _ = ∑ a : Fin A.rank, ∑ b : Fin A.rank, ∑ c : Fin A.rank,
          (ε ∘ₗ LinearMap.mulLeft k (A.vec a * A.vec b)) (A.vec c) * A.coord c w *
            (A.coord a x * A.coord b y) := by
        simp only [Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ε]
        ring
    _ = ∑ a : Fin A.rank, ∑ b : Fin A.rank,
          (ε ∘ₗ LinearMap.mulRight k w ∘ₗ LinearMap.mulLeft k (A.vec a)) (A.vec b) * A.coord b y *
            A.coord a x := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [← sum_mul, sum_mul_coord]
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
        ring
    _ = ∑ a : Fin A.rank, (ε ∘ₗ LinearMap.mulRight k (y * w)) (A.vec a) * A.coord a x := by
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_mul, sum_mul_coord]
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          mul_assoc]
    _ = _ := by
        rw [sum_mul_coord]
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc, ε]

theorem sum_triple₁ (x y p : A.carrier) :
    ∑ r : Triple A, A.frobenius.counit (A.vec r.2.2 * A.vec r.2.1 * A.vec r.1) *
      (A.coord r.2.1 x * A.coord r.2.2 y) * A.frobenius.counit (A.copairingVec r.1 * p) =
        A.frobenius.counit (y * x * p) := by
  let ε := A.frobenius.counit
  refine Eq.trans ?_ (sum_counit_mul_counit A _ _)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => (sum_mul _ _ (ε (A.copairingVec a * p))).symm.trans
    (congrArg (· * ε (A.copairingVec a * p)) ?_)
  rw [Fintype.sum_prod_type]
  calc _ = ∑ b : Fin A.rank, (ε ∘ₗ LinearMap.mulRight k (A.vec a) ∘ₗ LinearMap.mulLeft k y)
          (A.vec b) * A.coord b x := by
        refine sum_congr rfl fun b _ => ?_
        have h := sum_mul_coord A (ε ∘ₗ LinearMap.mulRight k (A.vec b * A.vec a)) y
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          ← mul_assoc] at h ⊢
        rw [← h, sum_mul]
        refine sum_congr rfl fun c _ => ?_
        ring
    _ = _ := by
        rw [sum_mul_coord]
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ε]

theorem sum_triple₂ (y p : A.carrier) :
    ∑ r : Triple A, A.frobenius.counit (A.vec r.1 * A.vec r.2.1 * A.vec r.2.2) *
      A.coord r.2.2 y * A.frobenius.counit (A.copairingVec r.1 * p * A.copairingVec r.2.1) =
        A.frobenius.counit (y * p) := by
  let ε := A.frobenius.counit
  calc _ = ∑ b : Fin A.rank, ∑ a : Fin A.rank, (∑ c : Fin A.rank,
          (ε ∘ₗ LinearMap.mulLeft k (A.vec a * A.vec b)) (A.vec c) * A.coord c y) *
            ε (A.copairingVec a * p * A.copairingVec b) := by
        simp only [Fintype.sum_prod_type, sum_mul]
        rw [sum_comm]
        rfl
    _ = ∑ b : Fin A.rank, ∑ a : Fin A.rank, ε (A.vec b * y * A.vec a) *
          ε (A.copairingVec a * (p * A.copairingVec b)) := by
        refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
        rw [sum_mul_coord]
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_assoc]
        rw [A.frobenius.counit_mul_comm (A.vec a)]
        simp only [mul_assoc]
        rfl
    _ = ∑ b : Fin A.rank, ε (A.copairingVec b * A.vec b * (y * p)) := by
        refine sum_congr rfl fun b _ => (sum_counit_mul_counit A _ _).trans ?_
        rw [← mul_assoc, A.frobenius.counit_mul_comm _ (A.copairingVec b)]
        simp only [mul_assoc]
        rfl
    _ = _ := by
        rw [← map_sum, ← sum_mul, Fin.sum_univ_eq_sum_range fun b => A.copairingVec b * A.vec b,
          A.sum_copairingVec_mul_vec, one_mul]

theorem sum_triple₃ (z : A.carrier) :
    ∑ r : Triple A, A.frobenius.counit (z * (A.vec r.2.2 * A.vec r.2.1 * A.vec r.1)) *
      A.frobenius.counit (A.copairingVec r.1 * A.copairingVec r.2.1 * A.copairingVec r.2.2) =
        A.frobenius.counit z := by
  let ε := A.frobenius.counit
  have h (p q : A.carrier) :
      ∑ i : Fin A.rank, ε (p * A.vec i * (A.copairingVec i * q)) = ε (p * q) := by
    conv_rhs => rw [← one_mul q, ← A.sum_vec_mul_copairingVec, ← Fin.sum_univ_eq_sum_range fun i =>
      A.vec i * A.copairingVec i, sum_mul, mul_sum, map_sum]
    exact sum_congr rfl fun i _ => by simp only [mul_assoc]
  calc _ = ∑ c : Fin A.rank, ∑ b : Fin A.rank, ∑ a : Fin A.rank,
          ε (z * A.vec c * A.vec b * A.vec a) *
            ε (A.copairingVec a * (A.copairingVec b * A.copairingVec c)) := by
        simp only [Fintype.sum_prod_type, ← mul_assoc]
        rw [sum_comm]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_comm
    _ = ∑ c : Fin A.rank, ε (z * A.vec c * (A.copairingVec c * 1)) := by
        refine sum_congr rfl fun c _ => ?_
        rw [mul_one, ← h]
        exact sum_congr rfl fun b _ => sum_counit_mul_counit A _ _
    _ = _ := (h z 1).trans (by rw [mul_one])

/-- **The boundary of a tetrahedron.**  The contraction of the four trivalent vertices at its
triangles along its edges. -/
theorem sum_tetrahedron (z : A.carrier) :
    ∑ r₃ : Triple A, ∑ r₂ : Triple A, ∑ r₁ : Triple A, ∑ r₀ : Triple A,
      (A.frobenius.counit (A.vec r₀.1 * A.vec r₀.2.1 * A.vec r₀.2.2) *
        A.frobenius.counit (A.vec r₁.2.2 * A.vec r₁.2.1 * A.vec r₁.1) *
        A.frobenius.counit (A.vec r₂.1 * A.vec r₂.2.1 * A.vec r₂.2.2) *
        A.frobenius.counit (z * (A.vec r₃.2.2 * A.vec r₃.2.1 * A.vec r₃.1))) *
      (A.coord r₀.1 (A.copairingVec r₁.1) * A.coord r₀.2.1 (A.copairingVec r₂.1) *
        A.coord r₀.2.2 (A.copairingVec r₃.1) * A.coord r₁.2.1 (A.copairingVec r₂.2.1) *
        A.coord r₁.2.2 (A.copairingVec r₃.2.1) * A.coord r₂.2.2 (A.copairingVec r₃.2.2)) =
      A.frobenius.counit z := by
  refine Eq.trans (sum_congr rfl fun r₃ _ => ?_) (sum_triple₃ A z)
  let ε := A.frobenius.counit
  calc _ = ∑ r₂ : Triple A, ∑ r₁ : Triple A,
          ε (A.vec r₁.2.2 * A.vec r₁.2.1 * A.vec r₁.1) *
            (A.coord r₁.2.1 (A.copairingVec r₂.2.1) * A.coord r₁.2.2 (A.copairingVec r₃.2.1)) *
            ε (A.copairingVec r₁.1 * (A.copairingVec r₂.1 * A.copairingVec r₃.1)) *
            (ε (A.vec r₂.1 * A.vec r₂.2.1 * A.vec r₂.2.2) *
              A.coord r₂.2.2 (A.copairingVec r₃.2.2) *
              ε (z * (A.vec r₃.2.2 * A.vec r₃.2.1 * A.vec r₃.1))) := by
        refine sum_congr rfl fun r₂ _ => sum_congr rfl fun r₁ _ => ?_
        rw [← mul_assoc (A.copairingVec _)]
        change _ = _ * A.frobenius.counit (A.copairingVec r₁.1 * _ * _) * _
        rw [← sum_triple₀ A (A.copairingVec r₁.1), mul_sum, sum_mul]
        refine sum_congr rfl fun r₀ _ => ?_
        ring
    _ = ∑ r₂ : Triple A, ε (A.vec r₂.1 * A.vec r₂.2.1 * A.vec r₂.2.2) *
          A.coord r₂.2.2 (A.copairingVec r₃.2.2) *
            ε (A.copairingVec r₂.1 * (A.copairingVec r₃.1 * A.copairingVec r₃.2.1) *
              A.copairingVec r₂.2.1) *
          ε (z * (A.vec r₃.2.2 * A.vec r₃.2.1 * A.vec r₃.1)) := by
        refine sum_congr rfl fun r₂ _ => ?_
        rw [← sum_mul, sum_triple₁]
        have h : ε (A.copairingVec r₃.2.1 * A.copairingVec r₂.2.1 *
            (A.copairingVec r₂.1 * A.copairingVec r₃.1)) =
            ε (A.copairingVec r₂.1 * (A.copairingVec r₃.1 * A.copairingVec r₃.2.1) *
              A.copairingVec r₂.2.1) := by
          rw [A.frobenius.counit_mul_comm]
          simp only [mul_assoc]
          rfl
        rw [← h]
        ring
    _ = _ := by
        rw [← sum_mul, sum_triple₂, mul_comm, A.frobenius.counit_mul_comm (A.copairingVec r₃.2.2)]

end FurtherTheory.EulerExamples
