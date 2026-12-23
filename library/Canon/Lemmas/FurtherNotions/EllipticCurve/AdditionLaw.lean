import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.LinearAlgebra.CrossProduct

/-!
# A second addition law on Weierstrass curves

Mathlib's formula for the sum of two points of a Weierstrass curve gives zero if the points agree.
We describe two lines through the sum whose coefficients are bilinear in the coordinates of the
points.  Their intersection gives a formula that is also valid near the diagonal.

## Main results

* `FurtherNotions.WeierstrassScheme.exists_lineSum_eq_smul`: the intersection of the two lines is zero
  or represents the sum, and it is not zero if the points agree.
* `FurtherNotions.WeierstrassScheme.exists_sumCoord`: coordinates of the sum near a given point.
-/

open WeierstrassCurve (Projective)
open WeierstrassCurve.Projective

noncomputable section

namespace FurtherNotions.WeierstrassScheme

section

variable {R : Type*} [CommRing R] (W : Projective R)

/-- The coefficients of a line through the sum of two points of a Weierstrass curve. -/
def sumLine (P Q : Fin 3 → R) : Fin 3 → R :=
  ![3 * P 0 * Q 0 + W.a₂ * (P 0 * Q 2 + P 2 * Q 0) + W.a₁ * (P 1 + W.a₁ * P 0 + W.a₃ * P 2) * Q 2
      + W.a₄ * P 2 * Q 2,
    P 1 * Q 2 + P 2 * Q 1 + W.a₁ * P 0 * Q 2 + W.a₃ * P 2 * Q 2,
    -(P 1 * Q 1) + W.a₂ * P 0 * Q 0 + W.a₄ * (P 0 * Q 2 + P 2 * Q 0) - W.a₁ * P 1 * Q 0
      + 3 * W.a₆ * P 2 * Q 2 + W.a₃ * (W.a₁ * P 0 + W.a₃ * P 2) * Q 2]

/-- The coefficients of a second line through the sum of two points of a Weierstrass curve. -/
def sumLine' (P Q : Fin 3 → R) : Fin 3 → R :=
  ![P 1 * Q 1 + W.a₂ * P 0 * Q 0 + W.a₄ * (P 0 * Q 2 + P 2 * Q 0) + 3 * W.a₆ * P 2 * Q 2
      + W.a₃ * (P 1 + W.a₁ * P 0 + W.a₃ * P 2) * Q 2,
    -(P 0 * Q 1 + P 1 * Q 0 + W.a₁ * P 0 * Q 0 + W.a₃ * P 2 * Q 0),
    W.a₄ * P 0 * Q 0 + 3 * W.a₆ * (P 0 * Q 2 + P 2 * Q 0) - W.a₃ * P 1 * Q 0 + W.a₃ ^ 2 * P 0 * Q 2
      + W.b₈ * P 2 * Q 2]

theorem sumLine_dotProduct (P Q : Fin 3 → R) : sumLine W P Q ⬝ᵥ W.addXYZ P Q = 0 := by
  simp only [Matrix.vec3_dotProduct, sumLine, addXYZ, fin3_def_ext, addX, addY, negAddY, addZ, negY]
  ring1

theorem sumLine'_dotProduct {P Q : Fin 3 → R} (hP : W.Equation P) (hQ : W.Equation Q) :
    sumLine' W P Q ⬝ᵥ W.addXYZ P Q = 0 := by
  rw [equation_iff] at hP hQ
  let g (P : Fin 3 → R) : R := 3 * P 0 * (P 1 ^ 2 + W.a₁ * P 0 * P 1 + W.a₃ * P 1 * P 2
    + (W.a₄ + W.a₁ * W.a₃) * P 0 * P 2 + (3 * W.a₆ + W.a₃ ^ 2) * P 2 ^ 2)
    + (W.a₁ ^ 2 + W.a₂) * P 0 ^ 3 + W.b₈ * P 2 ^ 3
  simp only [Matrix.vec3_dotProduct, sumLine', addXYZ, fin3_def_ext, addX, addY, negAddY, addZ,
    negY]
  linear_combination (norm := (simp only [g, WeierstrassCurve.b₈]; ring1)) g Q * hP - g P * hQ

/-- The intersection of the two lines through the sum of two points. -/
def lineSum (P Q : Fin 3 → R) : Fin 3 → R := crossProduct (sumLine' W P Q) (sumLine W P Q)

theorem lineSum_self {P : Fin 3 → R} (hP : W.Equation P) : lineSum W P P = W.dblXYZ P := by
  rw [equation_iff] at hP
  have h0 : lineSum W P P 0 = W.dblX P := by
    simp only [lineSum, cross_apply, sumLine, sumLine', fin3_def_ext, dblX]
    linear_combination (norm := (simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₈]; ring1))
      (9 * W.a₃ * P 0 + W.b₂ * (2 * P 1 + W.a₁ * P 0 + W.a₃ * P 2)) * hP
  have h1 : lineSum W P P 1 = W.dblY P := by
    simp only [lineSum, cross_apply, sumLine, sumLine', fin3_def_ext, dblY, negY, negDblY, dblX,
      dblZ]
    linear_combination (norm := (simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₈]; ring1))
      (12 * W.a₃ * P 1 - 3 * W.a₄ * P 0 + (9 * W.a₆ + 6 * W.a₃ ^ 2) * P 2 - W.b₂ * ((2 * W.a₂
        + W.a₁ ^ 2) * P 0 + W.a₁ * P 1 + (W.a₄ + W.a₁ * W.a₃) * P 2)) * hP
  have h2 : lineSum W P P 2 = W.dblZ P := by
    simp only [lineSum, cross_apply, sumLine, sumLine', fin3_def_ext, dblZ, negY]
    linear_combination -3 * (2 * P 1 + W.a₁ * P 0 + W.a₃ * P 2) * hP
  rw [dblXYZ, ← h0, ← h1, ← h2, fin3_def]

theorem lineSum_smul (P Q : Fin 3 → R) (u v : R) :
    lineSum W (u • P) (v • Q) = (u * v) ^ 2 • lineSum W P Q := by
  have h : sumLine W (u • P) (v • Q) = (u * v) • sumLine W P Q := by
    simp only [sumLine, smul_fin3_ext, smul_fin3 (![_, _, _]), fin3_def_ext]
    refine Matrix.vec3_eq ?_ ?_ ?_ <;> ring1
  have h' : sumLine' W (u • P) (v • Q) = (u * v) • sumLine' W P Q := by
    simp only [sumLine', smul_fin3_ext, smul_fin3 (![_, _, _]), fin3_def_ext]
    refine Matrix.vec3_eq ?_ ?_ ?_ <;> ring1
  rw [lineSum, h, h', map_smul, map_smul, LinearMap.smul_apply, smul_smul, sq, lineSum]

theorem lineSum_map {S : Type*} [CommRing S] (f : R →+* S) (P Q : Fin 3 → R) :
    lineSum (W.map f) (f ∘ P) (f ∘ Q) = f ∘ lineSum W P Q := by
  have h : sumLine (W.map f) (f ∘ P) (f ∘ Q) = f ∘ sumLine W P Q := by
    simp only [sumLine, comp_fin3, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      Function.comp_apply, map_add, map_mul, map_sub, map_neg, map_ofNat]
  have h' : sumLine' (W.map f) (f ∘ P) (f ∘ Q) = f ∘ sumLine' W P Q := by
    simp only [sumLine', comp_fin3, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      WeierstrassCurve.map_b₈, Function.comp_apply, map_add, map_mul, map_sub, map_neg, map_ofNat,
      map_pow]
  simp only [lineSum, h, h', cross_apply, comp_fin3, Function.comp_apply, map_sub, map_mul]

open scoped WeierstrassCurve.Projective in
theorem lineSum_algHom {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (P Q : Fin 3 → A) :
    lineSum (W⁄B) (f ∘ P) (f ∘ Q) = f ∘ lineSum (W⁄A) P Q := by
  rw [← RingHom.coe_coe, ← lineSum_map, map_baseChange]

end

section Field

variable {K : Type*} [Field K]

/-- The cross product of two vectors is parallel to every vector orthogonal to both. -/
theorem exists_crossProduct_eq_smul {u v s : Fin 3 → K} (hs : s ≠ 0) (hu : u ⬝ᵥ s = 0)
    (hv : v ⬝ᵥ s = 0) : ∃ c : K, crossProduct u v = c • s := by
  by_contra! h
  refine crossProduct_ne_zero_iff_linearIndependent.2
    ((LinearIndependent.pair_iff' hs).2 fun c hc => h c hc.symm) ?_
  rw [cross_cross_eq_smul_sub_smul', dotProduct_comm s, hu, hv, zero_smul, zero_smul, sub_zero]

theorem ne_zero_of_nonsingular {W : Projective K} {P : Fin 3 → K} (hP : W.Nonsingular P) :
    P ≠ 0 := by
  rintro rfl
  simpa using (nonsingular_iff _).1 hP

/-- The intersection of the two lines is zero or represents the sum, and on the diagonal it
represents the sum. -/
theorem exists_lineSum_eq_smul {W : Projective K} {P Q : Fin 3 → K} (hP : W.Nonsingular P)
    (hQ : W.Nonsingular Q) : ∃ c : K, lineSum W P Q = c • W.add P Q ∧ (P ≈ Q → c ≠ 0) := by
  by_cases h : P ≈ Q
  · obtain ⟨u, rfl⟩ := h
    have hu : (u : K) ≠ 0 := u.ne_zero
    have h1 := lineSum_smul W Q Q (u : K) 1
    rw [one_smul, mul_one, lineSum_self W hQ.1] at h1
    have h2 : W.add (u • Q) Q = (u : K) ^ 4 • W.dblXYZ Q := by
      rw [add_of_equiv ⟨u, rfl⟩]
      exact dblXYZ_smul Q (u : K)
    refine ⟨((u : K) ^ 2)⁻¹, ?_, fun _ => inv_ne_zero (pow_ne_zero 2 hu)⟩
    rw [h2, smul_smul]
    refine h1.trans (congrArg (· • W.dblXYZ Q) ?_)
    field_simp
  · obtain ⟨c, hc⟩ := exists_crossProduct_eq_smul (ne_zero_of_nonsingular (nonsingular_add hP hQ))
      (add_of_not_equiv h ▸ sumLine'_dotProduct W hP.1 hQ.1)
      (add_of_not_equiv h ▸ sumLine_dotProduct W P Q)
    exact ⟨c, hc, fun h' => absurd h' h⟩

/-- Mathlib's formula for the sum of two different points gives zero or represents the sum. -/
theorem exists_addXYZ_eq_smul (W : Projective K) (P Q : Fin 3 → K) :
    ∃ c : K, W.addXYZ P Q = c • W.add P Q ∧ (¬ P ≈ Q → c ≠ 0) := by
  by_cases h : P ≈ Q
  · obtain ⟨u, rfl⟩ := h
    refine ⟨0, ?_, fun h => absurd ⟨u, rfl⟩ h⟩
    have h1 := addXYZ_smul (W' := W) Q Q (u : K) 1
    rw [one_smul, addXYZ_self, show ![(0 : K), 0, 0] = 0 by simp, smul_zero] at h1
    rw [zero_smul]
    exact h1
  · exact ⟨1, by rw [one_smul, add_of_not_equiv h], fun _ => one_ne_zero⟩

end Field

open scoped WeierstrassCurve.Projective in
/-- Near every field-valued point there are coordinates that are zero or represent the sum of two
points. -/
theorem exists_sumCoord {R B K₀ : Type*} [CommRing R] {W : Projective R} [CommRing B] [Algebra R B]
    [Field K₀] [Algebra R K₀] (P Q : Fin 3 → B) (f : B →ₐ[R] K₀) (hP : (W⁄K₀).Nonsingular (f ∘ P))
    (hQ : (W⁄K₀).Nonsingular (f ∘ Q)) : ∃ T : Fin 3 → B, f ∘ T ≠ 0 ∧
      ∀ (K : Type*) [Field K] [Algebra R K] (φ : B →ₐ[R] K), (W⁄K).Nonsingular (φ ∘ P) →
        (W⁄K).Nonsingular (φ ∘ Q) → ∃ c : K, φ ∘ T = c • (W⁄K).add (φ ∘ P) (φ ∘ Q) := by
  have h0 := ne_zero_of_nonsingular (nonsingular_add hP hQ)
  by_cases h : f ∘ P ≈ f ∘ Q
  · refine ⟨lineSum (W⁄B) P Q, ?_, fun K _ _ φ hP hQ => ?_⟩
    · obtain ⟨c, hc, hc0⟩ := exists_lineSum_eq_smul hP hQ
      rw [← lineSum_algHom, hc]
      exact smul_ne_zero (hc0 h) h0
    · obtain ⟨c, hc, -⟩ := exists_lineSum_eq_smul hP hQ
      exact ⟨c, (lineSum_algHom W φ P Q).symm.trans hc⟩
  · refine ⟨(W⁄B).addXYZ P Q, ?_, fun K _ _ φ _ _ => ?_⟩
    · obtain ⟨c, hc, hc0⟩ := exists_addXYZ_eq_smul (W⁄K₀) (f ∘ P) (f ∘ Q)
      rw [← baseChange_addXYZ, hc]
      exact smul_ne_zero (hc0 h) h0
    · obtain ⟨c, hc, -⟩ := exists_addXYZ_eq_smul (W⁄K) (φ ∘ P) (φ ∘ Q)
      exact ⟨c, (baseChange_addXYZ φ P Q).symm.trans hc⟩

end FurtherNotions.WeierstrassScheme
