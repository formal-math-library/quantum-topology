/-
Knots with Arf invariant zero are (0)-solvable.
-/
import Canon.Knot.Solvable.Proofs
import Canon.Lemmas.Knot.HalfSolvable.Slice.Proofs.Solvable
import Canon.Lemmas.Knot.Solvable.ArfFrame
import Canon.Lemmas.MixedLemmas.Levine.Surjective

/-!
# Knots with Arf invariant zero are `(0)`-solvable

As algebraically slice knots are `(0)`-solvable, `(0)`-solvability only depends on the algebraic
concordance class of the Seifert form.  If the Arf invariant vanishes, this class is that of a knot
with a Seifert matrix whose skew part has a symplectic frame without squares in its second half, and
such a knot bounds a `(0)`-solution made of framed surfaces.

Route: `Knot.IsArfInvariant.exists_frame_of_seifertMatrixArf_eq_zero`,
`Knot.HalfSolvable.isSolvable_toSphere_of_frame`, `MixedLemmas.Levine.coe_ker_eq`.

## Main results

* `Knot.IsSphereSeifertMatrix.isSolvable_zero_of_frame`: knots with such a frame.
* `Knot.IsSolvable.zero_of_isAlgebraicallyConcordant`: dependence on the Seifert form.
* `Knot.IsSphereSeifertMatrix.isSolvable_zero_of_seifertMatrixArf_eq_zero`: knots with Arf
  invariant zero.
-/

open Metric
open scoped Manifold Matrix

noncomputable section

namespace Knot

variable {K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Knots with a frame without squares.**  If the skew part of a Seifert matrix of a knot is
standard symplectic in a frame whose second half has no squares, the knot is `(0)`-solvable. -/
theorem IsSphereSeifertMatrix.isSolvable_zero_of_frame {g : ℕ}
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} (h : IsSphereSeifertMatrix K A)
    (R : Matrix (Fin (2 * g)) (Fin g ⊕ Fin g) ℤ)
    (hR : Rᵀ * (A - Aᵀ) * R = Matrix.fromBlocks 0 1 (-1) 0)
    (h₀ : ∀ i, (Rᵀ * A * R) (.inr i) (.inr i) = 0) : IsSolvable 0 K := by
  obtain ⟨k, F, ν, g', S, P, hk, hor, hg', hon, hgg', -, -, rfl⟩ := h.exists_onSurface
  obtain rfl : g' = g := by omega
  have hPR : ∀ M : Matrix (Fin (2 * g')) (Fin (2 * g')) ℤ,
      (P * R)ᵀ * M * (P * R) = Rᵀ * (Pᵀ * M * P) * R := fun M => by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  refine IsSolvable.of_isotopicB
    (HalfSolvable.isSolvable_toSphere_of_frame hor hg' hon (P * R) ?_ fun i => ?_).1 hk
  · rw [hPR, ← hR]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  · rw [hPR]
    exact h₀ i

/-- **`(0)`-solvability only depends on the algebraic concordance class** of the Seifert form. -/
theorem IsSolvable.zero_of_isAlgebraicallyConcordant {r s : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    {A : Matrix (Fin s) (Fin s) ℤ} (hJ : IsSolvable 0 J) (hA : IsSphereSeifertMatrix J A)
    (hS : IsSphereSeifertMatrix K S)
    (h : (Matrix.toBilin' S).IsAlgebraicallyConcordant (Matrix.toBilin' A)) : IsSolvable 0 K := by
  obtain ⟨G, _, c, hc⟩ := exists_isConcordanceGroup
  obtain ⟨φ, hφ, -⟩ := MixedLemmas.Levine.existsUnique_hom hc
  obtain ⟨h₁, e₁⟩ := hφ K r S hS
  obtain ⟨h₂, e₂⟩ := hφ J s A hA
  have hker : c K - c J ∈ (φ.ker : Set G) := by
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, sub_eq_zero, e₁, e₂]
    exact Quotient.sound h
  rw [MixedLemmas.Levine.coe_ker_eq hc hφ] at hker
  obtain ⟨L, hL, hcL⟩ := hker
  obtain ⟨N, hN, hN0⟩ := (IsAlgebraicallySlice.isSolvable_one hL).of_succ.exists_connectedSum hJ
  exact hN0.of_concordant ((hc.eq_iff_concordant N K).1 (by
    rw [hc.map_connectedSum _ _ _ hN, hcL, sub_add_cancel]))

/-- **Knots with Arf invariant zero are `(0)`-solvable.** -/
theorem IsSphereSeifertMatrix.isSolvable_zero_of_seifertMatrixArf_eq_zero {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (h : IsSphereSeifertMatrix K S)
    (hS : IsArfInvariant.seifertMatrixArf S = 0) : IsSolvable 0 K := by
  obtain ⟨g, A, R, hSA, hR, h₀⟩ :=
    IsArfInvariant.exists_frame_of_seifertMatrixArf_eq_zero h.isUnit_det_sub_transpose hS
  obtain ⟨J, hJ⟩ := exists_isSphereSeifertMatrix_iff.2 (Matrix.isUnit_det_sub_transpose_of_frame hR)
  exact (hJ.isSolvable_zero_of_frame R hR h₀).zero_of_isAlgebraicallyConcordant hJ h hSA

end Knot
