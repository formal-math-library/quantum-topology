/-
The graded Euler characteristic of a family of groups that splits into two shifted copies of
another family.
-/
import Canon.Algebra.GradedEulerChar
import Canon.Lemmas.Algebra.FinrankAdditive
import Canon.Lemmas.Diagram.PresentsComponents
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# The Euler characteristic of reduced odd Khovanov homology

If every group `K i j` is the sum of `r i (j - 1)` and `r i (j + 1)`, the graded Euler
characteristic of `K` is `q + q⁻¹` times that of `r`.  This applies to the odd Khovanov groups of
a diagram that is not empty, and a diagram of a link with a component is not empty.

## Main results

* `FurtherTheorems.ReducedOdd.gradedEulerChar_eq_mul`: the Euler characteristics.
* `FurtherTheorems.ReducedOdd.nonempty_point`: a diagram of a link with a component has a point.
-/

open scoped Manifold LaurentPolynomial

namespace FurtherTheorems.ReducedOdd

open Diagram

/-- **The Euler characteristic of two shifted copies** is `q + q⁻¹` times that of one. -/
theorem gradedEulerChar_eq_mul {K r : ℤ → ℤ → Type} [∀ i j, AddCommGroup (K i j)]
    [∀ i j, AddCommGroup (r i j)] [∀ i j, Module.Finite ℤ (r i j)]
    (hr : {p : ℤ × ℤ | Nontrivial (r p.1 p.2)}.Finite)
    (h : ∀ i j, Nonempty (K i j ≃+ r i (j - 1) × r i (j + 1))) :
    Module.gradedEulerChar ℤ K =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) * Module.gradedEulerChar ℤ r := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ → ℤ → ℤ, ∀ i j, (Module.finrank ℤ (r i j) : ℤ) = ρ i j :=
    ⟨_, fun _ _ => rfl⟩
  have hK : ∀ i j, (Module.finrank ℤ (K i j) : ℤ) = ρ i (j - 1) + ρ i (j + 1) := by
    intro i j
    obtain ⟨e⟩ := h i j
    rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_prod_of_finite, Nat.cast_add, hρ, hρ]
  have hf : ∀ s : ℤ, (fun p : ℤ × ℤ => (AddMonoidAlgebra.single p.2
      ((p.1.negOnePow : ℤ) * ρ p.1 (p.2 + s)) : ℤ[T;T⁻¹])).HasFiniteSupport := by
    intro s
    refine (hr.image fun p => (p.1, p.2 - s)).subset fun p hp => ?_
    refine ⟨(p.1, p.2 + s), ?_, by simp⟩
    by_contra hn
    have : Subsingleton (r p.1 (p.2 + s)) := not_nontrivial_iff_subsingleton.1 hn
    refine hp ?_
    simp only [← hρ, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero,
      AddMonoidAlgebra.single_zero]
  have shift : ∀ s : ℤ, LaurentPolynomial.T s * Module.gradedEulerChar ℤ r =
      ∑ᶠ p : ℤ × ℤ, (AddMonoidAlgebra.single p.2
        ((p.1.negOnePow : ℤ) * ρ p.1 (p.2 + -s)) : ℤ[T;T⁻¹]) := by
    intro s
    unfold Module.gradedEulerChar
    simp only [hρ]
    rw [mul_finsum' _ _ (by simpa using hf 0)]
    refine finsum_eq_of_bijective (fun p : ℤ × ℤ => (p.1, p.2 + s))
      ⟨fun p p' e => ?_, fun p => ⟨(p.1, p.2 - s), by simp⟩⟩ fun p => ?_
    · simpa [Prod.ext_iff] using e
    · simp only [LaurentPolynomial.T, AddMonoidAlgebra.single_mul_single, one_mul, add_comm s,
        add_neg_cancel_right]
  rw [add_mul, shift, shift, ← finsum_add_distrib (hf _) (hf _)]
  refine finsum_congr fun p => ?_
  rw [hK, neg_neg, ← AddMonoidAlgebra.single_add, mul_add, sub_eq_add_neg]

/-- A diagram of a link with a component has a point: a dart or a component without crossings. -/
theorem nonempty_point {n : ℕ} (hn : n ≠ 0) {D : PD} {o : D.Orientation}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : D.IsDiagramOfSphere o L) : Nonempty (D.Dart ⊕ Fin D.loops) := by
  by_contra hempty
  rw [not_nonempty_iff, isEmpty_sum] at hempty
  obtain ⟨hd, hl⟩ := hempty
  refine hn (h.numComponents_eq.symm.trans ?_)
  have h0 : D.loops = 0 := by
    by_contra hne
    exact hl.elim ⟨0, Nat.pos_of_ne_zero hne⟩
  have h1 : numCycles (D.oppPerm * D.edgePerm) = 0 := by
    unfold numCycles
    exact (@Fintype.card_eq_zero_iff _ (_)).2 ⟨fun q => hd.elim q.out⟩
  rw [PD.numComponentsB, h0, h1]

end FurtherTheorems.ReducedOdd
