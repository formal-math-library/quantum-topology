/-
Tensor products of fields of complex lines.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tensor products of lines

Two fields of complex lines in `ℂ^m` and `ℂ^m'` have a tensor product in `ℂ^(m m')`.

## Main definition

* `FurtherProofs.InstantonKnot.tensorLine`: the tensor product of two projections.

## Main results

* `FurtherProofs.InstantonKnot.ProjectsOnto.tensor`: it projects onto the product of the lines.
* `FurtherProofs.InstantonKnot.IsLineField.tensor`: products of fields of lines.
-/

open scoped Manifold ContDiff ComplexConjugate Kronecker

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {m m' : ℕ}

/-- The line of a coordinate vector. -/
theorem projectsOnto_single (a : Fin m) :
    ProjectsOnto (.single a a 1) (Pi.single a 1) where
  sum_eq := by simp [Pi.single_apply]
  apply_eq b c := by
    rcases eq_or_ne a b with rfl | hb <;> rcases eq_or_ne a c with rfl | hc <;> simp [*]

/-- The tensor product of two projections onto lines. -/
def tensorLine (P : Matrix (Fin m) (Fin m) ℂ) (P' : Matrix (Fin m') (Fin m') ℂ) :
    Matrix (Fin (m * m')) (Fin (m * m')) ℂ :=
  (P ⊗ₖ P').reindex finProdFinEquiv finProdFinEquiv

/-- It projects onto the line of the products of the vectors. -/
theorem ProjectsOnto.tensor {P : Matrix (Fin m) (Fin m) ℂ} {P' : Matrix (Fin m') (Fin m') ℂ}
    {s : Fin m → ℂ} {s' : Fin m' → ℂ} (h : ProjectsOnto P s) (h' : ProjectsOnto P' s') :
    ProjectsOnto (tensorLine P P') fun a =>
      s (finProdFinEquiv.symm a).1 * s' (finProdFinEquiv.symm a).2 where
  sum_eq := by
    rw [Equiv.sum_comp finProdFinEquiv.symm fun p : Fin m × Fin m' =>
      s p.1 * s' p.2 * conj (s p.1 * s' p.2), Fintype.sum_prod_type, ← mul_one (1 : ℂ)]
    nth_rw 1 [← h.sum_eq, ← h'.sum_eq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul]
    ring
  apply_eq a b := by
    simp only [tensorLine, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, h.apply_eq, h'.apply_eq, map_mul]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {P : M → Matrix (Fin m) (Fin m) ℂ} {P' : M → Matrix (Fin m') (Fin m') ℂ}

/-- **Tensor products** of fields of lines. -/
theorem IsLineField.tensor (h : IsLineField I P) (h' : IsLineField I P') :
    IsLineField I fun x => tensorLine (P x) (P' x) where
  contMDiff _ _ := (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
    ((h.contMDiff _ _).prodMk_space (h'.contMDiff _ _))
  exists_projectsOnto x :=
    let ⟨_, hs⟩ := h.exists_projectsOnto x
    let ⟨_, hs'⟩ := h'.exists_projectsOnto x
    ⟨_, hs.tensor hs'⟩

/-- Fields of lines are pulled back. -/
theorem IsLineField.comp (h : IsLineField I P) {f : N → M} (hf : ContMDiff I' I ∞ f) :
    IsLineField I' fun x => P (f x) where
  contMDiff a b := (h.contMDiff a b).comp hf
  exists_projectsOnto x := h.exists_projectsOnto (f x)

end FurtherProofs.InstantonKnot
