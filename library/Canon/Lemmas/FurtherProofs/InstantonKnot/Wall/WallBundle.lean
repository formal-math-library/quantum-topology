/-
The bundle of the wall in terms of lines.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTensor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SmallTorus

/-!
# The lines of the bundle of the wall

The line bundle of constant curvature over the product of a sphere and a torus is the tensor product
of the line of the points of the sphere and of a line on the torus.  A bundle which is given by the
same line on the torus and by lines which are nowhere orthogonal to the points of the sphere is
isomorphic to it.

## Main results

* `FurtherProofs.InstantonKnot.isOfLine_wallLine`: the lines.
* `FurtherProofs.InstantonKnot.exists_isCovered_wallLine`: isomorphic bundles.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

section Tensor

variable {m m' : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ} {A' B' : Matrix (Fin m') (Fin m') ℂ}

private theorem tensorLine_mul :
    tensorLine A A' * tensorLine B B' = tensorLine (A * B) (A' * B') := by
  simp [tensorLine, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

private theorem tensorLine_ne_zero (h : A ≠ 0) (h' : A' ≠ 0) : tensorLine A A' ≠ 0 := by
  obtain ⟨a, b, hA⟩ : ∃ a b, A a b ≠ 0 := by
    by_contra! h0
    exact h (Matrix.ext h0)
  obtain ⟨c, d, hA'⟩ : ∃ c d, A' c d ≠ 0 := by
    by_contra! h0
    exact h' (Matrix.ext h0)
  refine fun h0 => mul_ne_zero hA hA' ?_
  simpa [tensorLine] using congrFun₂ h0 (finProdFinEquiv (a, c)) (finProdFinEquiv (b, d))

end Tensor

variable {m : ℕ} {f : Fin m → FlatTorus 2 → ℂ}

/-- **The lines of the bundle of the wall.** -/
theorem isOfLine_wallLine (r : ℝ) (hf : ∀ i, squareLine.toMetricBundle.IsSmooth (f i))
    (h1 : ∀ y, ∑ i, ‖f i y‖ ^ 2 = 1) : (wallLine r).toQuaternionBundle.IsOfLine fun x =>
      tensorLine (sphereLine x.1) (lineOf f x.2) := by
  obtain ⟨h, hh, h2, h3⟩ := exists_hopfLine_pair
  have h4 : (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 =>
      tensorLine (sphereLine x.1) (lineOf f x.2)) = lineOf fun (a : Fin (2 * m)) x =>
        h (finProdFinEquiv.symm a).1 x.1 * f (finProdFinEquiv.symm a).2 x.2 := by
    funext x
    ext a b
    rw [← h3]
    simp [tensorLine, lineOf]
    ring
  rw [h4]
  refine LineBundle.isOfLine (fun a => ?_) fun x => ?_
  · exact LineBundle.isSmooth_prod_mul hopfLine squareLine (hh _) (hf _)
  · rw [Equiv.sum_comp finProdFinEquiv.symm fun p : Fin 2 × Fin m => ‖h p.1 x.1 * f p.2 x.2‖ ^ 2,
      Fintype.sum_prod_type]
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, h1, h2, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 4} {F : QuaternionBundle T}

/-- **Bundles which are isomorphic to that of the wall**: they are given by the same line on the
torus and by lines which are nowhere orthogonal to the points of the sphere. -/
theorem exists_isCovered_wallLine (r : ℝ) (hf : ∀ i, squareLine.toMetricBundle.IsSmooth (f i))
    (h1 : ∀ y, ∑ i, ‖f i y‖ ^ 2 = 1) {Q : N → Matrix (Fin 2) (Fin 2) ℂ} {q : N → FlatTorus 2}
    (hF : F.IsOfLine fun x => tensorLine (Q x) (lineOf f (q x)))
    {j : OpenPartialHomeomorph N (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2)}
    (hj : ContMDiffOn I ((𝓡 2).prod (𝓡 2)) ∞ j j.source) (hq : ∀ x ∈ j.source, (j x).2 = q x)
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : ∀ x ∈ j.source, Q x * A * sphereLine (j x).1 ≠ 0) :
    ∃ U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, U x (p * q) = U x p * U x q) ∧
      F.IsCovered (wallLine r).toQuaternionBundle.toMetricBundle j U :=
  hF.exists_isCovered_of_mul_mul_ne_zero (isOfLine_wallLine r hf h1) hj (A := tensorLine A 1)
    fun x hx => by
      rw [tensorLine_mul, tensorLine_mul, hq x hx]
      exact tensorLine_ne_zero (hA x hx) (projectsOnto_lineOf (h1 _)).mul_one_mul_ne_zero

end FurtherProofs.InstantonKnot
