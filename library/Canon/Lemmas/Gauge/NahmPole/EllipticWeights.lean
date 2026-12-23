/-
The elliptic weights at a regular Nahm pole in one chart.
-/
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Pole
import Canon.Lemmas.FurtherTheorems.NahmPole.Elliptic

/-!
# The elliptic weights at a regular Nahm pole

The elliptic weights of the linearisation at a regular Nahm pole are those between `-1` and `1`.
They can be found from the normal operator at one boundary point in one chart.

## Main results

* `KapustinWitten.isEllipticWeight_iff_abs_lt`
* `KapustinWitten.isEllipticWeight_iff_of_isNormalOperator`
-/

open MeasureTheory FurtherTheorems.NahmPole
open scoped Manifold ContDiff Bundle Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ}
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {P : Gauge.MatrixBundle (𝓡∂ 4) W G} {F : Fields P} {x : W}
  {lam : ℝ}

/-- **The elliptic weights at a regular Nahm pole** are those between `-1` and `1`. -/
theorem isEllipticWeight_iff_abs_lt (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hpole : IsNahmPole g o t F)
    (hx : x ∈ (𝓡∂ 4).boundary W) :
    IsEllipticWeight P o (scaledLinearization g F) lam ↔ |lam| < 1 := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨hlie, proj, cl, hproj, hcl, hskew, htr, hC⟩ := exists_poleModel hG ht
  have hinc := Submodule.range_subtype (Submodule.span ℝ (Gauge.lieAlgebra G))
  exact ⟨abs_lt_of_isEllipticWeight hpole (ne_zero_of_isPrincipalTriple hG ht) hinc hproj hlie hcl
    hskew htr hC hx, isEllipticWeight_of_model hpole hinc hproj hlie hcl hskew htr hC⟩

/-- **One chart is enough**: at a regular Nahm pole a weight `λ` is elliptic exactly if `s⁻¹` times
the normal operator at one boundary point, in one chart, is an isomorphism from
`s^(λ + 1/2) H¹₀(ℝ⁴₊)` to `s^(λ - 1/2) L²(ℝ⁴₊)`. -/
theorem isEllipticWeight_iff_of_isNormalOperator (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hpole : IsNahmPole g o t F)
    (hx : x ∈ (𝓡∂ 4).boundary W) {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι}
    (hφ : IsOrientedChart o φ) (hxφ : x ∈ φ.source) (hi : φ.source ⊆ P.baseSet i)
    {a : Fin 4 → fieldValues G →L[ℝ] Target (Matrix n n ℂ)}
    {b : fieldValues G →L[ℝ] Target (Matrix n n ℂ)}
    (hab : IsNormalOperator φ (scaledLinearization g F φ i) (coords φ x) a b) :
    IsEllipticWeight P o (scaledLinearization g F) lam ↔
      ∃ T : HalfSpaceSobolev (fieldValues G) (lam + 1 / 2) ≃L[ℝ]
          HalfSpaceLebesgue (equationValues G) (lam - 1 / 2),
        ∀ f, ∀ᵐ z ∂volume.restrict openHalfSpace,
          (T f z : Target (Matrix n n ℂ)) = (z 3)⁻¹ • (∑ μ, a μ ((f.1 z).2 μ) + b (f.1 z).1) := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨hlie, proj, cl, hproj, hcl, hskew, htr, hC⟩ := exists_poleModel hG ht
  have hinc := Submodule.range_subtype (Submodule.span ℝ (Gauge.lieAlgebra G))
  have h := exists_equiv_iff_abs_lt (lam := lam) hpole (ne_zero_of_isPrincipalTriple hG ht) hinc
    hproj hlie hcl hskew htr hC hx hφ hxφ hi hab
  exact (isEllipticWeight_iff_abs_lt hG ht hpole hx).trans h.symm

end KapustinWitten

end
