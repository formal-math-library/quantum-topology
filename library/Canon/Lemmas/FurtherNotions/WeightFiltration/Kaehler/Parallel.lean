/-
The complex structure of a Kähler manifold is parallel.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.FrameConnection
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Structure

/-!
# The complex structure of a Kähler manifold is parallel

## Main results

* `FurtherNotions.WeightFiltration.IsKahler.christoffel_apply`: the Christoffel symbols at the centre of
  a chart are complex linear.
* `FurtherNotions.WeightFiltration.IsKahler.hasFDerivAt_frameConj`: in a frame parallel at a point the
  complex structure is constant to first order.
-/

open Bundle Manifold Module Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherNotions.WeightFiltration

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

namespace IsKahler

variable (h : IsKahler J g)

include h

/-- The metric in a chart is invariant. -/
theorem chartMetric_apply (c : M) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) (u v : EuclideanSpace ℝ (Fin n)) :
    leviCivita.chartMetric g c z (J u) (J v) = leviCivita.chartMetric g c z u v := by
  have hq := (extChartAt (𝓡 n) c).map_target hz
  set q := (extChartAt (𝓡 n) c).symm z
  have hc := fun w => h.commutes c q q hq (mem_extChartAt_source q) w
  refine Eq.trans ?_ (h.inner_apply q (tangentCoordChange (𝓡 n) c q q u)
    (tangentCoordChange (𝓡 n) c q q v))
  rw [← hc, ← hc]
  rfl

/-- The derivative of the metric in a chart is invariant. -/
theorem fderiv_chartMetric_apply (c : M) (w u v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (leviCivita.chartMetric g c) (extChartAt (𝓡 n) c c) w (J u) (J v) =
      fderiv ℝ (leviCivita.chartMetric g c) (extChartAt (𝓡 n) c c) w u v := by
  set G := leviCivita.chartMetric g c
  set z := extChartAt (𝓡 n) c c
  have hG : DifferentiableAt ℝ G z := leviCivita.differentiableAt_chartMetric g c
  have hd : ∀ a b : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun y => G y a b) (((fderiv ℝ G z).flip a).flip b) z := fun a b =>
    ((hG.hasFDerivAt.clm_apply (hasFDerivAt_const a z)).clm_apply
      (hasFDerivAt_const b z)).congr_fderiv (by ext; simp)
  have hev : (fun y => G y (J u) (J v)) =ᶠ[𝓝 z] fun y => G y u v :=
    ((isOpen_extChartAt_target c).eventually_mem (mem_extChartAt_target c)).mono
      fun y hy => h.chartMetric_apply c hy u v
  exact DFunLike.congr_fun ((hd (J u) (J v)).unique ((hd u v).congr_of_eventuallyEq hev)) w

/-- **The Christoffel symbols are complex linear at the centre of a chart.** -/
theorem christoffel_apply (c : M) (u v : EuclideanSpace ℝ (Fin n)) :
    Riemannian.christoffel (leviCivita.chartMetric g c) (extChartAt (𝓡 n) c c) u (J v) =
      J (Riemannian.christoffel (leviCivita.chartMetric g c) (extChartAt (𝓡 n) c c) u v) := by
  set G := leviCivita.chartMetric g c with hGdef
  set z := extChartAt (𝓡 n) c c with hzdef
  have hi : (G z).IsInvertible := leviCivita.isInvertible_chartMetric g c
  have hinv : ∀ a b, G z (J a) (J b) = G z a b := h.chartMetric_apply c (mem_extChartAt_target c)
  have hJ := h.apply_apply
  have hskew : ∀ a b, G z (J a) b = -G z a (J b) := fun a b => by
    rw [← hinv a (J b), hJ, map_neg, neg_neg]
  have hD := h.fderiv_chartMetric_apply c
  have hDs : ∀ w a b, fderiv ℝ G z w (J a) b = -fderiv ℝ G z w a (J b) := fun w a b => by
    rw [← hD w a (J b), hJ, map_neg, neg_neg]
  have hsymm : ∀ w a b, fderiv ℝ G z w a b = fderiv ℝ G z w b a := fun w a b =>
    Riemannian.fderiv_bilin_symm (leviCivita.chartMetric_symm g c) z w a b
  have hlow : ∀ a b w, G z (Riemannian.christoffel G z a b) w =
      Riemannian.christoffelLower G z a b w := fun a b w => by
    rw [Riemannian.christoffel, hi.self_apply_inverse]
  have key : ∀ w, G z (Riemannian.christoffel G z u (J v)) w =
      G z (J (Riemannian.christoffel G z u v)) w := fun w => by
    have h1 := h.closed c u v w
    have h2 := h.closed c u (J v) (J w)
    rw [← hGdef, ← hzdef] at h1 h2
    rw [hJ, hJ, hD, ContinuousLinearMap.map_neg₂, ContinuousLinearMap.map_neg₂,
      hsymm (J v) w u] at h2
    rw [hsymm v (J w) u, hDs w u v] at h1
    rw [hskew, hlow, hlow, Riemannian.christoffelLower_eq, Riemannian.christoffelLower_eq]
    linarith [hDs u v w]
  rw [← hi.inverse_apply_self (Riemannian.christoffel G z u (J v)),
    ← hi.inverse_apply_self (J (Riemannian.christoffel G z u v)), ContinuousLinearMap.ext key]

/-- The complex structure in a frame. -/
theorem hasFDerivAt_frameConj (c : M)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F (extChartAt (𝓡 n) c c))
    (hi : (F (extChartAt (𝓡 n) c c)).IsInvertible)
    (hder : ∀ v w, fderiv ℝ F (extChartAt (𝓡 n) c c) v w =
      -Riemannian.christoffel (leviCivita.chartMetric g c) (extChartAt (𝓡 n) c c) v
        (F (extChartAt (𝓡 n) c c) w)) :
    HasFDerivAt (fun z => (F z).inverse.comp (J.comp (F z)))
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (extChartAt (𝓡 n) c c) := by
  set z := extChartAt (𝓡 n) c c
  have hJd : DifferentiableAt ℝ (fun y => (F y).inverse) z :=
    ((hi.contDiffAt_map_inverse (n := 1)).differentiableAt (by simp)).comp z hF
  have hd := hJd.hasFDerivAt.clm_comp ((hasFDerivAt_const J z).clm_comp hF.hasFDerivAt)
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_)
  have h1 : J (F z w) = F z ((F z).inverse (J (F z w))) := (hi.self_apply_inverse _).symm
  have h2 : fderiv ℝ (fun y => (F y).inverse) z v (J (F z w)) = (F z).inverse
      (Riemannian.christoffel (leviCivita.chartMetric g c) z v (J (F z w))) := by
    rw [h1, FormCoeff.fderiv_inverse_apply hF hi, hder, map_neg, neg_neg, ← h1]
  have h3 : Riemannian.christoffel (leviCivita.chartMetric g c) z v (J (F z w)) =
      J (Riemannian.christoffel (leviCivita.chartMetric g c) z v (F z w)) :=
    h.christoffel_apply c v (F z w)
  simp [h2, h3, hder]

end IsKahler

end FurtherNotions.WeightFiltration

end
