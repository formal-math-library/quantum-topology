/-
Curves in a symplectisation as maps to a Euclidean space.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Basic
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.Ambient

/-!
# Curves in a Euclidean space

A closed manifold lies in a Euclidean space, and a curve in its symplectisation becomes a map from
the surface to the product of a line and this space.

## Main definitions

* `FarFloer.Taubes.ambientCurve ι v`: the curve as such a map.
-/

universe u

open Complex EmbeddedContact Filter Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)} {v : Parametrisation M}
  {η : v.Domain → ℝ × Space} {U : Set v.Domain}

variable (ι v) in
/-- The curve as a map to the product of a line and a Euclidean space. -/
def ambientCurve (z : v.Domain) : ℝ × EuclideanSpace ℝ (Fin N) :=
  ((v.map z).1, ι (v.map z).2)

variable (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
include hι

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a curve in the Euclidean space. -/
theorem hasMFDerivAt_ambientCurve {z : v.Domain}
    (hv : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map z) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) (ambientCurve ι v) z
      ((ambientVector ι (v.map z).2).comp (curveDeriv v z)) := by
  have h1 := hv.fst.hasMFDerivAt
  have h2 := (hι.mdifferentiableAt (x := (v.map z).2) (by simp)).hasMFDerivAt.comp z
    hv.snd.hasMFDerivAt
  exact ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩

omit [IsManifold (𝓡 3) ∞ M] in
theorem contMDiffOn_ambientCurve
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map U) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ (ambientCurve ι v) U :=
  (contMDiff_fst.comp_contMDiffOn hv).prodMk_space
    (hι.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hv))

/-- Smooth sections are smooth in the Euclidean space. -/
theorem IsSmoothAlong.contMDiffOn_ambientVector (hη : IsSmoothAlong v η U) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞
      (fun z => ambientVector ι (v.map z).2 (η z)) U := by
  refine hη.1.prodMk_space fun z hz => ?_
  have h1 := (hι.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn hη.2 z hz
  have h2 := (Bundle.contMDiffWithinAt_totalSpace.1 h1).2
  simp only [trivializationAt_model_space_apply] at h2
  exact h2

end FarFloer.Taubes
