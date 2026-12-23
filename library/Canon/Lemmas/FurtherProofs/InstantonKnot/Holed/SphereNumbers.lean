/-
The numbers of the closed sum of two discs, times the torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.NeckVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.SphereSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SphereNumbers

/-!
# The numbers of the sum of two discs

The closed sum of two discs, times the torus, is the product of a sphere and a torus.  For long
necks the area of the sphere is large, and the numbers are known.

## Main result

* `FurtherProofs.InstantonKnot.IsTwoDiscs.hasNumbers`: **the numbers**.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory Metric Filter
open Manifold (FlatTorus)
open SphereFourDiscs

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface

variable {r : ℝ} {S : HoledMetric oneDisc 0 r 1} {S' : HoledMetric oneDisc 0 r (-1)}
  {a a' : holedSurface oneDisc 0 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {γ : ℝ × FlatTorus 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {f : Fin 2 → FlatTorus 2 → ℂ} {hg : IsLineField (𝓡 2) (lineOf f)}
  [MeasurableSpace (holedSurface oneDisc 0 × FlatTorus 2)]
  [BorelSpace (holedSurface oneDisc 0 × FlatTorus 2)]
  {L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface oneDisc 0 × FlatTorus 2) (lineSlice hg) 1}
  {R : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface oneDisc 0 × FlatTorus 2) (lineSlice hg) (-1)}
  {Z : ClosedSum ((𝓡 2).prod (𝓡 2)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) L R}
  {Q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Matrix (Fin 2) (Fin 2) ℂ}
  {s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → FlatTorus 2}
  {u : holedSurface oneDisc 0 → Matrix (Fin 2) (Fin 2) ℂ}

/-- **The numbers of the sum of two discs.** -/
theorem IsTwoDiscs.hasNumbers (h : IsTwoDiscs S S' a a' γ) (hr : 0 < r)
    (hf : ∀ i, squareLine.toMetricBundle.IsSmooth (f i)) (hf' : ∀ y, ∑ i, ‖f i y‖ ^ 2 = 1)
    (hL : L.frame.frame = (S.frame.prod squareTorus).frame) (hu : S'.IsCollarLine u)
    (hZ : Z.IsProduct γ Q s) (ha : ∀ x, Q (a x) = .single 0 0 1 ∧ s (a x) = 0)
    (ha' : ∀ x, Q (a' x) = u x ∧ s (a' x) = 0)
    (hn : ∀ n p, p.1 ∉ S.map '' {p | 0 < p.1} →
      p ∈ (Z.neck n).left.source ∧ (Z.neck n).left p = (a p.1, p.2)) :
    Z.HasNumbers (fun _ => -2) fun _ => 2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (400 * π ^ 3)] with n hn'
  obtain ⟨T, hT, hγ⟩ := hZ.exists_frame_eq n
  obtain ⟨κ, hκ⟩ := Z.exists_hasPlaneFactor n
  obtain ⟨U, hU⟩ := h.exists_isEquivalence hr hf hf' hL hu hZ ha ha' hn n 0
  exact QuaternionBundle.hasNumbers_of_area hT hU hκ
    (hn'.trans_le (le_trans (by linarith) hγ.le_volume))

end FurtherProofs.InstantonKnot
