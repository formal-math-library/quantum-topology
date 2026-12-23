import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrameTransport
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleCoordinates

/-!
# Coordinates of the triangle on a diffeomorphic surface

Bands and coordinates of the torus in the coordinates of a map `ι` to a three-manifold stay so
after a diffeomorphism with positive Jacobian, with the map composed accordingly.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.IsTriangleCoordinates.transport`: the
  coordinates carried along. -/

open scoped Manifold ContDiff

open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')

/-- The coordinates carried along. -/
theorem IsTriangleCoordinates.transport {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
    {t : ℕ} {φ : Fin t → EuclideanSpace ℝ (Fin 3) → Y} {ι : S → Y} {ι' : S' → Y} {a₀ θ₀ R : ℝ}
    {G : Fin t → ℝ × ℝ → S} {A : ℝ × ℝ → S} (H : IsTriangleCoordinates T φ ι a₀ θ₀ R G A)
    (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) (hι : ι' ∘ e = ι) :
    IsTriangleCoordinates T φ ι' a₀ θ₀ R (fun i => e ∘ G i) (e ∘ A) where
  pos := H.pos
  lt_half := H.lt_half
  isBand i := isBand_diffeomorph_comp e (H.isBand i)
  band_pos i p hp := by
    show 0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (e ∘ G i) p ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (e ∘ G i) p ((0 : ℝ), (1 : ℝ)))
    rw [mfderiv_diffeomorph_comp e ((H.isBand i).contMDiff.mdifferentiableAt (by simp)),
      mfderiv_diffeomorph_comp e ((H.isBand i).contMDiff.mdifferentiableAt (by simp))]
    exact (mul_pos (hpos _) (H.band_pos i p hp)).trans_eq (signedArea_clm_apply _ _ _).symm
  band_disjoint i j p q hp hq h := H.band_disjoint i j p q hp hq (e.injective h)
  band_notMem i p hp := by
    rw [show ι' ((e ∘ G i) p) = ι (G i p) from congrFun hι _]
    exact H.band_notMem i p hp
  range_core i := by
    rw [← H.range_core i, ← range_comp, ← range_comp, ← hι]
    rfl
  periodic x m n := congrArg e (H.periodic x m n)
  isLocalDiffeomorphAt x hx := (H.isLocalDiffeomorphAt x hx).comp _ _ (e.isLocalDiffeomorph _)
  injective x hx y hy h := H.injective x hx y hy (e.injective h)
  torus_pos x hx := by
    rw [mfderiv_diffeomorph_comp e ((H.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp)),
      mfderiv_diffeomorph_comp e ((H.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp))]
    exact (mul_pos (hpos _) (H.torus_pos x hx)).trans_eq (signedArea_clm_apply _ _ _).symm
  level_torus x hx := (congrFun hι _).trans (H.level_torus x hx)
  notMem_feet := H.notMem_feet

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

end
