/-
The skein triple of a Seifert surface in band position, with its two Seifert surfaces.
-/
import Canon.Lemmas.Knot.CrossingBand.Links
import Canon.Lemmas.Knot.CrossingBand.NormalTransport
import Canon.Lemmas.Knot.CrossingBand.SmoothingPosition
import Canon.Lemmas.Knot.CrossingBand.Surface
import Canon.Lemmas.Knot.SeifertSurfaceFamily

/-!
# The skein triple of a Seifert surface in band position

For a Seifert surface `F` of a link `L` in band position (`Knot.IsBandPosition`) for two
different components, the surfaces `Knot.bandSurface F 1` and `Knot.bandSurface F (-1)`, the
surface `F` with a half-twisted band glued in, are oriented Seifert surfaces of two links `L₊`,
`L₋` that form a skein triple `(L₊, L₋, L)`.

The proof pulls the link and the surface back by the chart `Knot.bandChart` of the band
position.  There the surface is in smoothing position (`Knot.IsSmoothingPosition`), the band is
the model band `Knot.crossingBand`, and the surface with the band is an oriented surface by
`Knot.IsSmoothingPosition.exists_isOrientedSurface_crossingBand`; its image under the chart is
the surface with the band.

## Main results

* `Knot.IsBandPosition.exists_isOrientedSurface_bandSurface`: the surface with the band is an
  oriented surface bounded by the link with the crossing, with the old normal on `F`.
* `Knot.IsBandPosition.exists_isSkeinTriple_isOrientedSurface`: the skein triple and its two
  Seifert surfaces.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot

variable {n : ℕ}

/-- **The surface with the band.**  Let `F` be an oriented surface with boundary `L` and positive
normal `ν`, in band position, and let `K` be a link whose pull-back by `bandChart` is the
pull-back of `L` with the crossing of sign `σ` in the standard ball.  Then `F` with the
half-twisted band of sign `σ` glued in is an oriented surface with boundary `K`, for a positive
normal that agrees with `ν` on `F`. -/
theorem IsBandPosition.exists_isOrientedSurface_bandSurface {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i j : Fin (n + 2)}
    (hpos : IsBandPosition L F i j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {k : Fin (n + 1)} {a₁ a₂ c : ℝ}
    (hc : 0 < c)
    (hK : IsCrossingOf σ (L.mapDiffeo bandChartDiffeo.symm) (K.mapDiffeo bandChartDiffeo.symm)
      k a₁ a₂ c) :
    ∃ N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsSeifertMatrix.IsOrientedSurface K (bandSurface F σ) N ∧ ∀ p ∈ F, N p = ν p := by
  have hF' := hF.mapDiffeo bandChartDiffeo.symm det_fderiv_bandChartDiffeo_symm_pos
  obtain ⟨N, hN, hNF, -⟩ := hpos.isSmoothingPosition.exists_isOrientedSurface_crossingBand hσ hF'
    (fun p hp => (hpos.transportUnitNormal_symm_eq hF hp).1)
    (fun p hp => (hpos.transportUnitNormal_symm_eq hF hp).2) hc hK
  have hN' := hN.mapDiffeo bandChartDiffeo det_fderiv_bandChart_pos
  have hK' : (K.mapDiffeo bandChartDiffeo.symm).mapDiffeo bandChartDiffeo = K :=
    Link.ext fun i t => bandChartDiffeo.apply_symm_apply (K i t)
  have hS : bandChartDiffeo '' (bandChartDiffeo.symm '' F ∪ crossingBand σ ∩ Skein.standardBall) =
      bandSurface F σ := by
    rw [image_union, image_image]
    have h1 : (fun x => bandChartDiffeo (bandChartDiffeo.symm x)) '' F = F := by
      simp only [Diffeomorph.apply_symm_apply, image_id']
    rw [h1]
    rfl
  rw [hK', hS] at hN'
  refine ⟨_, hN', fun p hp => ?_⟩
  obtain ⟨-, -, -, -, h1, -⟩ := hF
  exact transportUnitNormal_of_eq_transportUnitNormal_symm bandChartDiffeo (h1 p hp)
    (hNF _ (mem_image_of_mem _ hp))

/-- **The skein triple of a surface in band position.**  For a Seifert surface `F` in band
position for two different components of the link `L`, there are links `L₊`, `L₋` forming a
skein triple `(L₊, L₋, L)` such that `F` with the half-twisted band of sign `1`, respectively
`-1`, glued in is an oriented Seifert surface of `L₊`, respectively of `L₋`, with a positive
normal that agrees on `F` with that of `F`. -/
theorem IsBandPosition.exists_isSkeinTriple_isOrientedSurface
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i j : Fin (n + 2)}
    (hpos : IsBandPosition L F i j) (hij : i ≠ j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν) :
    ∃ (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (νp νm : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L ∧
      IsSeifertMatrix.IsOrientedSurface Lp (bandSurface F 1) νp ∧
      IsSeifertMatrix.IsOrientedSurface Lm (bandSurface F (-1)) νm ∧
      (∀ p ∈ F, νp p = ν p) ∧ (∀ p ∈ F, νm p = ν p) := by
  obtain ⟨Lp, Lm, k, a₁, a₂, c, hc, hT, hKp, hKm⟩ := hpos.exists_isCrossingOf hij
  obtain ⟨νp, hp, hpF⟩ := hpos.exists_isOrientedSurface_bandSurface (Or.inl rfl) hF hc hKp
  obtain ⟨νm, hm, hmF⟩ := hpos.exists_isOrientedSurface_bandSurface (Or.inr rfl) hF hc hKm
  exact ⟨Lp, Lm, νp, νm, hT, hp, hm, hpF, hmF⟩

end Knot
