import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.StripTurn
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Upright
import Canon.Published2.SkeinCrossing

/-!
# Positive crossings of bands in three-space

The proofs describe a positive crossing of framed bands in three-space by a smooth map `φ` of
three-space that embeds the standard cube, with a map `J` that inverts it there and preserves the
orientation, and by the times and speeds at which the two bands run through the cube. Such data
exist exactly when the bands have a positive crossing in the official sense.

## Main results

* `Published2.Links.SkeinCrossing.isPositiveCrossing_iff`: the cube is an oriented coordinate ball.
* `Published2.Links.SkeinCrossing.exists_isCubeCrossing_iff`: any smooth map of three-space.
-/

open Set Skein SkeinStructure.BandBridge
open scoped Manifold ContDiff

namespace Published2.Links.SkeinCrossing

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {J φ φ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i j : Fin n}

/-- **Positive crossings.** In an oriented coordinate ball `φ` of three-space the band `b i` passes
over the band `b j` in a positive crossing, in the official sense, exactly when the crossing has the
data of the proofs: an inverse of `φ`, and times and speeds of the two bands. -/
theorem isPositiveCrossing_iff (hb : IsBandFamily (𝓡 3) b)
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) :
    Published2.SkeinCrossing.IsPositiveCrossing (Manifold.Orientation.euclidean 3) b φ i j ↔
      ∃ J t₁ c₁ t₂ c₂, IsCubeCrossing J φ b i j t₁ c₁ t₂ c₂ := by
  constructor
  · rintro ⟨⟨-, -, h, -, -⟩, ⟨t₁, c₁, hc₁, h₁⟩, t₂, c₂, hc₂, h₂⟩
    obtain ⟨J, hJ⟩ := exists_isCubeChart hφ
    exact ⟨J, t₁, c₁, t₂, c₂, hJ, hc₁, hc₂, fun t ht s hs => by simpa using h₁ t ht s hs,
      fun t ht s hs => by simpa using h₂ t ht s hs, h⟩
  · rintro ⟨J, t₁, c₁, t₂, c₂, h⟩
    exact ⟨⟨hb, hφ, h.inter, ⟨0, t₁, c₁, 1, h.pos₁.ne', abs_one, h.overPiece⟩,
        ⟨0, t₂, c₂, -1, h.pos₂.ne', by simp, h.underPiece⟩⟩,
      ⟨t₁, c₁, h.pos₁, fun t ht s hs => by simpa using h.overPiece t ht s hs⟩,
      ⟨t₂, c₂, h.pos₂, fun t ht s hs => by simpa using h.underPiece t ht s hs⟩⟩

/-- A map with an inverse as in the proofs agrees on the standard cube with an oriented coordinate
ball. -/
theorem exists_isOrientedBall_of_isCubeChart (h : IsCubeChart J φ) :
    ∃ φ', IsOrientedBall (Manifold.Orientation.euclidean 3) φ' ∧ EqOn φ' φ standardBall := by
  have hc : Continuous fun x => (fderiv ℝ φ x).det :=
    ContinuousLinearMap.continuous_det.comp (h.contDiff.continuous_fderiv (by simp))
  refine exists_isOrientedBall_of_contMDiffOn _ (isOpen_Ioi.preimage hc) (fun x hx => ?_)
    h.contDiff.contMDiff.contMDiffOn
    (fun x hx => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hx) h.injOn
  have h1 : (fderiv ℝ J (φ x)).det * (fderiv ℝ φ x).det = 1 := by
    refine (LinearMap.det_comp _ _).symm.trans (Eq.trans (congrArg _ ?_)
      (LinearMap.det_id (A := ℝ) (M := EuclideanSpace ℝ (Fin 3))))
    exact LinearMap.ext (h.fderiv_left_inv x hx)
  exact (pos_iff_pos_of_mul_pos (h1 ▸ one_pos)).1 (h.det_pos _)

/-- The data of a crossing only depend on the map on the standard cube. -/
theorem isCubeCrossing_of_eqOn (hφ : ContDiff ℝ ∞ φ) (he : EqOn φ' φ standardBall)
    {t₁ c₁ t₂ c₂ : ℝ} (h : IsCubeCrossing J φ' b i j t₁ c₁ t₂ c₂) :
    IsCubeCrossing J φ b i j t₁ c₁ t₂ c₂ := by
  have hl (x) (hx : x ∈ standardBall) : J (φ x) = x := he hx ▸ h.chart.left_inv x hx
  refine ⟨⟨hφ, h.chart.injOn.congr he, h.chart.contDiff_inv, h.chart.injective_inv,
    h.chart.det_pos, hl, fun x hx w => ?_⟩, h.pos₁, h.pos₂,
    fun x hx s hs => (h.overPiece x hx s hs).trans (he (overStrip_mem_standardBall ⟨hx, hs⟩)),
    fun x hx s hs => (h.underPiece x hx s hs).trans (he (underStrip_mem_standardBall ⟨hx, hs⟩)), ?_⟩
  · exact congrArg (fun A : _ →L[ℝ] _ => A w)
      (Homfly.fderiv_comp_eq_of_eqOn hφ h.chart.contDiff_inv hl hx)
  · rw [← he.image_eq, h.inter]
    exact (he.mono inter_subset_right).image_eq

/-- **Positive crossings, all cubes.** For a family of bands `b` and any smooth map `φ` of
three-space the data of the proofs exist exactly when `φ` agrees on the standard cube with an
oriented coordinate ball in which `b i` passes over `b j` in a positive crossing. -/
theorem exists_isCubeCrossing_iff (hb : IsBandFamily (𝓡 3) b) (hφ : ContDiff ℝ ∞ φ) :
    (∃ J t₁ c₁ t₂ c₂, IsCubeCrossing J φ b i j t₁ c₁ t₂ c₂) ↔
      ∃ φ', EqOn φ' φ standardBall ∧ Published2.SkeinCrossing.IsPositiveCrossing
        (Manifold.Orientation.euclidean 3) b φ' i j := by
  constructor
  · rintro ⟨J, t₁, c₁, t₂, c₂, h⟩
    obtain ⟨φ', hφ', he⟩ := exists_isOrientedBall_of_isCubeChart h.chart
    exact ⟨φ', he, (isPositiveCrossing_iff hb hφ').2 ⟨J, t₁, c₁, t₂, c₂,
      isCubeCrossing_of_eqOn (contMDiff_iff_contDiff.1 hφ'.1) he.symm h⟩⟩
  · rintro ⟨φ', he, h⟩
    obtain ⟨J, t₁, c₁, t₂, c₂, h'⟩ := (isPositiveCrossing_iff hb h.1.2.1).1 h
    exact ⟨J, t₁, c₁, t₂, c₂, isCubeCrossing_of_eqOn hφ he h'⟩

end Published2.Links.SkeinCrossing
