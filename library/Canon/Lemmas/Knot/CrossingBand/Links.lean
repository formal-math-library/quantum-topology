/-
The links of the two half-twisted bands of a surface in band position, in the model of the
crossing.
-/
import Canon.Lemmas.Knot.BandLinks
import Canon.Lemmas.Knot.CrossingBand.Position
import Canon.Lemmas.Knot.SingularCurves

/-!
# The links of the half-twisted bands form a skein triple

Let a link `L` be in band position for two different components, and let `L₊`, `L₋` be the links
in which the two components are merged through the half-twisted band with twist `1`,
respectively `-1` (`Knot.IsBandLink`).  Then `(L₊, L₋, L)` is a skein triple, for the oriented
ball `Knot.bandChart`; and, pulled back by the chart, `L₊` and `L₋` are the pull-back of `L`
with its standard smoothing in the standard ball replaced by the standard crossing, respectively
by its mirror image (`Knot.IsCrossingOf`).

## Main results

* `Knot.IsBandLink.isCrossingOf`: the link of a half-twisted band, seen through the chart.
* `Knot.IsBandLink.isSkeinTriple`: the links of the two bands form a skein triple with `L`.
* `Knot.IsBandPosition.exists_isCrossingOf`: the two links of a surface in band position.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Knot

open Skein

variable {n : ℕ}

/-- The velocity of the image of a link of `ℝ³` under a diffeomorphism is the image of the
velocity under the derivative of the diffeomorphism. -/
theorem deriv_mapDiffeo {m : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (i : Fin m) (t : ℝ) :
    deriv (L.mapDiffeo Φ i) t = fderiv ℝ Φ (L i t) (deriv (L i) t) := by
  have hL : HasDerivAt (L i) (deriv (L i) t) t :=
    ((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (L i t)) (L i t) :=
    ((contDiff_diffeo Φ).differentiable (by simp)).differentiableAt.hasFDerivAt
  exact (hΦ.comp_hasDerivAt t hL).deriv

namespace IsBandLink

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)} {i j : Fin (n + 2)}
  {e : Fin n → Fin (n + 2)} {a c b d v σ : ℝ}
  {K Kp Km : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The merged component runs through the second arc of the band after the time of one round of
the component `j`. -/
theorem apply_under (h : IsBandLink L i j e a c b d v σ K) {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) :
    K 0 (v * (2 * Real.pi / d) + v * t) = bandUnderArc σ t := by
  have h1 := h.merge.eq_under (2 * Real.pi / d + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [add_sub_cancel_left] at h1
  rw [← _root_.mul_add]
  exact h1

/-- **The link of a half-twisted band, seen through the chart of the band position**: the
pull-back of the link `K` of the band with twist `σ` is the pull-back of `L` with the standard
smoothing in the standard ball replaced by the crossing with the strands `(t, 0, σ hill t)` and
`(0, t, -σ hill t)`. -/
theorem isCrossingOf (hpos : IsBandPosition L F i j) (h : IsBandLink L i j e a c b d v σ K) :
    IsCrossingOf σ (L.mapDiffeo bandChartDiffeo.symm) (K.mapDiffeo bandChartDiffeo.symm) 0 0
      (v * (2 * Real.pi / d)) v := by
  have hinj : Function.Injective bandChartInv :=
    Function.LeftInverse.injective bandChart_bandChartInv
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, ?_, fun k s l u hsu => ?_⟩
  · rw [Link.mapDiffeo_apply, zero_add]
    have h1 : K 0 (v * t) = bandOverArc σ t := h.merge.eq_over t ht
    rw [h1, ← bandChart_overStrand]
    exact bandChartInv_bandChart _
  · rw [Link.mapDiffeo_apply, h.apply_under ht, ← bandChart_underStrand]
    exact bandChartInv_bandChart _
  · have h1 := congrArg (fun s => bandChartInv '' s) (h.inter_image_standardBall hpos)
    simp only [image_inter hinj, image_image, bandChartInv_bandChart, image_id'] at h1
    rw [Link.carrier_mapDiffeo]
    exact h1
  · have h1 := congrArg (fun s => bandChartInv '' s) h.diff_image_standardBall
    simp only [image_sdiff hinj, image_image, bandChartInv_bandChart, image_id'] at h1
    rw [Link.carrier_mapDiffeo, Link.carrier_mapDiffeo]
    exact h1
  · have hKL : K k s = L l u := bandChartDiffeo.symm.injective hsu
    obtain ⟨r, hr, hd⟩ := h.exists_deriv_eq_smul hKL
    refine ⟨r, hr, ?_⟩
    rw [deriv_mapDiffeo, deriv_mapDiffeo, hKL, hd, map_smul]

/-- **The links of the two half-twisted bands form a skein triple** with the link of the
surface in band position, for the oriented ball `Knot.bandChart`: the band with twist `1` gives
the positive crossing and the band with twist `-1` the negative one. -/
theorem isSkeinTriple (hpos : IsBandPosition L F i j) (hp : IsBandLink L i j e a c b d v 1 Kp)
    (hm : IsBandLink L i j e a c b d v (-1) Km) :
    IsSkeinTriple (Manifold.Orientation.euclidean 3) Kp Km L := by
  refine ⟨bandChart, isOrientedBall_bandChart,
    ⟨0, 0, 0, v * (2 * Real.pi / d), v, v, hp.pos, hp.pos, fun t ht => ⟨?_, ?_⟩,
      fun t ht => ⟨?_, ?_⟩⟩, ?_, fun k s hs => hp.eq_of_notMem hm hs,
    hpos.carrier_inter_image_standardBall, hp.diff_image_standardBall.symm,
    fun k u l s hks _ => ?_⟩
  · rw [zero_add, ← bandOverArc_one]
    exact hp.merge.eq_over t ht
  · rw [zero_add, ← bandOverArc_neg_one]
    exact hm.merge.eq_over t ht
  · rw [← bandUnderArc_one]
    exact hp.apply_under ht
  · rw [← bandUnderArc_neg_one]
    exact hm.apply_under ht
  · have h1 := hp.inter_image_standardBall hpos
    simp only [one_mul] at h1
    exact h1
  · obtain ⟨r, hr, hd⟩ := hp.exists_deriv_eq_smul hks.symm
    refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
    rw [mfderiv_apply_one_eq_deriv, mfderiv_apply_one_eq_deriv, hd]
    exact (inv_smul_smul₀ hr.ne' (deriv (L k) u)).symm

end IsBandLink

/-- **The two links of a surface in band position.**  For a surface in band position for two
different components there are links `Lp`, `Lm` with one component less that form a skein triple
with `L` in the ball `bandChart`, and whose pull-backs by `bandChart` are the pull-back of `L`
with the standard crossing, respectively its mirror image, in the standard ball. -/
theorem IsBandPosition.exists_isCrossingOf
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {i j : Fin (n + 2)} (hpos : IsBandPosition L F i j) (hij : i ≠ j) :
    ∃ (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (k : Fin (n + 1))
      (a₁ a₂ c : ℝ), 0 < c ∧ IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L ∧
      IsCrossingOf 1 (L.mapDiffeo bandChartDiffeo.symm) (Lp.mapDiffeo bandChartDiffeo.symm)
        k a₁ a₂ c ∧
      IsCrossingOf (-1) (L.mapDiffeo bandChartDiffeo.symm) (Lm.mapDiffeo bandChartDiffeo.symm)
        k a₁ a₂ c := by
  obtain ⟨e, a, c, b, d, v, hK⟩ := hpos.exists_isBandLink hij
  obtain ⟨Kp, hp⟩ := hK 1 one_ne_zero (by rw [abs_one])
  obtain ⟨Km, hm⟩ := hK (-1) (by norm_num) (by rw [abs_neg, abs_one])
  exact ⟨Kp, Km, 0, 0, v * (2 * Real.pi / d), v, hp.pos, hp.isSkeinTriple hpos hm,
    hp.isCrossingOf hpos, hm.isCrossingOf hpos⟩

end Knot
