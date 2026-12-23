/-
The tube along which the thin handle of the rounded trace is attached.
-/
import Canon.Lemmas.Kirby.DualHandles.Handle
import Canon.Lemmas.Knot.TubeMapDisc
import Canon.Lemmas.Manifold.RadialEmbedding

/-!
# The tube of the thin handle

The lower half of the boundary of the ring, in the coordinates `(a, b)` of the thin handle, is the
surface `(3/2 R • e^{it}, √S • p)` for `p` in the unit disc, with `R = lowRad (‖p‖²)` and
`S = lowSlope (‖p‖²)`.  Seen from the centre `‖a‖ = 2`, `b = 0` of the ball it lies over the points
`√S / (2 - 3/2 R) • p` of the discs of a tube.  This map of the plane is an embedding, so the thin
handle is attached along a tube of the same link with the same framing.

## Main definitions

* `Kirby.thinTube T`: this tube.

## Main results

* `Kirby.sphereLinkingNumber_corePair_thinTube`: it has the framing of `T`.
-/

open Set Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

open DualHandles

/-- The distance in the first coordinate from the centre of the ball to the boundary of the ring, in
the squared norm of the disc coordinate. -/
def thinDepth (t : ℝ) : ℝ := 2 - 3 / 2 * lowRad t

/-- The factor of the disc coordinate. -/
def thinFactor (t : ℝ) : ℝ := √(lowSlope t) / thinDepth t

variable {t : ℝ}

/-- The distance is positive. -/
theorem thinDepth_pos (h : 0 ≤ t) : 0 < thinDepth t := by
  rw [thinDepth]
  linarith [(lowRad_mem h).2]

/-- The factor is positive. -/
theorem thinFactor_pos (h : 0 ≤ t) : 0 < thinFactor t :=
  div_pos (Real.sqrt_pos.2 (lowSlope_pos (by linarith))) (thinDepth_pos h)

/-- The factor is smooth. -/
theorem contDiffAt_thinFactor (h : 0 ≤ t) : ContDiffAt ℝ ∞ thinFactor t :=
  ((contDiffAt_lowSlope (by linarith)).sqrt (lowSlope_pos (by linarith)).ne').div
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_lowRad (by linarith))))
    (thinDepth_pos h).ne'

/-- The squared norm of the new disc coordinate increases with positive derivative. -/
theorem exists_hasDerivAt_mul_thinFactor_sq (h : 0 < t) :
    ∃ d, HasDerivAt (fun t => t * thinFactor t ^ 2) d t ∧ 0 < d := by
  obtain ⟨d, hd, hd0, -⟩ := deriv_lowHeight h.le
  have he0 := thinDepth_pos h.le
  have he : HasDerivAt thinDepth (-(3 / 2 * (3 / (2 * (t + 2) ^ 2)))) t :=
    ((hasDerivAt_lowRad (by linarith)).const_mul _).const_sub 2
  have hH : 0 < lowHeight t := by
    rw [← mul_lowSlope (by linarith)]
    exact mul_pos h (lowSlope_pos (by linarith))
  refine ⟨_, (hd.div (he.pow 2) (pow_pos he0 2).ne').congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [lt_mem_nhds h] with s hs
    show s * thinFactor s ^ 2 = lowHeight s / thinDepth s ^ 2
    rw [thinFactor, div_pow, Real.sq_sqrt (lowSlope_pos (by linarith)).le, ← mul_div_assoc,
      mul_lowSlope (by linarith)]
  · have h1 : 0 < 3 / 2 * (3 / (2 * (t + 2) ^ 2)) := by positivity
    refine div_pos ?_ (pow_pos (pow_pos he0 2) 2)
    have h2 : 0 ≤ d * thinDepth t ^ 2 := mul_nonneg hd0 (sq_nonneg _)
    have h3 : 0 < lowHeight t * (2 * thinDepth t * (3 / 2 * (3 / (2 * (t + 2) ^ 2)))) := by
      positivity
    simp only [Pi.pow_apply]
    norm_num
    nlinarith

/-- The change of the disc coordinate is injective. -/
theorem injective_radialMap_thinFactor : Injective (radialMap (E := ℂ) thinFactor) := by
  refine injective_radialMap (fun _ => thinFactor_pos) ?_
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t ht => ?_) fun t ht => ?_
  · exact (continuousAt_id.mul
      ((contDiffAt_thinFactor ht).continuousAt.pow 2)).continuousWithinAt
  · rw [interior_Ici] at ht
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_mul_thinFactor_sq ht
    rwa [hd.deriv]

/-- The change of the disc coordinate has injective differential. -/
theorem injective_fderiv_radialMap_thinFactor (w : ℂ) :
    Injective (fderiv ℝ (radialMap thinFactor) w) := by
  have h0 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  have hf := thinFactor_pos h0
  have hd := ((contDiffAt_thinFactor h0).differentiableAt (by simp)).hasDerivAt
  refine injective_fderiv_radialMap hf hd ?_
  rcases h0.eq_or_lt with h | h
  · rw [← h] at hf ⊢
    linarith
  obtain ⟨d, hd', h'⟩ := exists_hasDerivAt_mul_thinFactor_sq h
  rw [hd'.unique ((hasDerivAt_id' _).mul (hd.pow 2))] at h'
  refine (pos_iff_pos_of_mul_pos (?_ : 0 < thinFactor (‖w‖ ^ 2) * _)).1 hf
  refine h'.trans_eq ?_
  norm_num
  ring

variable {n : ℕ}

/-- The tube along which the thin handle is attached. -/
def thinTube {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : Knot.Link (𝓡 3) M n} (T : Knot.Tube K) : Knot.Tube K :=
  T.mapDisc (contDiff_radialMap fun _ => contDiffAt_thinFactor) injective_radialMap_thinFactor
    injective_fderiv_radialMap_thinFactor (radialMap_zero _)

/-- **The tube of the thin handle has the framing of the given tube.** -/
theorem sphereLinkingNumber_corePair_thinTube
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube K)
    (i : Fin n) :
    ((thinTube T).corePair i).sphereLinkingNumber 0 1 =
      (T.corePair i).sphereLinkingNumber 0 1 := by
  refine T.sphereLinkingNumber_corePair_mapDisc _ _ _ _ (thinFactor_pos zero_le_one) ?_ i
  simp [radialMap]

end Kirby

end
