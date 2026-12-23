/-
The core of a tube in the coverings of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.PlugTube

/-!
# The core of a tube

The cyclic coverings of a neck for two functions on the plane are the same off the core of a tube
around the core of the band.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.Tube.core`: the core of a tube.

## Main results

* `FurtherProofs.PropertyP.BandedSurface.hole_eq_of_notMem_core`: the coverings off the core.
* `FurtherProofs.PropertyP.BandedSurface.IsTubeMap.image_neckTime_le`: the part over the core.
* `FurtherProofs.PropertyP.BandedSurface.IsTubeMap.neck_eq`: the coverings near the boundary.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

open Canon.Band (phase)
open PuncturedPlane (outerTime outerTime_of_le)

/-- The tube contains the band at the times between `-3` and `3`. -/
theorem SurfaceNeck.Tube.exists_point_eq {K : SurfaceNeck} (T : K.Tube) {w : ℂ}
    (hw : |planeTime w| ≤ 3) (q : ℝ × ℝ) : ∃ p, T.point p = (w, T.band q) ∧
      p.2 = q.2 + planeTime w * Complex.I := by
  have hw0 : w ≠ 0 := fun h => by norm_num [h, planeTime] at hw
  have h1 : ((T.sign : ℤ) : ℝ) * (T.sign : ℤ) = 1 := by
    rcases Int.units_eq_one_or T.sign with h | h <;> simp [h]
  refine ⟨(![(T.sign : ℤ) * (w.arg / (2 * Real.pi) - T.slope * q.1), q.1], ⟨q.2, planeTime w⟩),
    Prod.ext ?_ rfl, Complex.mk_eq_add_mul_I _ _⟩
  have h2 : logRadius (planeTime w) = Real.log ‖w‖ := by
    rw [logRadius, tubeTime_eq_self hw, planeTime, mul_div_cancel_left₀ _ (by norm_num),
      add_sub_cancel, Real.log_pow]
    push_cast
    ring
  refine Eq.trans (congrArg Complex.exp (Complex.ext (h2.trans (Complex.log_re w).symm)
    (Eq.trans ?_ (Complex.log_im w).symm))) (Complex.exp_log hw0)
  show 2 * Real.pi * ((T.sign : ℤ) * ((T.sign : ℤ) * (w.arg / (2 * Real.pi) - T.slope * q.1)) +
    T.slope * q.1) = w.arg
  rw [← mul_assoc, h1, one_mul, sub_add_cancel, mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- The part of the tube over a bounded part of the plane. -/
def SurfaceNeck.Tube.core {K : SurfaceNeck} (T : K.Tube) : Set (ℂ × K) :=
  T.point '' {p | outerTime p.2 ≤ 1 / 4}

theorem SurfaceNeck.Tube.isClosed_core {K : SurfaceNeck} (T : K.Tube) : IsClosed T.core := by
  have h1 : T.core = T.point '' (Icc 0 1 ×ˢ {z | outerTime z ≤ 1 / 4}) := by
    refine (image_subset_iff.2 fun p hp => ?_).antisymm (image_mono fun p hp => hp.2)
    refine ⟨(fun i => Int.fract (p.1 i), p.2), ⟨⟨fun i => Int.fract_nonneg _, fun i =>
      (Int.fract_lt_one _).le⟩, hp⟩, T.point_eq_iff.2 ⟨rfl, fun i => ⟨-⌊p.1 i⌋, ?_⟩⟩⟩
    push_cast
    rw [← sub_eq_add_neg, Int.self_sub_floor]
  rw [h1]
  refine ((isCompact_Icc.prod (Metric.isCompact_of_isClosed_isBounded ?_ ?_)).image
    T.isLocalDiffeomorph_point.contMDiff.continuous).isClosed
  · exact isClosed_le PuncturedPlane.contDiff_outerTime.continuous continuous_const
  · exact Metric.isBounded_closedBall.subset fun z hz =>
      mem_closedBall_zero_iff.2 (PuncturedPlane.norm_le_of_outerTime_le hz)

namespace BandedSurface

variable {B : BandedSurface} {V V' : ℂ → ℂ} {hV : IsPlaneFun V} {hV' : IsPlaneFun V'} {k : ℕ}
  [NeZero k] {T : B.neck.Tube}

/-- Off the tube all coverings are the same. -/
theorem hole_eq_of_notMem_core (hV : IsPlaneFun V) (hV' : IsPlaneFun V') (hT : T.band = B.band)
    {w : ℂ × B} (hw : w ∉ T.core) : B.hole hV' w = B.hole hV w := by
  obtain ⟨ζ, s⟩ := w
  by_cases hs : s ∈ range B.band
  · obtain ⟨q, rfl⟩ := hs
    have h1 : 3 ≤ ‖(q.2 + planeTime ζ * Complex.I : ℂ)‖ := by
      by_contra! h1
      have h2 := (Complex.abs_im_le_norm _).trans h1.le
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at h2
      obtain ⟨p, hp, hp'⟩ := T.exists_point_eq h2 q
      refine hw ⟨p, ?_, hp.trans (Prod.ext rfl (congrFun hT q))⟩
      have h3 : outerTime p.2 = -1 := hp' ▸ outerTime_of_le h1.le
      exact h3.trans_le (by norm_num)
    rw [hole_band, hole_band, hV.eq_one _ h1, hV'.eq_one _ h1]
  · have h {V} (hV : IsPlaneFun V) : B.hole hV (ζ, s) = 1 :=
      bandExtend_of_notMem (fun p : ℂ × ℝ => phase p.2 * V (p.2 + planeTime p.1 * Complex.I)) ζ hs
    rw [h, h]

/-- The map of the tube meets all points over the tube. -/
theorem IsTubeMap.exists_eq {Z : PuncturedPlane k} {n : Fin 2 → ℤ}
    {τ : (torusHalf Z n).toPiece → B.piece hV k} (hτ : IsTubeMap T τ) (hT : T.band = B.band)
    (hZ : ⇑Z.toFun = V) {x : B.piece hV k} {p : (Fin 2 → ℝ) × ℂ}
    (hx : (B.base hV k x).proj = T.point p) : ∃ q : RootSpace k Z.toFun × EuclideanSpace ℝ (Fin 2),
      τ (torusPiece.mk n Z.isLocalFrameOn_frame q) = x ∧ q.1.proj = p.2 := by
  have h1 : Z.toFun p.2 = ((B.base hV k x).root / phaseRoot k p.2.re) ^ k := by
    rw [div_pow, RootSpace.root_pow, hx, hole_point T hT, phaseRoot_pow, hZ,
      mul_div_cancel_left₀ _ (Circle.coe_ne_zero _)]
  have h0 : ∀ i, B.label hV k i (B.base hV k x) = B.neck.label i (T.point p) :=
    Fin.forall_fin_two.2 ⟨(congrArg Prod.fst hx).trans (one_mul _).symm,
      congrArg (fun w : ℂ × B => (B.angle w.2 : ℂ)) hx⟩
  have h2 (i) : ∃ m : ℤ, B.labelRoot hV k i x = (-1) ^ m * T.root i p := by
    have h3 : B.labelRoot hV k i x ^ 2 = T.root i p ^ 2 :=
      (IsLabelling.root_sq i x).trans ((h0 i).trans (T.root_sq i p).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  choose m hm using h2
  let q : RootSpace k Z.toFun × EuclideanSpace ℝ (Fin 2) := (.mk p.2 _ (div_ne_zero
    (RootSpace.root_ne_zero _) (phaseRoot_ne_zero k _)) h1, WithLp.toLp 2 fun i => p.1 i + m i)
  have h3 : T.point (torusPlane q) = T.point p := T.point_eq_iff.2 ⟨rfl, fun i => ⟨m i, rfl⟩⟩
  refine ⟨q, piece_ext ((hτ.proj_base q).trans (h3.trans hx.symm)) ?_ fun i => ?_, rfl⟩
  · rw [hτ.root_base]
    exact div_mul_cancel₀ _ (phaseRoot_ne_zero k _)
  · rw [hτ.labelRoot, hm]
    exact T.root_add_int i p.1 _ p.2 m fun _ => rfl

/-- The part of the covering over the core of the tube. -/
theorem IsTubeMap.image_neckTime_le {Z : PuncturedPlane k} {n : Fin 2 → ℤ}
    {τ : (torusHalf Z n).toPiece → B.piece hV k} (hτ : IsTubeMap T τ) (hT : T.band = B.band)
    (hZ : ⇑Z.toFun = V) : τ '' {x | (torusHalf Z n).neckTime x ≤ 1 / 4} =
      {x | (B.base hV k x).proj ∈ T.core} := by
  have h1 (q) : (torusHalf Z n).neckTime (torusPiece.mk n Z.isLocalFrameOn_frame q) =
      outerTime q.1.proj := by
    show outerTime (torusBase n Z.isLocalFrameOn_frame _).1.proj = _
    rw [torusPiece.base_mk]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨q, rfl⟩ := torusPiece.exists_mk_eq n Z.isLocalFrameOn_frame y
    have h2 : outerTime (torusPlane q).2 ≤ 1 / 4 := (h1 q).symm.trans_le hy
    exact ⟨torusPlane q, h2, (hτ.proj_base q).symm⟩
  · rintro ⟨p, hp, hx⟩
    obtain ⟨q, rfl, hq⟩ := hτ.exists_eq hT hZ hx.symm
    have h2 : outerTime q.1.proj ≤ 1 / 4 := by
      rw [hq]
      exact hp
    exact ⟨_, (h1 q).trans_le h2, rfl⟩

/-- The coverings are the same on the neck. -/
theorem IsTubeMap.neck_eq {Z Z' : PuncturedPlane k} {n : Fin 2 → ℤ}
    {τ : (torusHalf Z n).toPiece → B.piece hV k} (hτ : IsTubeMap T τ)
    {τ' : (torusHalf Z' n).toPiece → B.piece hV' k} (hτ' : IsTubeMap T τ')
    (hZ : Z'.outerRoot = Z.outerRoot) {t : ℝ} (ht : 0 < t) (y : HalfTori k) :
    (B.base hV' k (τ' ((torusHalf Z' n).neck (t, y)))).proj =
      (B.base hV k (τ ((torusHalf Z n).neck (t, y)))).proj ∧
    (B.base hV' k (τ' ((torusHalf Z' n).neck (t, y)))).root =
      (B.base hV k (τ ((torusHalf Z n).neck (t, y)))).root ∧
    ∀ i, B.labelRoot hV' k i (τ' ((torusHalf Z' n).neck (t, y))) =
      B.labelRoot hV k i (τ ((torusHalf Z n).neck (t, y))) := by
  obtain ⟨ζ, x, rfl⟩ := isTorusUnion_slicePoint.exists_eq y
  have h (Z : PuncturedPlane k) : (torusHalf Z n).neck (t, slicePoint ζ x) =
      torusPiece.mk n Z.isLocalFrameOn_frame ((Z.outerEnd ζ).toFun (endPlane (t, x)),
        endTorus (t, x)) := torusHalf_neck Z n ζ ht x
  have h1 : torusPlane ((Z'.outerEnd ζ).toFun (endPlane (t, x)), endTorus (t, x)) =
      torusPlane ((Z.outerEnd ζ).toFun (endPlane (t, x)), endTorus (t, x)) :=
    Prod.ext rfl ((Z'.proj_outerEnd ht ζ).trans (Z.proj_outerEnd ht ζ).symm)
  rw [h, h, hτ.proj_base, hτ'.proj_base, hτ.root_base, hτ'.root_base, h1]
  refine ⟨rfl, ?_, fun i => by rw [hτ.labelRoot, hτ'.labelRoot, h1]⟩
  rw [Z'.proj_outerEnd ht, Z.proj_outerEnd ht, Z'.root_outerEnd ht, Z.root_outerEnd ht, hZ]

end BandedSurface

end FurtherProofs.PropertyP
