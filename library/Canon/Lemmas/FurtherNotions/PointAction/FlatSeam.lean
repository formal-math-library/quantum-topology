/-
A framed link which is flat in tubes round banded points runs through these points.
-/
import Canon.Lemmas.FurtherNotions.FlatCrossing.Lengthwise
import Canon.Lemmas.FurtherNotions.FlatCrossing.Tubes
import Canon.Lemmas.FurtherNotions.PointAction.SeamTangle
import Canon.Lemmas.Skein.BandLengthwise

/-!
# Flat framed links run through banded points

A framed link of a 3-manifold, which is flat in tubes over charts of a surface and does not meet
the surface outside the tubes, runs through banded points of the surface: their intervals are the
segments of the charts over which the link is flat, and their colours the numbers of its strips.

## Main results

* `FurtherNotions.PointAction.mem_iff_of_isFlat`: the surface meets the link in the cables.
* `FurtherNotions.PointAction.runsThrough_of_isFlat_height`: it runs through the banded points.
-/

open Filter Function Set Skein WRT FurtherNotions.FlatCrossing
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.PointAction

variable {S : BordismB.ExtendedSurface} {P : BandedPoints S} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {B : ℝ × S.surface.carrier → X} {D : Set ℂ}
  {E : Fin P.count → ℂ → S.surface.carrier} {e : Fin P.count → ℂ × ℝ → X} {a m r : ℝ} (ha : 0 < a)
  (he : ∀ i, ∀ v ∈ D, ∀ z, |z| ≤ a → e i (v, z) = B (z, E i v))
  (hD : ∀ t ∈ Icc (-1 : ℝ) 1, ((m + r * t : ℝ) : ℂ) ∈ D)
  (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i (m + r * t : ℝ) = P.interval i t)
  {J : FramedLink (𝓡∂ (2 + 1)) X} (hJ : IsFlat D e a m r P.colour J)
  (hJD : ∀ z, |z| ≤ a → ∀ y, B (z, y) ∈ J → ∃ i, ∃ v ∈ D, E i v = y)

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] in
include hE in
/-- The strands of the cables in the charts. -/
theorem cable_eq_of_charts (i : Fin P.count) (k : Fin (P.colour i)) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : P.cable (finSigmaFinEquiv ⟨i, k⟩) t =
      E i (m + r * cableStrand (P.colour i) k t : ℝ) :=
  (congrArg (fun x : Σ i, Fin (P.colour i) => P.interval x.1 (cableStrand _ x.2 t))
    (finSigmaFinEquiv.symm_apply_apply ⟨i, k⟩)).trans (hE i _ (cableStrand_mem_Icc k ht)).symm

include he hD hE hJ hJD

/-- At the heights at which a framed link is flat it meets the surface in the cables. -/
theorem mem_iff_of_isFlat {z : ℝ} (hz : |z| ≤ a) (y : S.surface.carrier) :
    B (z, y) ∈ J ↔ y ∈ P.cableSet := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, v, hv, rfl⟩ := hJD z hz y h
    rw [← he i v hv z hz] at h
    obtain ⟨k, t, ht, rfl⟩ := (hJ.mem_iff i v hv z (abs_le.1 hz)).1 h
    exact ⟨_, t, ht, cable_eq_of_charts hE i k ht⟩
  · rintro ⟨j, t, ht, rfl⟩
    obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective j
    have hk := hD _ (cableStrand_mem_Icc k ht)
    rw [cable_eq_of_charts hE i k ht, ← he i _ hk z hz]
    exact (hJ.mem_iff i _ hk z (abs_le.1 hz)).2 ⟨k, t, ht, rfl⟩

/-- **A flat framed link runs through banded points** at every height of the tubes and in every
smooth coordinate of the height, if it does not meet the surface outside the tubes. -/
theorem runsThrough_of_isFlat_height {B' : ℝ × S.surface.carrier → X} {φ : ℝ → ℝ}
    (hBi : Injective fun y => B (φ 0, y)) (hφ : ContDiff ℝ ∞ φ) (h0 : |φ 0| < a)
    (h' : 0 < deriv φ 0) (hB : ∀ᶠ x in 𝓝 0, ∀ y, B' (x, y) = B (φ x, y)) : RunsThrough P B' J := by
  obtain ⟨n, b, hb, hJb, hstrip⟩ := hJ.exists_bands
  have hstrip' : ∀ k, ∃ i τ v g, 0 < v * g ∧ |g| = 1 ∧ ∀ x ∈ Icc (-a) a, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (τ + v * x, g * s) = B (x, P.cable k s) := fun j => by
    obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective j
    obtain ⟨l, τ, v, g, hvg, hg, h⟩ := hstrip i k
    exact ⟨l, τ, v, g, hvg, hg, fun z hz t ht => by
      rw [h z hz t ht, he i _ (hD _ (cableStrand_mem_Icc k ht)) z (abs_le.2 hz),
        cable_eq_of_charts hE i k ht]⟩
  choose i τ v g hvg hg hb' using hstrip'
  have hv : ∀ k, v k ≠ 0 := fun k h => (hvg k).ne' (by rw [h, zero_mul])
  have h0a := abs_le.1 h0.le
  let σ : Fin P.strandCount → ℝ := fun k => τ k + v k * φ 0
  have hsep : ∀ k l, i k = i l → ∀ m : ℤ, σ k = σ l + m → k = l := fun k l hkl m hm => by
    have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have h1 := hb' k _ h0a 0 h0I
    have h2 := hb' l _ h0a 0 h0I
    rw [mul_zero] at h1 h2
    rw [hkl, show τ k + v k * φ 0 = _ from hm, hb.apply_add_int, h2] at h1
    exact (BandedPoints.cable_eq_cable h0I h0I (hBi h1)).1.symm
  -- the lengthwise change of every band
  have hρ : ∀ j, ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < deriv ρ x) ∧ (∀ x, ρ (x + 1) = ρ x + 1) ∧
      ∀ k, i k = j → ρ =ᶠ[𝓝 (σ k)] fun u => τ k + v k * φ ((u - σ k) / (v k * deriv φ 0)) := by
    intro j
    have hd : ∀ k, HasDerivAt (fun u => τ k + v k * φ ((u - σ k) / (v k * deriv φ 0))) 1 (σ k) := by
      intro k
      have h1 : HasDerivAt (fun u => (u - σ k) / (v k * deriv φ 0)) (1 / (v k * deriv φ 0)) (σ k) :=
        ((hasDerivAt_id (σ k)).sub_const (σ k)).div_const _
      have h2 : HasDerivAt φ (deriv φ 0) ((σ k - σ k) / (v k * deriv φ 0)) := by
        rw [sub_self, zero_div]
        exact (hφ.differentiable (by simp) 0).hasDerivAt
      have h3 := ((h2.comp (σ k) h1).const_mul (v k)).const_add (τ k)
      have := hv k
      have := h'.ne'
      rwa [show v k * (deriv φ 0 * (1 / (v k * deriv φ 0))) = 1 by field_simp] at h3
    obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_lengthwise_germs (K := {k // i k = j}) (s := fun k => σ k)
      (φ := fun k u => τ k + v k * φ ((u - σ k) / (v k * deriv φ 0)))
      (fun k l m h => Subtype.ext (hsep k l (k.2.trans l.2.symm) m h))
      (fun k => contDiff_const.add (contDiff_const.mul (hφ.comp (by fun_prop))))
      (fun k => by simp [σ]) (fun k => by rw [(hd k).deriv]; exact one_pos)
    exact ⟨ρ, h1, h2, h3, fun k hk => h4 ⟨k, hk⟩⟩
  choose ρ hρ hρpos hρper hρe using hρ
  -- all coordinates are good near the seam
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), (∀ y, B' (x, y) = B (φ x, y)) ∧ |φ x| < a ∧
      ∀ k, ρ (i k) (σ k + v k * deriv φ 0 * x) = τ k + v k * φ x := by
    refine hB.and ((hφ.continuous.abs.continuousAt.eventually_lt continuousAt_const h0).and
      (eventually_all.2 fun k => ?_))
    have h1 : Tendsto (fun x => σ k + v k * deriv φ 0 * x) (𝓝 0) (𝓝 (σ k)) :=
      (by fun_prop : Continuous fun x => σ k + v k * deriv φ 0 * x).tendsto' _ _ (by simp)
    filter_upwards [h1.eventually (hρe _ k rfl)] with x hx
    rw [hx, add_sub_cancel_left, mul_div_cancel_left₀ _ (mul_ne_zero (hv k) h'.ne')]
  obtain ⟨δ, hδ, hev⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hev
  refine ⟨δ, hδ, fun x hx y => ?_, n, fun j p => b j (ρ j p.1, p.2),
    hb.comp_lengthwise hρ hρper hρpos,
    hJb.trans (bandSet_comp_lengthwise b (fun j => (hρ j).continuous) hρper).symm, fun k =>
    ⟨i k, σ k, v k * deriv φ 0, g k, ?_, hg k, fun x hx s hs => ?_⟩⟩
  · obtain ⟨h1, h2, -⟩ := hev (abs_le.1 hx.le)
    rw [h1]
    exact mem_iff_of_isFlat he hD hE hJ hJD h2.le y
  · rw [mul_right_comm]
    exact mul_pos (hvg k) h'
  · obtain ⟨h1, h2, h3⟩ := hev hx
    rw [h1, ← hb' k _ (abs_le.1 h2.le) s hs]
    exact congrArg (fun u => b (i k) (u, g k * s)) (h3 k)

include ha in
/-- A flat framed link runs through banded points at the height zero. -/
theorem runsThrough_of_isFlat (hB : Injective B) : RunsThrough P B J :=
  runsThrough_of_isFlat_height he hD hE hJ hJD (φ := id) (fun _ _ h => congrArg Prod.snd (hB h))
    contDiff_id (by simpa using ha) (by simp) (.of_forall fun _ _ => rfl)

end FurtherNotions.PointAction
