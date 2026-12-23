import Canon.Bridge.Proofs.Knot.Link
import Canon.Knot.SatelliteLink
import Canon.Lemmas.Checks.Proofs.SatellitePatterns
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Knot.SatelliteLinkUnique
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Other.Proofs.Lemmas.Knot.Satellite.PatternLink

/-!
# Thin patterns in a frame map are satellites

A frame map `G` (`Canon.IsFrameMap`) gives coordinates about a knot of `ℝ³`, its axis. A pattern
`w`, a periodic motion in the plane followed `q` times along the axis, has the model `M`
(`Canon.IsPatternModel G q w M`) when all thin copies `t ↦ G (q t, ε w t)` are isotopic to `M`. This
is the satellite construction: `M` is then the satellite `Knot.IsSatelliteLink` of the axis, framed
by `G`, by the pattern `w`, and conversely. The official satellites allow patterns with several
components and with any course in the solid torus; models are the special case of one component
that runs steadily along the axis.

## Main results

* `Published3.Links.PatternModel.exists_tube`: near the axis a frame map is a tube.
* `Published3.Links.PatternModel.isPatternModel_iff`
-/

noncomputable section

open Function Set Filter
open scoped Manifold ContDiff Real Topology
open Metric (sphere)
open Real (two_pi_pos)

namespace Published3.Links.PatternModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {G : ℝ → ℂ → E}

/-- The coordinates of a frame map with angles instead of turns. -/
def turned (G : ℝ → ℂ → E) (p : ℝ × ℂ) : E := G ((2 * π)⁻¹ * p.1) p.2

/-- The differential of the coordinates with angles. -/
private theorem fderiv_turned (hG : ContDiff ℝ ∞ (uncurry G)) (p v : ℝ × ℂ) :
    fderiv ℝ (turned G) p v =
      fderiv ℝ (uncurry G) ((2 * π)⁻¹ * p.1, p.2) ((2 * π)⁻¹ * v.1, v.2) := by
  let S : ℝ × ℂ →L[ℝ] ℝ × ℂ := ((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have h := (hG.differentiable (by simp) (S p)).hasFDerivAt.comp p S.hasFDerivAt
  exact congrArg (fun D : ℝ × ℂ →L[ℝ] E => D v) h.fderiv

/-- The coordinates with angles are smooth. -/
private theorem contDiff_turned (hG : ContDiff ℝ ∞ (uncurry G)) : ContDiff ℝ ∞ (turned G) :=
  hG.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

/-- The differential of a frame map on the axis is an isomorphism. -/
private theorem exists_equiv_fderiv (hG : Canon.IsFrameMap G) (t : ℝ) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] E, (e : ℝ × ℂ →L[ℝ] E) = fderiv ℝ (turned G) (t, 0) := by
  have hinj : Injective (fderiv ℝ (turned G) (t, 0)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [fderiv_turned hG.contDiff] at hv
    have := (injective_iff_map_eq_zero _).1
      (Canon.injective_of_triple_ne_zero _ (hG.triple_pos ((2 * π)⁻¹ * t)).ne') _ hv
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 this
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_left (inv_ne_zero two_pi_pos.ne')) h2
  exact ⟨(LinearMap.linearEquivOfInjective (fderiv ℝ (turned G) (t, 0) : ℝ × ℂ →ₗ[ℝ] E) hinj
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun p => rfl⟩

/-- The axis of a frame map: the knot `s ↦ G (s / 2π, 0)`. -/
def axis (hG : Canon.IsFrameMap G) : Knot.Link (𝓡 3) E 1 :=
  Knot.Link.ofContDiff (fun _ s => turned G (s, 0))
    (fun _ => (contDiff_turned hG.contDiff).comp (contDiff_id.prodMk contDiff_const))
    (fun _ s => by
      simp only [turned, mul_add, inv_mul_cancel₀ two_pi_pos.ne', hG.periodic])
    (fun _ s h => by
      obtain ⟨e, he⟩ := exists_equiv_fderiv hG s
      have h0 : HasDerivAt (fun s : ℝ => (s, (0 : ℂ))) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
      have h1 := ((contDiff_turned hG.contDiff).differentiable (by simp)
        (s, 0)).hasFDerivAt.comp_hasDerivAt s h0
      rw [show (fun s : ℝ => turned G (s, 0)) = turned G ∘ fun s => (s, 0) from rfl, h1.deriv,
        ← he] at h
      simpa using e.map_eq_zero_iff.1 h)
    fun i j s t h => ⟨Subsingleton.elim i j, by
      obtain ⟨k, hk⟩ := hG.injective_axis _ _ h.symm
      exact ⟨k, by field_simp at hk; linarith⟩⟩

/-- **Thin tubes.** The coordinates of a frame map near the axis are a tube of the axis. In the
3-sphere it preserves orientation, and its framing is the linking number of the axis with its
push-offs `s ↦ G (s / 2π, ε)`. -/
theorem exists_tube (hG : Canon.IsFrameMap G) :
    ∃ (R : ℝ) (T : Knot.Tube (axis hG)) (k : ℤ), 0 < R ∧
      (∀ θ w, T 0 (θ, w) = turned G (θ, OpenPartialHomeomorph.univBall (0 : ℂ) R w)) ∧
      T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) ∧ T.toSphere.HasFraming 0 k ∧
      ∀ ε : ℝ, 0 < ε → ε < R → Knot.linkingIntegral (fun s => turned G (s, 0))
        (fun s => turned G (s, (ε : ℂ))) = 4 * π * k := by
  have hΦ := contDiff_turned hG.contDiff
  have hper : ∀ t z, turned G (t + 2 * π, z) = turned G (t, z) := fun t z => by
    simp only [turned, mul_add, inv_mul_cancel₀ two_pi_pos.ne', hG.periodic]
  obtain ⟨R, hR, -, T, hT⟩ := Knot.Tube.exists_eq_comp_univBall (axis hG) (fun _ => turned G)
    (fun _ => hΦ) (fun _ => hper) (fun _ _ => rfl) (fun _ => exists_equiv_fderiv hG) one_pos
  have hfun : T 0 = fun q : ℝ × ℂ =>
      turned G (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2) := funext fun q => hT 0 q
  -- the push-offs miss the axis
  have hne : ∀ z : ℂ, z ≠ 0 → ‖z‖ < R → ∀ s t, turned G (s, 0) ≠ turned G (t, z) := by
    intro z hz hzR s t h
    obtain ⟨w, rfl⟩ : ∃ w, OpenPartialHomeomorph.univBall (0 : ℂ) R w = z := by
      have h1 : z ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) R).target := by
        rw [OpenPartialHomeomorph.univBall_target _ hR]
        simpa using hzR
      exact ⟨_, (OpenPartialHomeomorph.univBall (0 : ℂ) R).right_inv h1⟩
    have h0 : T 0 (s, 0) = T 0 (t, w) := by
      rw [hfun]
      simpa [OpenPartialHomeomorph.univBall_apply_zero] using h
    exact hz (by rw [← (T.injective h0).2.1, OpenPartialHomeomorph.univBall_apply_zero])
  have hcont : ∀ z : ℂ, ContDiff ℝ ∞ fun s : ℝ => turned G (s, z) := fun z =>
    hΦ.comp (contDiff_id.prodMk contDiff_const)
  have hp : ∀ z : ℂ, Periodic (fun s : ℝ => turned G (s, z)) (2 * π) := fun z s => hper s z
  -- they all have one linking number with the axis
  have hlt : ∀ ε : ℝ, 0 < ε → ε < R → (ε : ℂ) ≠ 0 ∧ ‖(ε : ℂ)‖ < R := fun ε h0 h1 =>
    ⟨by exact_mod_cast h0.ne', by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]⟩
  have hconst : ∀ ε ε' : ℝ, 0 < ε → ε < R → 0 < ε' → ε' < R →
      Knot.linkingIntegral (fun s => turned G (s, 0)) (fun s => turned G (s, (ε : ℂ))) =
        Knot.linkingIntegral (fun s => turned G (s, 0)) (fun s => turned G (s, (ε' : ℂ))) := by
    intro ε ε' h0 h1 h0' h1'
    let r : ℝ → ℝ := fun u => (1 - Real.smoothTransition u) * ε + Real.smoothTransition u * ε'
    have hr : ContDiff ℝ ∞ r := ((contDiff_const.sub Real.smoothTransition.contDiff).mul
      contDiff_const).add (Real.smoothTransition.contDiff.mul contDiff_const)
    have hrR : ∀ u, 0 < r u ∧ r u < R := fun u => by
      have := Real.smoothTransition.nonneg u
      have := Real.smoothTransition.le_one u
      constructor
      · rcases eq_or_ne (Real.smoothTransition u) 0 with h | h
        · simp [r, h, h0]
        · have : 0 < Real.smoothTransition u := lt_of_le_of_ne ‹_› h.symm
          have := mul_pos this h0'
          have := mul_nonneg (sub_nonneg.2 ‹Real.smoothTransition u ≤ 1›) h0.le
          simp only [r]
          linarith
      · have h2 : (1 - Real.smoothTransition u) * ε ≤ (1 - Real.smoothTransition u) * max ε ε' :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
        have h3 : Real.smoothTransition u * ε' ≤ Real.smoothTransition u * max ε ε' :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
        have h4 := max_lt h1 h1'
        simp only [r]
        linarith
    have key := Knot.linkingIntegral_eq_of_contDiff_family
      (g₁ := fun _ s => turned G (s, 0)) (g₂ := fun u s => turned G (s, (r u : ℂ)))
      ((hΦ.comp (contDiff_snd.prodMk contDiff_const)).of_le (by norm_cast))
      ((hΦ.comp (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp
        (hr.comp contDiff_fst)))).of_le (by norm_cast))
      (fun _ => hp 0) (fun u => hp _) (fun u => hne _ (hlt _ (hrR u).1 (hrR u).2).1
        (hlt _ (hrR u).1 (hrR u).2).2) 0 1
    simpa [r] using key
  have h2 : (1 : ℝ) < √2 := Real.one_lt_sqrt_two
  have hr : OpenPartialHomeomorph.univBall (0 : ℂ) R 1 = ((R * (√2)⁻¹ : ℝ) : ℂ) := by
    rw [Kirby.univBall_zero_apply hR]
    norm_num
  have hr0 : 0 < R * (√2)⁻¹ := by positivity
  have hr1 : R * (√2)⁻¹ < R := mul_lt_of_lt_one_right hR (inv_lt_one_of_one_lt₀ h2)
  obtain ⟨k, hk⟩ := Knot.exists_int_linkingIntegral ((hcont 0).of_le (by norm_cast))
    ((hcont _).of_le (by norm_cast)) (hp 0) (hp ((R * (√2)⁻¹ : ℝ) : ℂ))
    (hne _ (hlt _ hr0 hr1).1 (hlt _ hr0 hr1).2)
  -- orientation
  have ho : T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) := by
    rw [T.preservesOrientation_toSphere_iff, hfun]
    have hd : ∀ v : ℝ × ℂ,
        fderiv ℝ (fun q : ℝ × ℂ =>
          turned G (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2)) (0, 0) v =
          fderiv ℝ (uncurry G) (0, 0) ((2 * π)⁻¹ * v.1, R • v.2) := by
      intro v
      have hin : HasFDerivAt
          (fun q : ℝ × ℂ => (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            ((R • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (0, 0) :=
        hasFDerivAt_fst.prodMk
          ((Knot.hasFDerivAt_univBall_zero hR).comp (0, 0) hasFDerivAt_snd)
      have hout : HasFDerivAt (turned G) (fderiv ℝ (turned G) (0, 0))
          ((0 : ℝ), OpenPartialHomeomorph.univBall (0 : ℂ) R (0 : ℂ)) := by
        rw [OpenPartialHomeomorph.univBall_apply_zero]
        exact ((hΦ.differentiable (by simp)) _).hasFDerivAt
      have h' : fderiv ℝ (fun q : ℝ × ℂ =>
          turned G (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2)) (0, 0) = _ :=
        (HasFDerivAt.comp (g := turned G)
          (f := fun q : ℝ × ℂ => (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2)) (0, 0)
          hout hin).fderiv
      rw [h']
      simpa using fderiv_turned hG.contDiff (0, 0) (v.1, R • v.2)
    have hpos := hG.triple_pos 0
    set D := fderiv ℝ (uncurry G) (0, 0)
    have e1 : D ((2 * π)⁻¹ * (1 : ℝ), R • (0 : ℂ)) = (2 * π)⁻¹ • D (1, 0) := by
      rw [← map_smul]; simp
    have e2 : D ((2 * π)⁻¹ * (0 : ℝ), R • (1 : ℂ)) = R • D (0, 1) := by
      rw [← map_smul]; simp
    have e3 : D ((2 * π)⁻¹ * (0 : ℝ), R • Complex.I) = R • D (0, Complex.I) := by
      rw [← map_smul]; simp
    rw [hd, hd, hd, e1, e2, e3]
    rw [Canon.GaussIntegral.triple_def] at hpos
    have h := mul_pos (mul_pos (inv_pos.2 two_pi_pos) (mul_pos hR hR)) hpos
    simp only [GaussLinking.det3, Knot.coords3_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  -- framing
  have hlink : (T.toSphere.corePair 0).sphereLinkingNumber 0 1 = k := by
    rw [show T.toSphere.corePair 0 = (T.corePair 0).toSphere from Knot.Link.ext fun j t => rfl,
      Knot.Link.sphereLinkingNumber_toSphere,
      Knot.Link.linkingNumber_of_ne _ (by decide : (0 : Fin 2) ≠ 1)]
    have e0 : T.corePair 0 0 = fun s => turned G (s, 0) :=
      funext fun t => Knot.Tube.corePair_zero T 0 t
    have e1 : T.corePair 0 1 = fun s => turned G (s, ((R * (√2)⁻¹ : ℝ) : ℂ)) := funext fun t => by
      rw [Knot.Tube.corePair_one]
      show T 0 (t, 1) = _
      rw [hfun]
      simp only [hr]
    rw [e0, e1, hk, mul_div_cancel_left₀ _ (by positivity : (4 * π : ℝ) ≠ 0), round_intCast]
  exact ⟨R, T, k, hR, fun θ w => hT 0 (θ, w), ho,
    (T.toSphere.abelianization_eq_meridian_zpow_iff_of_frameDet_pos 0
      ((Knot.Tube.preservesOrientation_sphere_iff T.toSphere).1 ho 0 (0, 0))
      (T.toSphere.parallelLoop 0) (T.toSphere.meridianLoop 0) (fun _ => rfl) (fun _ => rfl) k).2
      hlink, fun ε h0 h1 => (hconst ε _ h0 h1 hr0 hr1).trans hk⟩

/-- A pattern along the axis, with angles: `q` times around the solid torus while the disc
coordinate runs once through `w`, shrunk by `r`. -/
def pattern (q : ℕ) (w : ℝ → ℂ) (r s : ℝ) : ℝ × ℂ := (q * s, r • w ((2 * π)⁻¹ * s))

/-- The map of the plane onto a disc scales a vector that has been stretched in advance. -/
private theorem univBall_stretch {R e : ℝ} (hR : 0 < R) {v : ℂ} (he : e ^ 2 * ‖v‖ ^ 2 < 1) :
    OpenPartialHomeomorph.univBall (0 : ℂ) R ((e / √(1 + -e ^ 2 * ‖v‖ ^ 2)) • v) =
      (R * e) • v := by
  have h0 : 0 < 1 + -e ^ 2 * ‖v‖ ^ 2 := by linarith
  have hs : 0 < √(1 + -e ^ 2 * ‖v‖ ^ 2) := Real.sqrt_pos.2 h0
  have hsq := Real.sq_sqrt h0.le
  set s := √(1 + -e ^ 2 * ‖v‖ ^ 2)
  have h1 : 1 + ‖(e / s) • v‖ ^ 2 = s⁻¹ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    linarith
  rw [Kirby.univBall_zero_apply hR, h1, Real.sqrt_sq (inv_pos.2 hs).le, inv_inv,
    ← Complex.real_smul, smul_smul]
  congr 1
  field_simp

/-- Thin copies of a pattern are the images of the pattern in the tube, up to isotopy. -/
private theorem exists_link {hG : Canon.IsFrameMap G} {R : ℝ} (hR : 0 < R)
    {T : Knot.Tube (axis hG)}
    (hT : ∀ θ w, T 0 (θ, w) = turned G (θ, OpenPartialHomeomorph.univBall (0 : ℂ) R w))
    {q : ℕ} (hq : 0 < q) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hs : Canon.IsSeparatedPattern q w)
    {r : ℝ} (hr : 0 < r) (hr1 : ∀ t, ‖r • w t‖ < 1) :
    ContDiff ℝ ∞ (pattern q w r) ∧ ∃ D : Knot.Link (𝓡 3) E 1,
      (∀ i s, D i s = T 0 (pattern q w r s)) ∧ ∀ ε : ℝ, 0 < ε → ε ≤ R * r →
        ∃ C : Knot.Link (𝓡 3) E 1, Canon.IsPatternLink G q w ε C.toPeriodOne ∧ D.IsotopicB C := by
  have hpi : (2 * π) ≠ 0 := two_pi_pos.ne'
  have hP : ContDiff ℝ ∞ (pattern q w r) := (contDiff_const.mul contDiff_id).prodMk
    ((hw.comp (contDiff_const.mul contDiff_id)).const_smul r)
  have hall : ∀ s : ℝ, ∃ t, s = 2 * π * t := fun s => ⟨_, (mul_inv_cancel_left₀ hpi s).symm⟩
  have hval : ∀ t, pattern q w r (2 * π * t) = (2 * π * (q * t), r • w t) := fun t => by
    simp only [pattern, inv_mul_cancel_left₀ hpi]
    exact Prod.ext (by ring) rfl
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  -- the pattern is a knot in the solid torus
  obtain ⟨S, hS⟩ : ∃ S, Knot.IsSatelliteLink (Manifold.sphereOrientation 3) (axis hG).toSphere 0
      (fun _ : Fin 1 => 0) (fun _ => pattern q w r) S := by
    refine (Checks.exists_isSatelliteLink_iff (fun _ => hP) fun _ s => hr1 _).2
      ⟨fun _ => ⟨q, fun s => ?_⟩, fun _ s h => ?_,
        fun _ _ s t _ h₂ ⟨k, h₁⟩ => ⟨Subsingleton.elim _ _, ?_⟩⟩
    · obtain ⟨t, rfl⟩ := hall s
      rw [show 2 * π * t + 2 * π = 2 * π * (t + 1) by ring, hval, hval, hs.periodic]
      exact Prod.ext (by simp only [Prod.fst_add, Int.cast_natCast]; ring) (add_zero _).symm
    · have h1 := congrArg Prod.fst h
      have hd := (hP.differentiable (by simp) s).hasDerivAt
      have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s hd).unique
        (show HasDerivAt (fun s : ℝ => (q : ℝ) * s) (q : ℝ) s by
          simpa using (hasDerivAt_id s).const_mul (q : ℝ))
      exact hq0 (h2.symm.trans h1)
    · obtain ⟨s, rfl⟩ := hall s
      obtain ⟨t, rfl⟩ := hall t
      rw [hval, hval] at h₁ h₂
      have e : s = t + k / q := by
        field_simp
        exact mul_left_cancel₀ hpi (by simp only at h₁; linarith)
      obtain ⟨m, rfl⟩ := hs.apart t k (by rw [← e]; exact smul_right_injective ℂ hr.ne' h₂)
      exact ⟨m, by rw [e]; push_cast; field_simp; ring⟩
  obtain ⟨-, -, A, -, -, S', hS', -⟩ := hS
  obtain ⟨D, hD⟩ := A.exists_link_of_link (fun _ : Fin 1 => hP) hS' T
  refine ⟨hP, D, hD, fun ε h0 h1 => ?_⟩
  have hRr : 0 < R * r := mul_pos hR hr
  obtain ⟨C, hC, hDC⟩ := T.exists_shrink (fun _ => hP) (fun _ s => hr1 _) D hD
    (div_pos h0 hRr) ((div_le_one hRr).2 h1)
  refine ⟨C, ⟨Equiv.refl _, funext fun t => (hC 0 _).trans ?_⟩, hDC⟩
  have h2 : (ε / (R * r)) ^ 2 * ‖r • w t‖ ^ 2 < 1 := by
    have h3 : ε / (R * r) * ‖r • w t‖ < 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hRr).2 h1)).trans_lt (hr1 t)
    rw [← mul_pow]
    exact pow_lt_one₀ (by positivity) h3 two_ne_zero
  rw [hval, hT, univBall_stretch hR h2, turned, inv_mul_cancel_left₀ hpi, smul_smul]
  congr 2
  field_simp

/-- **Thin patterns are satellites.** For a frame map `G` let `k` be the linking number of the axis
with its push-offs `s ↦ G (s / 2π, ε)`. Let `w` be a smooth pattern followed `q` times along the
axis, and let `r > 0` be so small that `r • w` stays in the open unit disc. Then a knot `M` is the
model of the thin copies of `w` exactly when, in the 3-sphere, it is the satellite of the axis with
framing `k` by the pattern `s ↦ (q s, r • w (s / 2π))`. -/
theorem isPatternModel_iff (hG : Canon.IsFrameMap G) : ∃ k : ℤ,
    (∃ R > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < R → Knot.linkingIntegral (fun s => turned G (s, 0))
        (fun s => turned G (s, (ε : ℂ))) = 4 * π * k) ∧
      ∀ {q : ℕ}, 0 < q → ∀ {w : ℝ → ℂ}, ContDiff ℝ ∞ w → Canon.IsSeparatedPattern q w →
        ∀ {r : ℝ}, 0 < r → (∀ t, ‖r • w t‖ < 1) → ∀ M : Knot.Link (𝓡 3) E 1,
          (Canon.IsPatternModel G q w M.toPeriodOne ↔
            Knot.IsSatelliteLink (Manifold.sphereOrientation 3) (axis hG).toSphere (fun _ => k)
              (fun _ : Fin 1 => 0) (fun _ => pattern q w r) M.toSphere) := by
  obtain ⟨R, T, k, hR, hT, ho, hf, hk⟩ := exists_tube hG
  refine ⟨k, ⟨R, hR, hk⟩, fun {q} hq {w} hw hs {r} hr hr1 M => ?_⟩
  obtain ⟨hP, D, hD, hC⟩ := exists_link hR hT hq hw hs hr hr1
  have hfr : ∀ j, T.toSphere.HasFraming j k := fun j => by rwa [Subsingleton.elim j 0]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ R * r :=
    (eventually_mem_nhdsWithin).and
      ((eventually_le_nhds (mul_pos hR hr)).filter_mono nhdsWithin_le_nhds)
  constructor
  · intro h
    obtain ⟨ε, h1, h0, hε⟩ := (h.and hev).exists
    obtain ⟨C, hC', hDC⟩ := hC ε h0 hε
    have hM : M.IsotopicB D :=
      (hDC.trans (Knot.Link.isIsotopic_toPeriodOne_iff.1 (h1 _ hC'))).symm
    exact ⟨fun _ => hP, fun _ s => hr1 _, T.toSphere, hfr, ho, D.toSphere,
      fun i s => congrArg Knot.stereoInv (hD i s), hM.toSphere⟩
  · rintro ⟨-, -, A, hA, hoA, S, hS, hM⟩
    have h1 : M.IsotopicB D := Knot.Link.isotopic_toSphere_iff.1 (hM.trans
      (T.toSphere.isotopicB_of_families A (fun _ => 0) (fun _ => k) (fun _ => hfr _)
        (fun _ => hA _) ho hoA (fun _ => hP) hS fun i s => congrArg Knot.stereoInv (hD i s)))
    filter_upwards [hev] with ε ⟨h0, hε⟩ L ⟨e, he⟩
    obtain ⟨C, ⟨e', he'⟩, hDC⟩ := hC ε h0 hε
    have h2 : L.IsIsotopic C.toPeriodOne := Canon.Link.isIsotopic_of_curve_eq e e' fun i => by
      rw [Subsingleton.elim i 0, he, he']
    exact h2.trans (Knot.Link.isIsotopic_toPeriodOne_iff.2 (h1.trans hDC).symm)

end Published3.Links.PatternModel
