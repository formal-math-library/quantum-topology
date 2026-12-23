/-
Smooth knots, unknots and cable patterns as subsets.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Bridge.Proofs.SmoothKnot
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Other.Proofs.Knot.Sphere.Cable
import Canon.Other.Proofs.Knot.Sphere.Satellite
import Canon.Published3.Knot.SatelliteConstruction
import Canon.Published3.Knot.SmoothKnot
import Canon.Published3.Knot.Unknotted

/-!
# Knots of the 3-sphere as subsets

The proofs treat knots of the 3-sphere as subsets of the unit sphere of `ℝ⁴`.

## Main results

* `Published3.Links.SphereSubsets.isSmoothKnot_iff`: smooth knots.
* `Published3.Links.SphereSubsets.isUnknotInSphere_iff`: unknots.
* `Published3.Links.SphereSubsets.cablePattern_eq`: the patterns of the cables.
* `Published3.Links.SphereSubsets.isTubeImageOf_iff_exists`: the satellite construction.
* `Published3.Links.SphereSubsets.isTubeImageOf_iff`: the same for patterns in the open solid torus.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Published3.Links.SphereSubsets

/-- **Smooth knots.** A subset of the 3-sphere is the image of a smooth regular simple closed curve
of `ℝ⁴` exactly when it is the image of a smooth embedding of the circle in the sphere. -/
theorem isSmoothKnot_iff {K : Set Canon.SphereThree} :
    Canon.IsSmoothKnot K ↔ IsSmoothKnot (𝓡 3) K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨?_, fun ⟨k, hk⟩ => hk ▸ k.isSmoothKnot_carrier⟩
  rintro ⟨γ, hγ, hper, hd, hinj, hK⟩
  have hS : ∀ t, γ t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t => by
    obtain ⟨x, -, hx⟩ := hK.symm ▸ mem_range_self t
    exact hx ▸ x.2
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hδ : ContDiff ℝ ∞ fun t => γ ((2 * Real.pi)⁻¹ * t) :=
    hγ.comp (contDiff_const.mul contDiff_id)
  let δ : ℝ → Canon.SphereThree := fun t => ⟨γ ((2 * Real.pi)⁻¹ * t), hS _⟩
  have hδ' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ δ := hδ.contMDiff.codRestrict_sphere fun _ => hS _
  refine ⟨⟨fun _ => δ, fun _ => hδ', fun _ t => Subtype.ext ?_, fun _ t h => ?_,
    fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩⟩, ?_⟩
  · change γ ((2 * Real.pi)⁻¹ * (t + 2 * Real.pi)) = γ ((2 * Real.pi)⁻¹ * t)
    rw [mul_add, inv_mul_cancel₀ hπ, hper]
  · have hc := mfderiv_comp t
      ((contMDiff_coe_sphere (m := ∞) (n := 3) (δ t)).mdifferentiableAt (by simp))
      ((hδ' t).mdifferentiableAt (by simp))
    rw [h, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at hc
    refine hd ((2 * Real.pi)⁻¹ * t) ?_
    have h1 : deriv (fun t => γ ((2 * Real.pi)⁻¹ * t)) t = 0 := by
      rw [← fderiv_apply_one_eq_deriv]
      exact DFunLike.congr_fun hc 1
    rw [deriv_comp_mul_left] at h1
    exact (smul_eq_zero.1 h1).resolve_left (inv_ne_zero hπ)
  · obtain ⟨k, hk⟩ := hinj _ _ (congrArg Subtype.val h)
    refine ⟨-k, ?_⟩
    have := congrArg (2 * Real.pi * ·) hk
    simp only [mul_add, mul_inv_cancel_left₀ hπ] at this
    push_cast
    linarith
  · refine Subtype.val_injective.image_injective (Eq.trans ?_ hK.symm)
    ext x
    simp only [Knot.Link.carrier, mem_image, mem_iUnion, mem_range]
    constructor
    · rintro ⟨_, ⟨_, t, rfl⟩, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨0, 2 * Real.pi * t, rfl⟩, by
        change γ ((2 * Real.pi)⁻¹ * (2 * Real.pi * t)) = _
        rw [inv_mul_cancel_left₀ hπ]⟩

/-- **Unknots.** The unknots of the 3-sphere, as subsets, are the same. -/
theorem isUnknotInSphere_iff {K : Set Canon.SphereThree} :
    Canon.IsUnknotInSphere K ↔ IsUnknotted K :=
  Knot.isUnknotInSphere_iff.trans ⟨Knot.AmbientIsotopic.symm, Knot.AmbientIsotopic.symm⟩

/-- **Cable patterns.** The patterns of the cables are the same curves of the solid torus. -/
theorem cablePattern_eq (p q : ℤ) : Canon.cablePattern p q = cablePattern p q := by
  have key : ∀ z : Circle,
      ((Canon.halfwayMap (Canon.torusCurve p q z)).2 : ℂ) = (z : ℂ) ^ p / 2 := fun z => by
    change midpoint ℝ (0 : ℂ) ((z ^ p : Circle) : ℂ) = _
    rw [midpoint_eq_smul_add, zero_add, Circle.coe_zpow, Complex.real_smul, invOf_eq_inv,
      Complex.ofReal_inv, Complex.ofReal_ofNat, inv_mul_eq_div]
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl, key z⟩
  · rintro ⟨z, h1, h2⟩
    exact ⟨_, ⟨z, rfl⟩, Prod.ext h1.symm (Subtype.ext ((key z).trans h2.symm))⟩

/-- **The satellite construction.** The tubes of the proofs are the official tubes that extend
beyond their boundary torus. -/
theorem isTubeImageOf_iff_exists {P : Set Canon.SolidTorus} {C K : Set Canon.SphereThree} :
    Canon.IsTubeImageOf P C K ↔ ∃ e : Canon.SolidTorus → Canon.SphereThree, Knot.IsTube C e ∧
      (∃ f : Circle × ℂ → Canon.SphereThree, IsOpenEmbedding f ∧
        ∀ p : Canon.SolidTorus, e p = f (p.1, p.2)) ∧ e '' P = K := by
  constructor
  · rintro ⟨τ, hτ, rfl, hK⟩
    exact ⟨τ, Knot.isTube_of_isTube hτ, hτ, hK⟩
  · rintro ⟨e, he, hf, hK⟩
    exact ⟨e, hf, (Knot.tubeCore_eq_image e).trans he.2.1, hK⟩

/-- The factor by which the points at distance `s` from the origin are moved towards it: it is one
for `s ≤ r`, and brings the whole plane into the open unit disc. -/
def pullFactor (r s : ℝ) : ℝ :=
  (r + (1 - r) * (max (s - r) 0 / (1 + max (s - r) 0))) / max s r

/-- The factor depends continuously on the distance. -/
theorem continuous_pullFactor {r : ℝ} (hr : 0 < r) : Continuous (pullFactor r) := by
  have h1 : ∀ s : ℝ, 1 + max (s - r) 0 ≠ 0 := fun s => by positivity
  have h2 : ∀ s : ℝ, max s r ≠ 0 := fun s => (lt_max_of_lt_right hr).ne'
  unfold pullFactor
  fun_prop (disch := first | exact h1 _ | exact h2 _)

/-- Points at distance at most `r` stay where they are. -/
theorem pullFactor_of_le {r s : ℝ} (hr : 0 < r) (h : s ≤ r) : pullFactor r s = 1 := by
  rw [pullFactor, max_eq_right (sub_nonpos.2 h), max_eq_right h]
  simp [hr.ne']

/-- The new distance, for the points at distance at least `r`. -/
theorem pullFactor_mul_of_ge {r s : ℝ} (hr : 0 < r) (h : r ≤ s) :
    pullFactor r s * s = r + (1 - r) * ((s - r) / (1 + (s - r))) := by
  rw [pullFactor, max_eq_left (sub_nonneg.2 h), max_eq_left h,
    div_mul_cancel₀ _ (hr.trans_le h).ne']

/-- The points of the plane come into the open unit disc. -/
theorem pullFactor_mul_lt {r s : ℝ} (hr : 0 < r) (hr1 : r < 1) : pullFactor r s * s < 1 := by
  rcases le_total s r with h | h
  · rw [pullFactor_of_le hr h, one_mul]
    exact h.trans_lt hr1
  · rw [pullFactor_mul_of_ge hr h]
    have h1 : (s - r) / (1 + (s - r)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    nlinarith

/-- Points at different distances stay at different distances. -/
theorem strictMono_pullFactor_mul {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    StrictMono fun s => pullFactor r s * s := by
  intro s t hst
  change pullFactor r s * s < pullFactor r t * t
  rcases le_total t r with ht | ht
  · rwa [pullFactor_of_le hr ht, pullFactor_of_le hr (hst.le.trans ht), one_mul, one_mul]
  · rw [pullFactor_mul_of_ge hr ht]
    rcases le_total s r with hs | hs
    · rw [pullFactor_of_le hr hs, one_mul]
      rcases hs.lt_or_eq with hs | rfl
      · have : 0 ≤ (t - r) / (1 + (t - r)) := div_nonneg (by linarith) (by linarith)
        nlinarith
      · have : 0 < (t - s) / (1 + (t - s)) := div_pos (by linarith) (by linarith)
        nlinarith
    · rw [pullFactor_mul_of_ge hr hs]
      have : (s - r) / (1 + (s - r)) < (t - r) / (1 + (t - r)) := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      nlinarith

/-- **The satellite construction.** For a compact pattern in the open solid torus, the tubes that
extend beyond their boundary torus make the same satellites as all tubes. -/
theorem isTubeImageOf_iff {P : Set Canon.SolidTorus} (hP : IsCompact P)
    (hP' : P ⊆ Canon.SolidTorus.openPart) {C K : Set Canon.SphereThree} :
    Canon.IsTubeImageOf P C K ↔ IsSatelliteOf P C K := by
  refine ⟨fun h => ?_, fun ⟨e, he, hK⟩ => ?_⟩
  · obtain ⟨e, he, -, hK⟩ := isTubeImageOf_iff_exists.1 h
    exact ⟨e, he, hK⟩
  obtain ⟨r, hr, hr1, hPr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ p ∈ P, ‖(p.2 : ℂ)‖ ≤ r := by
    rcases P.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, fun _ h => h.elim⟩
    · obtain ⟨p, hp, hmax⟩ := hP.exists_isMaxOn hne
        (f := fun p : Canon.SolidTorus => ‖(p.2 : ℂ)‖) (by fun_prop)
      exact ⟨max ‖(p.2 : ℂ)‖ (1 / 2), by positivity, max_lt (hP' hp) (by norm_num),
        fun q hq => (hmax hq).trans (le_max_left _ _)⟩
  -- bring the whole of `S¹ × ℂ` into the solid torus, without moving the pattern
  have hnorm : ∀ w : ℂ, ‖pullFactor r ‖w‖ • w‖ = pullFactor r ‖w‖ * ‖w‖ := fun w => by
    have h0 : 0 ≤ pullFactor r ‖w‖ * ‖w‖ := by
      have h := (strictMono_pullFactor_mul hr hr1).monotone (norm_nonneg w)
      simpa using h
    rw [norm_smul, Real.norm_eq_abs, ← abs_norm w, ← abs_mul, abs_norm, abs_of_nonneg h0]
  let g : Circle × ℂ → Canon.SolidTorus := fun p => (p.1, ⟨pullFactor r ‖p.2‖ • p.2,
    mem_closedBall_zero_iff.2 ((hnorm p.2).trans_le (pullFactor_mul_lt hr hr1).le)⟩)
  have hg : Continuous g := continuous_fst.prodMk (Continuous.subtype_mk
    (((continuous_pullFactor hr).comp continuous_snd.norm).smul continuous_snd) _)
  have hgi : Function.Injective g := by
    rintro ⟨z, w⟩ ⟨z', w'⟩ h
    have h2 : pullFactor r ‖w‖ • w = pullFactor r ‖w'‖ • w' :=
      congrArg (fun p : Canon.SolidTorus => (p.2 : ℂ)) h
    have h3 : ‖w‖ = ‖w'‖ := (strictMono_pullFactor_mul hr hr1).injective (by
      have := congrArg norm h2
      rwa [hnorm, hnorm] at this)
    refine Prod.ext (congrArg (fun p : Canon.SolidTorus => p.1) h) ?_
    rcases eq_or_ne w 0 with rfl | hw
    · rw [norm_zero] at h3
      exact (norm_eq_zero.1 h3.symm).symm
    · refine smul_right_injective ℂ ?_ (h2.trans (by rw [h3]) : _ = pullFactor r ‖w‖ • w')
      intro h0
      have h4 := strictMono_pullFactor_mul hr hr1 (norm_pos_iff.2 hw)
      simp [h0] at h4
  have hid : ∀ p : Canon.SolidTorus, ‖(p.2 : ℂ)‖ ≤ r → g (p.1, p.2) = p := fun p hp =>
    Prod.ext rfl (Subtype.ext (by
      change pullFactor r ‖(p.2 : ℂ)‖ • (p.2 : ℂ) = p.2
      rw [pullFactor_of_le hr hp, one_smul]))
  have hopen : IsOpenMap (e ∘ g) :=
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 1) × ℂ)
      (F := EuclideanSpace ℝ (Fin 3)) (by simp [Complex.finrank_real_complex]) continuous_id
      Function.injective_id
      (fun p => ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (OpenPartialHomeomorph.refl ℂ),
        by simp⟩)
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩)
      (he.1.continuous.comp hg) (he.1.injective.comp hgi)
  refine ⟨fun p => e (g (p.1, p.2)), ⟨e ∘ g, .of_continuous_injective_isOpenMap
    (he.1.continuous.comp hg) (he.1.injective.comp hgi) hopen, fun _ => rfl⟩, ?_, ?_⟩
  · rw [Knot.tubeCore_eq_image, ← he.2.1]
    refine image_congr fun p (hp : (p.2 : ℂ) = 0) => ?_
    rw [hid p (by rw [hp, norm_zero]; exact hr.le)]
  · rw [← hK]
    exact image_congr fun p hp => by rw [hid p (hPr p hp)]

end Published3.Links.SphereSubsets
