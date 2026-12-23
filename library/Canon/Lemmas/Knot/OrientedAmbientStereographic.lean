/-
Ambient isotopy of oriented knots in Euclidean 3-space and in the 3-sphere.
-/
import Canon.Knot.OrientedAmbient
import Canon.Knot.Stereographic
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Teichmuller.Penner.IsotopyEnds
import Canon.Lemmas.TopManifold.MovePoint
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Ambient isotopy of oriented knots in `ℝ³` and in the 3-sphere

An isotopy of `ℝ³` extends over the point at infinity.  Conversely, let an isotopy of the sphere
carry one knot that misses the pole to another.  It is followed by a motion that carries the image
of the pole back to the pole off the second knot, and then every stage is corrected by the left
multiplication by a unit quaternion that returns the pole to its place; the result fixes the pole
and descends to space.

## Main results

* `Knot.exists_isotopy_move_point_of_mem_preconnected`: a point of a preconnected open subset of
  the sphere is carried to any other by an isotopy that rests outside the subset.
* `Knot.orientedAmbientIsotopic_stereoInv_iff`: closed curves of `ℝ³` whose complement is
  connected are ambient isotopic as oriented knots exactly when their images in the sphere are.
-/

open Set Metric Topology Filter
open scoped unitInterval Quaternion

noncomputable section

namespace Knot

/-- An isotopy of `ℝ³` extends to one of the 3-sphere, and a stage that is the identity extends
to the identity. -/
theorem exists_sphereFamily_of_euclidean
    (h : I → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hh : Continuous fun p : I × EuclideanSpace ℝ (Fin 3) => h p.1 p.2) :
    ∃ H : I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous (fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => H p.1 p.2) ∧
        (∀ t x, H t (stereoInv x) = stereoInv (h t x)) ∧ ∀ t, H t spherePole = spherePole := by
  let H : I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun t => onePointHomeomorphSphere.symm.trans
      ((h t).onePointCongr.trans onePointHomeomorphSphere)
  have hH : ∀ t x, H t (stereoInv x) = stereoInv (h t x) := fun t x => by
    have e : onePointHomeomorphSphere.symm (stereoInv x) =
        ((x : EuclideanSpace ℝ (Fin 3)) : OnePoint (EuclideanSpace ℝ (Fin 3))) := by
      rw [Homeomorph.symm_apply_eq]; exact (onePointHomeomorphSphere_coe x).symm
    simp [H, e, onePointHomeomorphSphere_coe]
  have hP : ∀ t, H t spherePole = spherePole := fun t => by
    have e : onePointHomeomorphSphere.symm spherePole =
        (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin 3))) := by
      rw [Homeomorph.symm_apply_eq]; exact onePointHomeomorphSphere_infty.symm
    simp [H, e, onePointHomeomorphSphere_infty]
  refine ⟨H, continuous_iff_continuousAt.2 fun ⟨t, q⟩ => ?_, hH, hP⟩
  by_cases hq : q = spherePole
  · subst hq
    intro V hV
    replace hV : V ∈ 𝓝 spherePole := by simpa only [hP] using hV
    obtain ⟨O, hOV, hO, hPO⟩ := _root_.mem_nhds_iff.1 hV
    have hC : IsCompact (stereoInv ⁻¹' Oᶜ) :=
      isEmbedding_stereoInv.isInducing.isCompact_preimage' hO.isClosed_compl.isCompact
        fun y hy => by
          rw [range_stereoInv_eq_compl_pole]
          exact fun e : y = spherePole => hy (e ▸ hPO)
    have hD : IsCompact ((fun p : I × EuclideanSpace ℝ (Fin 3) => (h p.1).symm p.2) ''
        (univ ×ˢ (stereoInv ⁻¹' Oᶜ))) :=
      (isCompact_univ.prod hC).image (Teichmuller.continuous_symm_family h hh)
    have hW : (univ : Set I) ×ˢ (stereoInv '' _)ᶜ ∈ 𝓝 (t, spherePole) :=
      prod_mem_nhds univ_mem (((hD.image continuous_stereoInv).isClosed.isOpen_compl).mem_nhds
        fun ⟨z, _, hz⟩ => stereoInv_ne_spherePole z hz)
    refine mem_map.2 (mem_of_superset hW ?_)
    rintro ⟨s, x⟩ ⟨-, hx⟩
    refine hOV ?_
    by_cases hxP : x = spherePole
    · show H s x ∈ O
      rw [hxP, hP]; exact hPO
    · obtain ⟨z, rfl⟩ : x ∈ range stereoInv := by
        rw [range_stereoInv_eq_compl_pole]; exact hxP
      show H s (stereoInv z) ∈ O
      rw [hH]
      by_contra hc
      exact hx ⟨z, ⟨(s, h s z), ⟨mem_univ _, hc⟩, (h s).symm_apply_apply z⟩, rfl⟩
  · obtain ⟨x, rfl⟩ : q ∈ range stereoInv := by
      rw [range_stereoInv_eq_compl_pole]; exact hq
    refine ((IsOpenEmbedding.id.prodMap isOpenEmbedding_stereoInv).continuousAt_iff
      (x := (t, x))).1 ?_
    refine ((continuous_stereoInv.comp hh).continuousAt).congr (Eventually.of_forall fun p => ?_)
    exact (hH p.1 p.2).symm

/-- An isotopy of the 3-sphere that fixes the pole is an isotopy of `ℝ³`. -/
theorem exists_euclideanFamily_of_sphere
    (H : I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hH : Continuous fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => H p.1 p.2)
    (hP : ∀ t, H t spherePole = spherePole) :
    ∃ h : I → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      Continuous (fun p : I × EuclideanSpace ℝ (Fin 3) => h p.1 p.2) ∧
        ∀ t x, H t (stereoInv x) = stereoInv (h t x) := by
  have hproj : ContinuousOn
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => stereoProj (y : EuclideanSpace ℝ (Fin 4)))
      {spherePole}ᶜ :=
    contDiffOn_stereoProj.continuousOn.comp continuous_subtype_val.continuousOn
      fun y hy => apply_three_ne_one_of_ne_spherePole hy
  have hne : ∀ t x, H t (stereoInv x) ≠ spherePole := fun t x e =>
    stereoInv_ne_spherePole x ((H t).injective (e.trans (hP t).symm))
  have hne' : ∀ t x, (H t).symm (stereoInv x) ≠ spherePole := fun t x e =>
    stereoInv_ne_spherePole x
      (((H t).apply_symm_apply _).symm.trans ((congrArg (H t) e).trans (hP t)))
  have hinv : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ≠ spherePole →
      stereoInv (stereoProj (y : EuclideanSpace ℝ (Fin 4))) = y := fun y hy =>
    stereoInv_stereoProj_of_ne_spherePole hy
  refine ⟨fun t => ⟨⟨fun x => stereoProj (H t (stereoInv x) : EuclideanSpace ℝ (Fin 4)),
    fun x => stereoProj ((H t).symm (stereoInv x) : EuclideanSpace ℝ (Fin 4)),
    fun x => ?_, fun x => ?_⟩,
    hproj.comp_continuous ((H t).continuous.comp continuous_stereoInv) (hne t),
    hproj.comp_continuous ((H t).symm.continuous.comp continuous_stereoInv) (hne' t)⟩,
    hproj.comp_continuous (hH.comp (continuous_id.prodMap continuous_stereoInv))
      fun p => hne p.1 p.2, fun t x => (hinv _ (hne t x)).symm⟩
  · simp [hinv _ (hne t x), stereoProj_stereoInv]
  · simp [hinv _ (hne' t x), stereoProj_stereoInv]

/-- A continuous family of unit quaternions gives, by multiplication on the left, a continuous
family of homeomorphisms of the 3-sphere. -/
theorem exists_family_quaternion_mul (u : I → ℍ[ℝ]) (hu : Continuous u) (hn : ∀ t, ‖u t‖ = 1) :
    ∃ R : I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous (fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => R p.1 p.2) ∧
        ∀ t x, (R t x : EuclideanSpace ℝ (Fin 4)) = Quaternion.linearIsometryEquivTuple
          (u t * Quaternion.linearIsometryEquivTuple.symm (x : EuclideanSpace ℝ (Fin 4))) := by
  have hu0 : ∀ t, u t ≠ 0 := fun t => norm_ne_zero_iff.1 (by rw [hn t]; exact one_ne_zero)
  let act : ℍ[ℝ] → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun v x =>
    Quaternion.linearIsometryEquivTuple (v * Quaternion.linearIsometryEquivTuple.symm x)
  have hmem : ∀ v : ℍ[ℝ], ‖v‖ = 1 → ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      act v x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v hv x => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_mul, hv,
      LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere, mul_one]
  have hact : ∀ v w : ℍ[ℝ], v * w = 1 → ∀ x, act v (act w x) = x := fun v w e x => by
    simp only [act]
    rw [LinearIsometryEquiv.symm_apply_apply, ← mul_assoc, e, one_mul,
      LinearIsometryEquiv.apply_symm_apply]
  have hc : Continuous fun p : ℍ[ℝ] × EuclideanSpace ℝ (Fin 4) => act p.1 p.2 :=
    Quaternion.linearIsometryEquivTuple.continuous.comp
      (continuous_fst.mul (Quaternion.linearIsometryEquivTuple.symm.continuous.comp continuous_snd))
  have hn' : ∀ t, ‖(u t)⁻¹‖ = 1 := fun t => by rw [norm_inv, hn t, inv_one]
  have hslice : ∀ v, Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      act v x := fun v => hc.comp (continuous_const.prodMk continuous_subtype_val)
  refine ⟨fun t => ⟨⟨fun x => ⟨act (u t) x, hmem _ (hn t) x⟩,
    fun x => ⟨act (u t)⁻¹ x, hmem _ (hn' t) x⟩,
    fun x => Subtype.ext (hact _ _ (inv_mul_cancel₀ (hu0 t)) x),
    fun x => Subtype.ext (hact _ _ (mul_inv_cancel₀ (hu0 t)) x)⟩,
    (hslice _).subtype_mk _, (hslice _).subtype_mk _⟩, ?_, fun t x => rfl⟩
  exact (hc.comp ((hu.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- For a loop at the pole, a family of homeomorphisms of the sphere returns the loop to the pole
and is the identity at both ends. -/
theorem exists_family_return_to_pole (c : I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hc : Continuous c) (hc0 : c 0 = spherePole) (hc1 : c 1 = spherePole) :
    ∃ R : I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous (fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => R p.1 p.2) ∧
        (∀ t, R t (c t) = spherePole) ∧ (∀ x, R 0 x = x) ∧ ∀ x, R 1 x = x := by
  let q : I → ℍ[ℝ] := fun t =>
    Quaternion.linearIsometryEquivTuple.symm (c t : EuclideanSpace ℝ (Fin 4))
  have hq : ∀ t, ‖q t‖ = 1 := fun t =>
    (LinearIsometryEquiv.norm_map _ _).trans (norm_eq_of_mem_sphere (c t))
  have hq0 : ∀ t, q t ≠ 0 := fun t => norm_ne_zero_iff.1 (by rw [hq t]; exact one_ne_zero)
  have hqc : Continuous q :=
    Quaternion.linearIsometryEquivTuple.symm.continuous.comp (continuous_subtype_val.comp hc)
  let p : ℍ[ℝ] := Quaternion.linearIsometryEquivTuple.symm
    (spherePole : EuclideanSpace ℝ (Fin 4))
  obtain ⟨R, hR, hRx⟩ := exists_family_quaternion_mul (fun t => p * (q t)⁻¹)
    (continuous_const.mul (hqc.inv₀ hq0)) fun t => by
      rw [norm_mul, norm_inv, hq t, inv_one, mul_one]
      exact (LinearIsometryEquiv.norm_map _ _).trans (norm_eq_of_mem_sphere spherePole)
  have hend : ∀ t, c t = spherePole → ∀ x, R t x = x := fun t e x => by
    have e' : p * (q t)⁻¹ = 1 := by
      rw [show p = q t from by simp only [q, p, e]]
      exact mul_inv_cancel₀ (hq0 t)
    refine Subtype.ext ((hRx t x).trans ?_)
    rw [e', one_mul, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨R, hR, fun t => Subtype.ext ((hRx t (c t)).trans ?_), hend 0 hc0, hend 1 hc1⟩
  show Quaternion.linearIsometryEquivTuple (p * (q t)⁻¹ * q t) = _
  rw [mul_assoc, inv_mul_cancel₀ (hq0 t), mul_one]
  exact LinearIsometryEquiv.apply_symm_apply _ _

/-- A point of a preconnected open subset of the 3-sphere is carried to any other point of it by
an isotopy of the sphere that rests outside the subset. -/
theorem exists_isotopy_move_point_of_mem_preconnected
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U) (hUc : IsPreconnected U)
    {a b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ h : I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous (fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => h p.1 p.2) ∧
        (∀ x, h 0 x = x) ∧ h 1 a = b ∧ ∀ t, ∀ x ∉ U, h t x = x := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  refine hUc.induction₂ (fun a b => ∃ h : I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous (fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => h p.1 p.2) ∧
        (∀ x, h 0 x = x) ∧ h 1 a = b ∧ ∀ t, ∀ x ∉ U, h t x = x) (fun p hp => ?_) ?_ ?_ ha hb
  · -- a short straight motion inside a chart
    let ψ := chartAt (EuclideanSpace ℝ (Fin 3)) p
    have hps : p ∈ ψ.source := mem_chart_source _ p
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
      (ψ.open_target.mem_nhds (ψ.map_source hps))
      ((ψ.continuousAt_symm (ψ.map_source hps)).preimage_mem_nhds
        (by rw [ψ.left_inv hps]; exact hU.mem_nhds hp)))
    refine mem_nhdsWithin_of_mem_nhds (mem_of_superset (inter_mem
      (ψ.open_source.mem_nhds hps) ((ψ.continuousAt hps).preimage_mem_nhds
        (ball_mem_nhds (ψ p) (half_pos hr)))) fun q ⟨hqs, hq⟩ => ?_)
    set c := ψ p
    set w := ψ q - c
    have hw : ‖w‖ < r / 2 := mem_ball_iff_norm.1 hq
    let G : I → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s z =>
      z + ((s : ℝ) * max 0 (1 - ‖z - c‖ / r)) • w
    have hbij : ∀ s, Function.Bijective (G s) := fun s => by
      refine TopManifold.bijective_add_of_lipschitzWith (K := 1 / 2) (by norm_num)
        (LipschitzWith.of_dist_le_mul fun x y => ?_)
      rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_nonneg s.2.1]
      have h1 : |max 0 (1 - ‖x - c‖ / r) - max 0 (1 - ‖y - c‖ / r)| ≤ ‖x - y‖ / r := by
        rw [max_comm 0, max_comm 0]
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        rw [show 1 - ‖x - c‖ / r - (1 - ‖y - c‖ / r) = (‖y - c‖ - ‖x - c‖) / r by ring, abs_div,
          abs_of_pos hr]
        refine div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans_eq ?_) hr.le
        rw [sub_sub_sub_cancel_right, norm_sub_rev]
      calc (s : ℝ) * |max 0 (1 - ‖x - c‖ / r) - max 0 (1 - ‖y - c‖ / r)| * ‖w‖
          ≤ 1 * (‖x - y‖ / r) * (r / 2) :=
            mul_le_mul (mul_le_mul s.2.2 h1 (abs_nonneg _) zero_le_one) hw.le (norm_nonneg _)
              (by positivity)
        _ = (1 / 2 : NNReal) * ‖x - y‖ := by push_cast; field_simp
    have hout : ∀ s, ∀ z ∉ closedBall c r, G s z = z := fun s z hz => by
      rw [mem_closedBall, dist_eq_norm, not_le, ← one_lt_div hr] at hz
      simp [G, max_eq_left (sub_nonpos.2 hz.le)]
    have hin : ∀ s, ∀ z ∈ closedBall c r, G s z ∈ closedBall c r := fun s z hz => by
      by_contra hc
      exact hc (by rwa [(hbij s).1 (hout s _ hc)])
    have hC : closedBall c r ⊆ ψ.target := fun z hz => (hball hz).1
    classical
    let act : I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun s x =>
      if x ∈ ψ.source then ψ.symm (G s (ψ x)) else x
    have hG : Continuous fun z : I × EuclideanSpace ℝ (Fin 3) => G z.1 z.2 := by
      show Continuous fun z : I × EuclideanSpace ℝ (Fin 3) =>
        z.2 + ((z.1 : ℝ) * max 0 (1 - ‖z.2 - c‖ / r)) • w
      fun_prop
    have hact : Continuous fun z : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => act z.1 z.2 :=
      ψ.continuous_extend_id (isCompact_closedBall c r) hC hG hout hin
    have hmaps : ∀ s z, z ∈ ψ.target → G s z ∈ ψ.target := fun s z hz => by
      by_cases h : z ∈ closedBall c r
      exacts [hC (hin s z h), (hout s z h).symm ▸ hz]
    have hsrc : ∀ s x, act s x ∈ ψ.source ↔ x ∈ ψ.source := fun s x => by
      by_cases hx : x ∈ ψ.source
      · simp [act, hx, ψ.map_target (hmaps s _ (ψ.map_source hx))]
      · simp [act, hx]
    have hb' : ∀ s, Function.Bijective (act s) := fun s => by
      refine ⟨fun x y hxy => ?_, fun y => ?_⟩
      · by_cases hx : x ∈ ψ.source
        · have hy : y ∈ ψ.source := (hsrc s y).1 (hxy ▸ (hsrc s x).2 hx)
          simp only [act, if_pos hx, if_pos hy] at hxy
          exact ψ.injOn hx hy ((hbij s).1 (ψ.symm.injOn (hmaps s _ (ψ.map_source hx))
            (hmaps s _ (ψ.map_source hy)) hxy))
        · have hy : y ∉ ψ.source := fun hy => hx ((hsrc s x).1 (hxy ▸ (hsrc s y).2 hy))
          simpa [act, hx, hy] using hxy
      · by_cases hy : y ∈ ψ.source
        · obtain ⟨z, hz⟩ := (hbij s).2 (ψ y)
          have hzt : z ∈ ψ.target := by
            by_cases h : z ∈ closedBall c r
            exacts [hC h, hout s z h ▸ hz ▸ ψ.map_source hy]
          exact ⟨ψ.symm z, by simp [act, ψ.map_target hzt, ψ.right_inv hzt, hz, ψ.left_inv hy]⟩
        · exact ⟨y, by simp [act, hy]⟩
    refine ⟨fun s => (hact.comp (Continuous.prodMk_right s)).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (act s) (hb' s)), hact, fun x => ?_, ?_, fun s x hx => ?_⟩
    · show act 0 x = x
      by_cases hx : x ∈ ψ.source <;> simp [act, G, hx, ψ.left_inv]
    · show act 1 p = q
      simp [act, hps, G, w, c, ψ.left_inv hqs]
    · show act s x = x
      by_cases hxs : x ∈ ψ.source
      · have h : ψ x ∉ closedBall c r := fun h => hx (ψ.left_inv hxs ▸ (hball h).2)
        simp [act, hxs, hout s _ h, ψ.left_inv hxs]
      · simp [act, hxs]
  · rintro x y z - - - ⟨f, hf, hf0, hfa, hfU⟩ ⟨g, hg, hg0, hgb, hgU⟩
    refine ⟨fun t => (f t).trans (g t), hg.comp (continuous_fst.prodMk hf), fun v => ?_, ?_,
      fun t v hv => ?_⟩
    · simp [hf0, hg0]
    · simp [hfa, hgb]
    · simp [hfU t v hv, hgU t v hv]
  · rintro x y - - ⟨f, hf, hf0, hfa, hfU⟩
    refine ⟨fun t => (f 1).symm.trans (f (unitInterval.symm t)),
      hf.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((f 1).symm.continuous.comp continuous_snd)), fun v => ?_, ?_, fun t v hv => ?_⟩
    · simp
    · simp [hf0, ← hfa]
    · have e : (f 1).symm v = v := by rw [Homeomorph.symm_apply_eq]; exact (hfU 1 v hv).symm
      simp [e, hfU _ v hv]

/-- Two closed curves of `ℝ³`, the second with connected complement in the sphere, are ambient
isotopic as oriented knots in `ℝ³` exactly when their images in the 3-sphere are. -/
theorem orientedAmbientIsotopic_stereoInv_iff {γ γ' : Circle → EuclideanSpace ℝ (Fin 3)}
    (hγ' : Continuous γ') (hconn : IsPreconnected (range (stereoInv ∘ γ'))ᶜ) :
    OrientedAmbientIsotopic (stereoInv ∘ γ) (stereoInv ∘ γ') ↔
      OrientedAmbientIsotopic γ γ' := by
  constructor
  · rintro ⟨g, θ, ⟨F⟩, hθ, hg⟩
    have hFs : ∀ t, IsHomeomorph fun x => F (t, x) := fun t => F.prop' t
    have hA : IsClosed (range (stereoInv ∘ γ')) :=
      (isCompact_range (continuous_stereoInv.comp hγ')).isClosed
    have hv : g spherePole ∉ range (stereoInv ∘ γ') := by
      rintro ⟨z, hz⟩
      exact stereoInv_ne_spherePole (γ (θ.symm z)) (g.injective
        ((hg (θ.symm z)).trans (by rw [θ.apply_symm_apply]; exact hz)))
    obtain ⟨m, hm, hm0, hm1, hmU⟩ := exists_isotopy_move_point_of_mem_preconnected hA.isOpen_compl
      hconn hv (show spherePole ∈ _ from fun ⟨z, hz⟩ => stereoInv_ne_spherePole _ hz)
    let f : I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      fun t => ((hFs t).homeomorph _).trans (m t)
    have hf : Continuous fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => f p.1 p.2 :=
      hm.comp (continuous_fst.prodMk F.continuous)
    have hf0 : ∀ x, f 0 x = x := fun x => by
      show m 0 (F (0, x)) = x
      rw [hm0]; exact F.apply_zero x
    have hf1 : ∀ x, f 1 x = m 1 (g x) := fun x => congrArg (m 1) (F.apply_one x)
    obtain ⟨R, hR, hRc, hR0, hR1⟩ := exists_family_return_to_pole (fun t => f t spherePole)
      (hf.comp (continuous_id.prodMk continuous_const)) (hf0 _) ((hf1 _).trans hm1)
    obtain ⟨h, hh, hH⟩ := exists_euclideanFamily_of_sphere (fun t => (f t).trans (R t))
      (hR.comp (continuous_fst.prodMk hf)) hRc
    refine ⟨h 1, θ, ⟨⟨⟨⟨fun p => h p.1 p.2, hh⟩, fun x => ?_, fun x => rfl⟩,
      fun t => (h t).isHomeomorph⟩⟩, hθ, fun z => stereoInv_injective ?_⟩
    · refine stereoInv_injective ((hH 0 x).symm.trans ?_)
      show R 0 (f 0 _) = _
      rw [hR0, hf0]; rfl
    · refine (hH 1 _).symm.trans ?_
      show R 1 (f 1 _) = _
      rw [hR1, hf1, show g (stereoInv (γ z)) = stereoInv (γ' (θ z)) from hg z]
      exact hmU 1 _ fun hc => hc ⟨θ z, rfl⟩
  · rintro ⟨g, θ, ⟨F⟩, hθ, hg⟩
    have hFs : ∀ t, IsHomeomorph fun x => F (t, x) := fun t => F.prop' t
    obtain ⟨H, hH, hHx, hHP⟩ := exists_sphereFamily_of_euclidean
      (fun t => (hFs t).homeomorph _) F.continuous
    refine ⟨H 1, θ, ⟨⟨⟨⟨fun p => H p.1 p.2, hH⟩, fun x => ?_, fun x => rfl⟩,
      fun t => (H t).isHomeomorph⟩⟩, hθ, fun z => ?_⟩
    · show H 0 x = x
      by_cases hx : x = spherePole
      · rw [hx, hHP]
      · obtain ⟨y, rfl⟩ : x ∈ range stereoInv := by
          rw [range_stereoInv_eq_compl_pole]; exact hx
        rw [hHx]
        exact congrArg stereoInv (F.apply_zero y)
    · show H 1 (stereoInv (γ z)) = stereoInv (γ' (θ z))
      rw [hHx]
      exact congrArg stereoInv ((F.apply_one _).trans (hg z))

end Knot
