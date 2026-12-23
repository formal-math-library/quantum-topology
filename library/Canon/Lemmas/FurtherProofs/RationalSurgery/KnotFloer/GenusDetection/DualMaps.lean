/-
Maps to the circle dual to disjoint circles on a Riemann surface, and their degrees along curves.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.ISO.BandCut
import Canon.Lemmas.FloerAnalysis.SURG.TriangleBands
import Canon.Lemmas.HeegaardFloer.ClassMaslov
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BDC.CrossingDegree
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleCrossing

/-!
# Dual maps of disjoint circles

Disjoint circles on a compact Riemann surface have maps to the circle which are `-1` on the one
circle only and change there as one goes from its right to its left.  The degree of such a map
along a curve crossing the circle transversally is the sum of the signs of the crossings, and
along the circles it is zero.  This is the intersection number of the circle with closed curves,
read without homology.

## Main results

* `HeegaardFloer.ClassMaslov.lineSign_swap`: the sign of a crossing changes with the order.
* `FloerAnalysis.GenusDetection.exists_dualMaps`: the maps and their degrees.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.RationalSurgery.HeegaardFloer.ClassMaslov

open _root_.HeegaardFloer.ClassMaslov

/-- The sign of a crossing is that of the area spanned by the two velocities. -/
theorem lineSign_eq (a b : ℂ) : lineSign a b = if 0 < (conj a * b).im then 1 else -1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [lineSign]
  · have h : (b / a).im = (conj a * b).im / Complex.normSq a := by
      simp [Complex.div_im, Complex.mul_im]
      ring
    simp only [lineSign, h, div_pos_iff_of_pos_right (Complex.normSq_pos.2 ha)]

/-- The sign of a transverse crossing changes with the order of the two lines. -/
theorem lineSign_swap {a b : ℂ} (h : (conj a * b).im ≠ 0) : lineSign b a = -lineSign a b := by
  have h' : (conj b * a).im = -(conj a * b).im := by
    simp [Complex.mul_im]
    ring
  rw [lineSign_eq, lineSign_eq, h']
  rcases lt_or_gt_of_ne h with h | h
  · rw [if_pos (by linarith), if_neg (by linarith), neg_neg]
  · rw [if_neg (by linarith), if_pos h]

end FurtherProofs.RationalSurgery.HeegaardFloer.ClassMaslov

namespace FurtherProofs.RationalSurgery.FloerAnalysis.GenusDetection

open _root_.FloerAnalysis
open _root_.HeegaardFloer HeegaardFloer.CurveFamily _root_.HeegaardFloer.ClassMaslov
  FurtherProofs.RationalSurgery.HeegaardFloer.ClassMaslov
open FloerAnalysis.Isotopy (IsBand bandDeriv bandRamp bandCut)

/-- Near the core the angle of the dual map of a band is a half turn further than the height. -/
theorem im_exp_bandRamp {y : ℝ} (h : |y| < 1 / 2) :
    (Circle.exp (2 * π * (bandRamp y - if 0 < y then 1 else 0)) : ℂ).im =
      -Real.sin (2 * π * y) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hr : bandRamp y = y + 1 / 2 := by
    rw [bandRamp, min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hr]
  split_ifs
  · rw [show 2 * π * (y + 1 / 2 - 1) = 2 * π * y - π by ring, Real.sin_sub_pi]
  · rw [show 2 * π * (y + 1 / 2 - 0) = 2 * π * y + π by ring, Real.sin_add_pi]

/-- The angle of the dual map of a band is a half turn exactly on the core. -/
theorem exp_bandRamp_eq_neg_one_iff (y : ℝ) :
    Circle.exp (2 * π * (bandRamp y - if 0 < y then 1 else 0)) = -1 ↔ y = 0 := by
  have hπ := Real.pi_pos
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_neg_one_iff.1 h
    have hm' : bandRamp y - (if 0 < y then 1 else 0) = 1 / 2 + m := by
      field_simp at hm ⊢
      linarith
    have h0 : 0 ≤ bandRamp y := le_max_left _ _
    have h1 : bandRamp y ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hm2 : bandRamp y = 1 / 2 := by
      split_ifs at hm'
      · have a1 : (-2 : ℝ) < m := by linarith
        have a2 : (m : ℝ) < 0 := by linarith
        obtain rfl : m = -1 := by
          have : (-2 : ℤ) < m := by exact_mod_cast a1
          have : m < 0 := by exact_mod_cast a2
          omega
        push_cast at hm'
        linarith
      · have a1 : (-1 : ℝ) < m := by linarith
        have a2 : (m : ℝ) < 1 := by linarith
        obtain rfl : m = 0 := by
          have : (-1 : ℤ) < m := by exact_mod_cast a1
          have : m < 1 := by exact_mod_cast a2
          omega
        push_cast at hm'
        linarith
    by_contra hy
    rcases lt_or_gt_of_ne hy with hy | hy
    · have : bandRamp y < 1 / 2 :=
        max_lt (by norm_num) ((min_le_right _ _).trans_lt (by linarith))
      linarith
    · have : 1 / 2 < bandRamp y :=
        lt_max_of_lt_right (lt_min (by norm_num) (by linarith))
      linarith
  · rintro rfl
    refine Circle.exp_eq_neg_one_iff.2 ⟨0, ?_⟩
    norm_num [bandRamp]
    ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S]

/-- **Dual maps.**  Disjoint circles have maps to the circle, each `-1` on its circle only and of
degree zero along all of them, whose imaginary part changes sign at a transverse crossing as the
sign of the crossing says and whose degree along a curve crossing the circle transversally is the
sum of these signs. -/
theorem exists_dualMaps {d : ℕ} {c : Fin d → Circle → S}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    ∃ u : Fin d → C(S, Circle),
      (∀ i x, u i x = -1 ↔ x ∈ range (c i)) ∧
      (∀ i j, Circle.degree ((u i).comp ⟨c j, (hc j).isEmbedding.continuous⟩) = 0) ∧
      (∀ i (δ : C(Circle, S)), (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) →
        ∀ (a v : Circle), c i a = δ v → (conj (velocity (c i) a) * velocity δ v).im ≠ 0 →
          ∀ t, Circle.exp t = v → ∀ᶠ w in 𝓝[≠] t,
            ((lineSign (velocity (c i) a) (velocity δ v) : ℤ) : ℝ) * (w - t) *
              (u i (δ (Circle.exp w)) : ℂ).im < 0) ∧
      ∀ i (δ : C(Circle, S)), (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) →
        ∀ (P : Finset Circle) (σ : Circle → Circle), (∀ v, δ v ∈ range (c i) ↔ v ∈ P) →
          (∀ v ∈ P, c i (σ v) = δ v ∧
            (conj (velocity (c i) (σ v)) * velocity δ v).im ≠ 0) →
          Circle.degree ((u i).comp δ) =
            ∑ v ∈ P, (lineSign (velocity (c i) (σ v)) (velocity δ v) : ℤ) := by
  classical
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding hc hdis
  set γ : Fin d → ℝ → S := fun k θ => c k (Circle.exp θ) with hγ
  have hrange : ∀ k, range (γ k) = range (c k) := fun k =>
    Circle.exp_surjective.range_comp (c k)
  obtain ⟨G, hG, hG0, -, hGd⟩ := Isotopy.exists_isBand (γ := γ)
    (fun k => (hc k).contMDiff.comp contMDiff_circleExp)
    (fun k θ => by simp only [hγ, Circle.periodic_exp θ])
    (fun k s => by
      rw [hγ, RegionIndex.curveVelocity_comp_exp (hfam.contMDiff k)]
      exact hfam.velocity_ne_zero k _)
    (fun k s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective k h)
      exact ⟨m, by linarith⟩)
    (fun i j hij => by simpa only [hrange] using hdis hij) isClosed_empty
    (fun _ => disjoint_bot_right)
  have hB := Isotopy.isBandSystem hG hGd
  have hcore : ∀ i, (range fun θ => G i (θ, 0)) = range (c i) := fun i => by
    simp only [hG0, hrange]
  -- the orientations of the bands
  have horient : ∀ i, ∃ e : ℤˣ, ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < ((e : ℤ) : ℝ) *
      signedArea (bandDeriv (G i) p (1, 0)) (bandDeriv (G i) p (0, 1)) := fun i => by
    rcases Surgery.forall_pos_or_forall_neg (hG i) with h | h
    · exact ⟨1, fun p hp => by simpa using h p hp⟩
    · exact ⟨-1, fun p hp => by simpa using h p hp⟩
  choose ε hε using horient
  -- the maps of the bands
  let raw : Fin d → C(S, Circle) := fun i =>
    (⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ : C(AddCircle (1 : ℝ), Circle)).comp
      (Isotopy.isCutFunction_bandCut hB i).circleMap
  have hraw : ∀ i x, raw i x = Circle.exp (2 * π * bandCut G i x) := fun i x => by
    show AddCircle.toCircle ((bandCut G i x : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.toCircle_apply_mk, div_one]
  have hband : ∀ i (p : ℝ × ℝ), p ∈ bandStrip →
      raw i (G i p) = Circle.exp (2 * π * (bandRamp p.2 - if 0 < p.2 then 1 else 0)) :=
    fun i p hp => by rw [hraw, Isotopy.bandCut_apply hB i hp]
  have hroot : ∀ i x, raw i x = -1 ↔ x ∈ range (c i) := fun i x => by
    rw [← hcore i]
    by_cases hx : x ∈ G i '' bandStrip
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hband i p hp, exp_bandRamp_eq_neg_one_iff, Isotopy.mem_core_iff hB i hp]
    · rw [hraw, Isotopy.bandCut_eq_zero hx, mul_zero, Circle.exp_zero]
      refine iff_of_false (fun h => ?_) fun ⟨θ, hθ⟩ => hx ⟨(θ, 0), ⟨mem_univ _, by norm_num⟩, hθ⟩
      have := congrArg (fun z : Circle => (z : ℂ).re) h
      norm_num at this
  let u : Fin d → C(S, Circle) := fun i => if ε i = 1 then raw i else (raw i)⁻¹
  have hu : ∀ i (δ : C(Circle, S)),
      Circle.degree ((u i).comp δ) = ε i * Circle.degree ((raw i).comp δ) := fun i δ => by
    simp only [u]
    split_ifs with h
    · simp [h]
    · rw [(Int.units_eq_one_or (ε i)).resolve_left h, ← Bruschlinsky.degree_cls,
        Bruschlinsky.cls_inv, map_neg, Bruschlinsky.degree_cls]
      simp
  have hloc : ∀ i (δ : C(Circle, S)),
      (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) →
      ∀ (a v : Circle), c i a = δ v → (conj (velocity (c i) a) * velocity δ v).im ≠ 0 →
      ∀ t, Circle.exp t = v → ∀ᶠ w in 𝓝[≠] t,
        ((ε i * lineSign (velocity (c i) a) (velocity δ v) : ℤˣ) : ℤ) *
          (w - t) * (raw i (δ (Circle.exp w)) : ℂ).im < 0 := by
    intro i δ hδ a v hcv htr t ht
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective a
    set p : ℝ × ℝ := (θ, 0) with hp
    have hp1 : |p.2| < 1 := by simp [hp]
    have hGp : G i p = δ (Circle.exp t) := by
      rw [hp, hG0, hγ, ht, ← hcv, ← hθ]
    obtain ⟨Φ, hpΦ, hΦ⟩ := (hG i).isLocalDiffeomorphAt p hp1
    have hΦp : Φ p = δ (Circle.exp t) := (hΦ hpΦ).symm.trans hGp
    set q : ℝ → ℝ × ℝ := fun w => Φ.symm (δ (Circle.exp w)) with hq
    have hqt : q t = p := by
      show Φ.symm (δ (Circle.exp t)) = p
      rw [← hΦp]
      exact Φ.left_inv hpΦ
    have htgt : ∀ᶠ w in 𝓝 t, δ (Circle.exp w) ∈ Φ.target :=
      hδ.continuous.continuousAt.eventually_mem
        (Φ.open_target.mem_nhds (hΦp ▸ Φ.map_source hpΦ))
    have hqc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 q t :=
      ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds
        (hΦp ▸ Φ.map_source hpΦ))).of_le (by simp)).comp t (hδ t)
    have hqd : HasDerivAt q (deriv q t) t :=
      (hqc.contDiffAt.differentiableAt one_ne_zero).hasDerivAt
    have hGq : (fun w => δ (Circle.exp w)) =ᶠ[𝓝 t] G i ∘ q := by
      filter_upwards [htgt] with w hw
      exact (Φ.right_inv hw).symm.trans (hΦ (Φ.map_target hw)).symm
    -- the velocities in the coordinates of the band
    have hvδ : velocity δ v = bandDeriv (G i) p (deriv q t) := by
      rw [← ht, ← RegionIndex.curveVelocity_comp_exp hδ, (hG i).curveVelocity_eq hqd hGq, hqt]
    have hvc : velocity (c i) a = bandDeriv (G i) p (1, 0) := by
      rw [← hθ, ← RegionIndex.curveVelocity_comp_exp (hfam.contMDiff i),
        (hG i).curveVelocity_eq (q := fun s => (s, (0 : ℝ))) (v := ((1 : ℝ), (0 : ℝ)))
          ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℝ)))
          (Eventually.of_forall fun s => (hG0 i s).symm)]
    have harea : (conj (velocity (c i) a) * velocity δ v).im =
        (deriv q t).2 * signedArea (bandDeriv (G i) p (1, 0)) (bandDeriv (G i) p (0, 1)) := by
      rw [Surgery.im_conj_mul_eq_signedArea, hvc, hvδ, Isotopy.signedArea_map]
      simp
    set τ := ε i * lineSign (velocity (c i) a) (velocity δ v) with hτ
    have hτb : 0 < ((τ : ℤ) : ℝ) * (deriv q t).2 := by
      have h1 := hε i p hp1
      rw [hτ, lineSign_eq, harea]
      rw [harea] at htr
      rcases Int.units_eq_one_or (ε i) with h | h <;> rw [h] at h1 ⊢ <;> simp at h1 ⊢ <;>
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul htr) with hb | hb
      all_goals split_ifs with hs
      all_goals simp
      all_goals nlinarith
    have hy : HasDerivAt (fun w => (q w).2) (deriv q t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hqd
    have hy0 : (q t).2 = 0 := by rw [hqt]
    have hsmall : ∀ᶠ w in 𝓝 t, |(q w).2| < 1 / 2 :=
      (hy.continuousAt.abs).eventually
        (eventually_lt_nhds (by show |(q t).2| < _; rw [hy0]; norm_num))
    have hslope : ∀ᶠ w in 𝓝[≠] t, 0 < ((τ : ℤ) : ℝ) * ((w - t) * (q w).2) := by
      filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hy).const_mul ((τ : ℤ) : ℝ)).eventually
        (eventually_gt_nhds hτb), self_mem_nhdsWithin] with w hw (hwt : w ≠ t)
      rw [slope_def_field, hy0, sub_zero] at hw
      have hne : w - t ≠ 0 := sub_ne_zero.2 hwt
      have := mul_pos hw (mul_self_pos.2 hne)
      rwa [show ((τ : ℤ) : ℝ) * ((q w).2 / (w - t)) * ((w - t) * (w - t)) =
        ((τ : ℤ) : ℝ) * ((w - t) * (q w).2) by field_simp] at this
    filter_upwards [hslope, hsmall.filter_mono nhdsWithin_le_nhds,
      hGq.filter_mono nhdsWithin_le_nhds] with w h1 h2 h3
    rw [show δ (Circle.exp w) = G i (q w) from h3, hband i (q w)
      ⟨mem_univ _, (abs_lt.1 (h2.trans (by norm_num)))⟩, im_exp_bandRamp h2]
    set y := (q w).2
    obtain ⟨a1, a2⟩ := abs_lt.1 h2
    have hπ := Real.pi_pos
    have hs : 0 < y * Real.sin (2 * π * y) := by
      rcases lt_trichotomy y 0 with hy | hy | hy
      · exact mul_pos_of_neg_of_neg hy
          (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith))
      · simp [hy] at h1
      · exact mul_pos hy (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))
    nlinarith [mul_pos h1 hs, mul_self_nonneg y]
  refine ⟨u, fun i x => ?_, fun i j => ?_, fun i δ hδ a v hcv htr t ht => ?_,
    fun i δ hδ P σ hP hσ => ?_⟩
  · rw [← hroot i x]
    simp only [u]
    split_ifs
    · rfl
    · rw [ContinuousMap.inv_apply, inv_eq_iff_eq_inv]
      constructor <;> intro h <;> rw [h] <;> ext <;> simp
  · rw [hu]
    refine mul_eq_zero_of_right _ ?_
    rcases eq_or_ne j i with rfl | hji
    · have h : (raw j).comp ⟨c j, (hc j).isEmbedding.continuous⟩ = ContinuousMap.const _ (-1) :=
        ContinuousMap.ext fun z => (hroot j _).2 (mem_range_self z)
      rw [h]
      exact Bruschlinsky.isNull_iff_degree_eq_zero.1 (Bruschlinsky.isNull_const _)
    · exact Circle.degree_eq_zero_of_ne_neg_one fun z hz =>
        disjoint_left.1 (hdis hji) (mem_range_self z) ((hroot i _).1 hz)
  · filter_upwards [hloc i δ hδ a v hcv htr t ht] with w hw
    simp only [u]
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h] at hw ⊢ <;> linarith
  rw [hu, ← Finset.sum_coe_sort P fun v => (lineSign (velocity (c i) (σ v)) (velocity δ v) : ℤ)]
  have key := BDC.degree_eq_sum_of_crossings (φ := (raw i).comp δ) (fun v : P => (v : Circle))
    Subtype.val_injective (fun w => by
      rw [ContinuousMap.comp_apply, hroot, hP]
      exact ⟨fun h => ⟨⟨w, h⟩, rfl⟩, fun ⟨v, hv⟩ => hv ▸ v.2⟩)
    (fun v => ε i * lineSign (velocity (c i) (σ v)) (velocity δ v))
    (fun v t ht => by
      filter_upwards [nhdsGT_le_nhdsNE t
        (hloc i δ hδ (σ v) v (hσ v v.2).1 (hσ v v.2).2 t ht), self_mem_nhdsWithin]
        with w hw (h : t < w)
      simp only [ContinuousMap.comp_apply]
      nlinarith [sub_pos.2 h])
    (fun v t ht => by
      filter_upwards [nhdsLT_le_nhdsNE t
        (hloc i δ hδ (σ v) v (hσ v v.2).1 (hσ v v.2).2 t ht), self_mem_nhdsWithin]
        with w hw (h : w < t)
      simp only [ContinuousMap.comp_apply]
      nlinarith [sub_pos.2 h])
  rw [key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end FurtherProofs.RationalSurgery.FloerAnalysis.GenusDetection

end
