/-
A sheet with one filled suture is turned near it and capped.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CapTurn
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CapLevels
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelChange

/-!
# A sheet turned and capped

A sheet that climbs in a narrow band about the filled suture and is minus one on the rest of the
annulus that a filling covers is turned near the band and capped straight.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_turnedCap`
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

private theorem ne_one_of_coe_eq {z : Circle} (h : (z : ℂ) = -1) : z ≠ 1 := by
  rintro rfl
  rw [Circle.coe_one] at h
  norm_num at h

/-- Half a turn and whole turns. -/
private theorem exp_add_turns (k : ℕ) : (Circle.exp (π + 2 * π * k) : ℂ) = -1 := by
  rw [Circle.exp_add, show Circle.exp (2 * π * k) = 1 by
    simpa [mul_comm] using Circle.exp_two_pi_mul_int k, mul_one, Circle.coe_exp,
    Complex.exp_pi_mul_I]

variable {N M : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {ι : N → M} {P : Piece N} {x : N} {e : ℂ × ℝ → M} {E : OpenPartialHomeomorph (ℂ × ℝ) N} {η : ℝ}

/-- A rim circle on a level of the cylinder, along which a map is a straight angle of the level, is
parallel to the filled suture. -/
private theorem isParallelToFilled_of_level (h : IsCollarChart ι P x e E) {χ : N → ℂ} {θ : ℝ → ℝ}
    (hθ : IsStraightAngle θ) {c : ℝ} (hc : 0 < c) (hη : η ≤ 2)
    (hχ : ∀ w, ‖w‖ = 1 → ∀ t ∈ Ioo (-η) η, χ (E (w, t)) = Circle.exp (θ (t / c))) {w : ℂ} {s : ℝ}
    (hw : ‖w‖ = 1) (hs : s ∈ Ioo (-η) η) (hy : E (w, s) ∈ P.rim χ) :
    P.IsParallelToFilled χ (E (w, s)) := by
  have hsrc : ∀ v : ℂ, ‖v‖ = 1 → ∀ t ∈ Ioo (-η) η, (v, t) ∈ E.source := fun v hv t ht =>
    h.mem_source_of_norm_eq_one hv ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 : Circle.exp (θ (s / c)) = 1 :=
    Subtype.ext (((hχ w hw s hs).symm.trans hy.2).trans Circle.coe_one.symm)
  have hs0 : s ≠ 0 := fun h0 => hθ.ne_one.2.1 (by simpa [h0] using h1)
  -- near the level there is no other
  have hI : ∀ᶠ t in 𝓝 s, Circle.exp (θ (t / c)) = 1 → t = s := by
    have hθc : ContinuousAt (fun t => θ (t / c)) s :=
      (hθ.contDiff.continuous.comp (continuous_id.div_const c)).continuousAt
    filter_upwards [hθc.eventually_mem (ball_mem_nhds _ Real.two_pi_pos)] with t ht h2
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h2
    have hmn : n = m := by
      rw [mem_ball, hm, hn, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos,
        mul_lt_iff_lt_one_left Real.two_pi_pos] at ht
      have : |n - m| < 1 := by exact_mod_cast ht
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)
    have hmono : StrictMonoOn θ (Ioo (-(1 / 2)) (1 / 2)) := strictMonoOn_of_deriv_pos
      (convex_Ioo _ _) hθ.contDiff.continuous.continuousOn fun t ht =>
        hθ.deriv_pos t (interior_subset ht)
    have := hmono.injOn (abs_lt.1 (hθ.abs_lt_of_exp_eq_one h2))
      (abs_lt.1 (hθ.abs_lt_of_exp_eq_one h1)) (by rw [hm, hn, hmn])
    exact (div_left_inj' hc.ne').1 this
  have hcirc : sphere (0 : ℂ) 1 ×ˢ {s} ⊆ E.source := fun p hp => by
    obtain ⟨hp, hps⟩ := hp
    exact hsrc p.1 (mem_sphere_zero_iff_norm.1 hp) p.2 (by rwa [show p.2 = s from hps])
  set L := E '' (sphere (0 : ℂ) 1 ×ˢ {s})
  have hpart : Chartwise.IsClopenPart L (P.rim χ) := by
    refine ⟨?_, ((isCompact_sphere _ _).prod isCompact_singleton).image_of_continuousOn
      (E.continuousOn.mono hcirc) |>.isClosed, ?_⟩
    · rintro _ ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
      obtain rfl : t = s := ht
      have hv' : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
      exact ⟨(h.mem_edge _ (hsrc v hv' t hs)).2 hv', by rw [hχ v hv' t hs, h1, Circle.coe_one]⟩
    · rintro _ ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
      obtain rfl : t = s := ht
      have hp := hsrc v (mem_sphere_zero_iff_norm.1 hv) t hs
      have ht : Tendsto (fun z => (E.symm z).2) (𝓝 (E (v, t))) (𝓝 t) :=
        (continuous_snd.tendsto _).comp (E.tendsto_symm hp)
      filter_upwards [E.open_target.mem_nhds (E.map_source hp), ht.eventually hI,
        ht.eventually (Ioo_mem_nhds hs.1 hs.2)] with z hz h2 h3 hzr
      have hps := E.map_target hz
      have hn : ‖(E.symm z).1‖ = 1 :=
        (h.mem_edge _ hps).1 (by rw [E.right_inv hz]; exact hzr.1)
      refine ⟨E.symm z, ⟨mem_sphere_zero_iff_norm.2 hn, h2 (Subtype.ext ?_)⟩, E.right_inv hz⟩
      rw [← hχ _ hn _ h3, Prod.mk.eta, E.right_inv hz, hzr.2, Circle.coe_one]
  have hL : connectedComponentIn (P.rim χ) (E (w, s)) = L := by
    have hwL : E (w, s) ∈ L := mem_image_of_mem E ⟨mem_sphere_zero_iff_norm.2 hw, rfl⟩
    rw [← hpart.connectedComponentIn_eq hwL]
    exact (connectedComponentIn_subset _ _).antisymm
      ((((isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 1).prod
        isPreconnected_singleton).image _ (E.continuousOn.mono hcirc)).subset_connectedComponentIn
          hwL subset_rfl)
  have hm : ∀ (z : Circle) (u : ℝ), u ∈ Icc (0 : ℝ) 1 → ((z : ℂ), s * (1 - u)) ∈ E.source :=
    fun z u hu => by
    refine hsrc _ (Circle.norm_coe z) _ (abs_lt.1 ?_)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
    exact (mul_le_of_le_one_right (abs_nonneg s) (by linarith [hu.1])).trans_lt (abs_lt.2 hs)
  have hcc : Continuous fun a : Circle × ℝ => ((a.1 : ℂ), s * (1 - a.2)) := by fun_prop
  refine ⟨hy, fun a => E ((a.1 : ℂ), s * (1 - a.2)),
    E.continuousOn.comp hcc.continuousOn fun a ha => hm a.1 a.2 ha.2,
    fun a ha b hb he => ?_, fun a ha => (h.mem_edge _ (hm a.1 a.2 ha.2)).2 (Circle.norm_coe a.1),
    ?_, fun z => ?_, fun z u hu => ?_⟩
  · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (E.injOn (hm a.1 a.2 ha.2) (hm b.1 b.2 hb.2) he)
    exact Prod.ext (Subtype.ext h2) (sub_right_injective (mul_left_cancel₀ hs0 h3))
  · rw [hL]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, u⟩, ⟨-, hu⟩, rfl⟩
      obtain rfl : u = 0 := hu
      exact mem_image_of_mem E ⟨by simp [Circle.norm_coe], by simp⟩
    · rintro _ ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
      obtain rfl : t = s := ht
      exact ⟨(⟨v, hv⟩, 0), ⟨mem_univ _, rfl⟩, by simp⟩
  · refine connectedComponentIn_subset P.filled x ?_
    rw [← h.circle]
    exact mem_image_of_mem E ⟨by simp [Circle.norm_coe], by simp⟩
  · have hmem := hm z u ⟨hu.1, hu.2.le⟩
    exact fun h0 => mul_ne_zero hs0 (sub_ne_zero.2 hu.2.ne')
      ((h.sign _ hmem (Circle.norm_coe z)).2.1 h0)

omit [T2Space N] in
private theorem filledBand_mono {δ δ' : ℝ} (h : δ ≤ δ') : P.filledBand δ ⊆ P.filledBand δ' := by
  rintro y ⟨z, hz, hy⟩
  have hsub : {u ∈ P.edge | |P.sign u| ≤ δ} ⊆ {u ∈ P.edge | |P.sign u| ≤ δ'} :=
    fun u hu => ⟨hu.1, hu.2.trans h⟩
  exact ⟨z, hz, connectedComponentIn_mono z hsub hy⟩

omit [T2Space N] in
private theorem filledBand_subset_band {δ : ℝ} :
    P.filledBand δ ⊆ {y ∈ P.edge | |P.sign y| ≤ δ} := fun _ ⟨_, _, hy⟩ =>
  connectedComponentIn_subset _ _ hy

omit [T2Space N] in
/-- Circles common to two rims are parallel to filled sutures for both. -/
private theorem isParallelToFilled_of_isClopenPart {χ χ' : N → ℂ} {T : Set N}
    (h : Chartwise.IsClopenPart T (P.rim χ)) (h' : Chartwise.IsClopenPart T (P.rim χ')) {y : N}
    (hy : y ∈ T) (hp : P.IsParallelToFilled χ y) : P.IsParallelToFilled χ' y := by
  obtain ⟨-, c, hc, hi, hm, h0, h1⟩ := hp
  exact ⟨h'.subset hy, c, hc, hi, hm, h0.trans
    ((h.connectedComponentIn_eq hy).symm.trans (h'.connectedComponentIn_eq hy)), h1⟩

/-- The part of a rim off an annulus is open and closed in the rim, if the map is not one on the
ends of the annulus. -/
private theorem isClopenPart_diff (h : IsCollarChart ι P x e E) (hη : η < 2) {χ : N → ℂ}
    (hχ : Continuous χ) (hne : ∀ w : ℂ, ‖w‖ = 1 → ∀ t, |t| = η → χ (E (w, t)) ≠ 1) :
    Chartwise.IsClopenPart (P.rim χ \ E '' (sphere 0 1 ×ˢ Ioo (-η) η)) (P.rim χ) := by
  have hsrc : sphere (0 : ℂ) 1 ×ˢ Icc (-η) η ⊆ E.source := fun p hp =>
    h.mem_source_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hp.1)
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  refine ⟨sdiff_subset, ?_, fun y hy => ?_⟩
  · have hO : IsOpen (E '' (E.source ∩ univ ×ˢ Ioo (-η) η)) := E.isOpen_image_of_subset_source
      (E.open_source.inter (isOpen_univ.prod isOpen_Ioo)) inter_subset_left
    convert ((P.isCompact_edge.isClosed.inter (isClosed_singleton.preimage hχ)).sdiff hO) using 1
    refine Set.ext fun y => and_congr_right fun hy => not_congr ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, ⟨hsrc ⟨hp.1, Ioo_subset_Icc_self hp.2⟩, mem_univ _, hp.2⟩, rfl⟩
    · rintro ⟨p, ⟨hp, -, hpη⟩, rfl⟩
      exact ⟨p, ⟨mem_sphere_zero_iff_norm.2 ((h.mem_edge p hp).1 hy.1), hpη⟩, rfl⟩
  · have hK : IsClosed (E '' (sphere (0 : ℂ) 1 ×ˢ Icc (-η) η)) :=
      (((isCompact_sphere _ _).prod isCompact_Icc).image_of_continuousOn
        (E.continuousOn.mono hsrc)).isClosed
    have hyK : y ∉ E '' (sphere (0 : ℂ) 1 ×ˢ Icc (-η) η) := by
      rintro ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
      obtain h1 | h1 := (abs_le.2 ht).eq_or_lt
      · exact hne w (mem_sphere_zero_iff_norm.1 hw) t h1 hy.1.2
      · exact hy.2 ⟨(w, t), ⟨hw, abs_lt.1 h1⟩, rfl⟩
    filter_upwards [hK.isOpen_compl.mem_nhds hyK] with z hz hzr
    exact ⟨hzr, fun h2 => hz (image_mono (Set.prod_mono le_rfl Ioo_subset_Icc_self) h2)⟩

variable [IsManifold (𝓡 3) ∞ N]

/-- A narrow band about the filled suture is the part of the cylinder where the suture function is
small. -/
private theorem exists_bandWidth (h : IsCollarChart ι P x e E)
    (hx : P.filled ⊆ E '' (sphere 0 1 ×ˢ {0})) (hη : η ∈ Ioc (0 : ℝ) 1)
    (hS : ∀ w ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (-η) η, 0 < fderiv ℝ (P.sign ∘ E) (w, t) (0, 1))
    {a b : ℝ} (ha : -2 < a) (hb : b < 2) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, P.filledBand r₀ ⊆ E '' (sphere 0 1 ×ˢ Ioo (-η) η) ∧
      (∀ w, ‖w‖ = 1 → ∀ t ∈ Icc a b, η ≤ |t| → r₀ < |P.sign (E (w, t))|) ∧
      ∀ r, 0 ≤ r → ∀ w, ‖w‖ = 1 → ∀ t, |t| ≤ η → |P.sign (E (w, t))| ≤ r →
        E (w, t) ∈ P.filledBand r := by
  have hcyl : ∀ w : ℂ, ‖w‖ = 1 → ∀ t : ℝ, |t| < 2 → (w, t) ∈ E.source ∧ E (w, t) ∈ P.edge :=
    fun w hw t ht =>
    ⟨h.mem_source_of_norm_eq_one hw (abs_lt.1 ht),
      (h.mem_edge _ (h.mem_source_of_norm_eq_one hw (abs_lt.1 ht))).2 hw⟩
  have hSc : ContinuousOn (P.sign ∘ E) E.source :=
    P.continuous_sign.comp_continuousOn E.continuousOn
  have hO : IsOpen (E '' (E.source ∩ univ ×ˢ Ioo (-η) η)) := E.isOpen_image_of_subset_source
    (E.open_source.inter (isOpen_univ.prod isOpen_Ioo)) inter_subset_left
  obtain ⟨δ, U, hδ, hδ1, -, hKU, hU, -⟩ := P.exists_filledBand_off
    (P.isCompact_edge.isClosed.sdiff hO) (disjoint_left.2 fun y hy hyf => hy.2 (by
      obtain ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩ := hx hyf
      obtain rfl : t = 0 := ht
      exact ⟨(w, 0), ⟨(hcyl w (mem_sphere_zero_iff_norm.1 hw) 0 (by simp)).1, mem_univ _,
        by linarith [hη.1], hη.1⟩, rfl⟩))
  have hfar : sphere (0 : ℂ) 1 ×ˢ (Icc a b ∩ {t | η ≤ |t|}) ⊆ E.source := fun p hp =>
    (hcyl p.1 (mem_sphere_zero_iff_norm.1 hp.1) p.2 (abs_lt.2 ⟨ha.trans_le hp.2.1.1,
      hp.2.1.2.trans_lt hb⟩)).1
  obtain ⟨m, hm, hmS⟩ := ((isCompact_sphere (0 : ℂ) 1).prod (isCompact_Icc.inter_right
    (isClosed_le continuous_const continuous_abs))).exists_forall_le' (a := 0)
      (hSc.mono hfar).abs fun p hp => abs_pos.2 fun h0 => by
        have := (h.sign p (hfar hp) (mem_sphere_zero_iff_norm.1 hp.1)).2.1 h0
        have h2 : η ≤ |p.2| := hp.2.2
        rw [this, abs_zero] at h2
        exact hη.1.not_ge h2
  have hr₀ : 0 < min δ (m / 2) := lt_min hδ (half_pos hm)
  refine ⟨min δ (m / 2), ⟨hr₀, (min_le_left _ _).trans hδ1⟩, fun y hy => ?_,
    fun w hw t ht hge => ?_, fun r hr w hw t ht hs => ?_⟩
  · have hyE := (filledBand_subset_band hy).1
    have hyδ : y ∈ P.filledBand δ := filledBand_mono (min_le_left _ _) hy
    obtain ⟨p, ⟨hp, -, hpη⟩, rfl⟩ : y ∈ E '' (E.source ∩ univ ×ˢ Ioo (-η) η) :=
      by_contra fun hn => disjoint_left.1 hU (hKU ⟨hyE, hn⟩) hyδ
    exact ⟨p, ⟨mem_sphere_zero_iff_norm.2 ((h.mem_edge p hp).1 hyE), hpη⟩, rfl⟩
  · exact ((min_le_right _ _).trans_lt (half_lt_self hm)).trans_le
      (hmS (w, t) ⟨mem_sphere_zero_iff_norm.2 hw, ht, hge⟩)
  · have hsub : uIcc 0 t ⊆ Icc (-η) η :=
      uIcc_subset_Icc ⟨by linarith [hη.1], hη.1.le⟩ (abs_le.1 ht)
    have h2 : ∀ s ∈ Icc (-η) η, |s| < 2 := fun s hs =>
      (abs_le.2 hs).trans_lt (by linarith [hη.2])
    have h0 : P.sign (E (w, 0)) = 0 := ((h.sign _ (hcyl w hw 0 (by simp)).1 hw).2).2 rfl
    have hmono : MonotoneOn (fun s => P.sign (E (w, s))) (Icc (-η) η) := by
      refine (strictMonoOn_of_deriv_pos (convex_Icc _ _) (hSc.comp
        (Continuous.prodMk_right w).continuousOn fun s hs => (hcyl w hw s (h2 s hs)).1)
        fun s hs => ?_).monotoneOn
      have hs := interior_subset hs
      have hp := (hcyl w hw s (h2 s hs)).1
      have hd : DifferentiableAt ℝ (P.sign ∘ E) (w, s) := (contMDiffAt_iff_contDiffAt.1
        ((P.contMDiff_sign _).comp _ (h.contMDiffOn.contMDiffAt
          (E.open_source.mem_nhds hp)))).differentiableAt (by simp)
      have := hd.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s w).prodMk (hasDerivAt_id' s))
      exact (hS w (mem_sphere_zero_iff_norm.2 hw) s hs).trans_eq this.deriv.symm
    refine ⟨E (w, 0), connectedComponentIn_subset _ x (h.circle.le ⟨(w, 0),
      ⟨mem_sphere_zero_iff_norm.2 hw, rfl⟩, rfl⟩), ?_⟩
    refine ((isPreconnected_uIcc.image (fun s => E (w, s)) (E.continuousOn.comp
      (Continuous.prodMk_right w).continuousOn fun s hs =>
        (hcyl w hw s (h2 s (hsub hs))).1)).subset_connectedComponentIn
      (mem_image_of_mem _ left_mem_uIcc) ?_) (mem_image_of_mem (fun s => E (w, s)) right_mem_uIcc)
    rintro _ ⟨s, hs', rfl⟩
    refine ⟨(hcyl w hw s (h2 s (hsub hs'))).2, ?_⟩
    have h0η : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith [hη.1], hη.1.le⟩
    rcases mem_uIcc.1 hs' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have h5 := hmono h0η (hsub hs') h3
      have h6 := hmono (hsub hs') (abs_le.1 ht) h4
      simp only [h0] at h5 h6
      exact (abs_of_nonneg h5).trans_le (h6.trans ((le_abs_self _).trans hs))
    · have h5 := hmono (hsub hs') h0η h4
      have h6 := hmono (abs_le.1 ht) (hsub hs') h3
      simp only [h0] at h5 h6
      exact (abs_of_nonpos h5).trans_le (by linarith [neg_abs_le (P.sign (E (w, t)))])

/-- The angle of a sheet on a band about the filled suture is smooth, if it is constant near the
ends. -/
private theorem isClimbAngle_of_band {φ : N → ℂ} (hφ : P.IsSheet φ) (hx : x ∈ P.filled) {r : ℝ}
    (hr : 0 < r) (hr1 : 2 * r ≤ 1) {k : ℕ} {g : ℝ → ℝ} (hmono : Monotone g) (hcont : Continuous g)
    (hl : ∀ s ≤ -r, g s = π) (hu : ∀ s, r ≤ s → g s = π + 2 * π * k)
    (hφg : ∀ y ∈ P.filledBand (2 * r), φ y = Circle.exp (g (P.sign y))) : IsClimbAngle r k g := by
  obtain ⟨hs, hd⟩ := hφ.exists_bandAngle (P.filled_subset hx) (by linarith : 0 < 2 * r) hr1
    (hmono.monotoneOn _) hcont.continuousOn fun y hy => hφg y ⟨x, hx, hy⟩
  refine ⟨contDiff_iff_contDiffAt.2 fun s => ?_, hmono, hl, hu, fun s h1 => hd s (abs_lt.1 ?_) h1⟩
  · rcases lt_or_ge |s| (2 * r) with h | h
    · exact hs.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.1 h))
    · rcases le_abs.1 h with h | h
      · refine (contDiffAt_const (c := π + 2 * π * k)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds (by linarith : r < s)] with t ht using hu t ht.le
      · refine (contDiffAt_const (c := π)).congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds (by linarith : s < -r)] with t ht using hl t ht.le
  · by_contra h
    refine ne_one_of_coe_eq ?_ h1
    rcases le_abs.1 (not_lt.1 h) with h | h
    · rw [hu s (by linarith), exp_add_turns]
    · rw [hl s (by linarith), Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The angle of a sheet on a band about the filled suture, taken constant beyond it, gives the
sheet on the whole annulus, if the sheet is minus one off the band there. -/
private theorem exists_climbAngle {φ : N → ℂ} (hφ : P.IsSheet φ) (hx : x ∈ P.filled) {r : ℝ}
    (hr : 0 < r) (hr1 : 2 * r ≤ 1) {k : ℕ} {θ : ℝ → ℝ} (hmono : MonotoneOn θ (Icc (-r) r))
    (hcont : ContinuousOn θ (Icc (-r) r)) (hl : θ (-r) = π) (hu : θ r = π + 2 * π * k)
    (hφθ : ∀ y ∈ P.filledBand r, φ y = Circle.exp (θ (P.sign y))) {W : Set N}
    (hW : ∀ y ∈ W, y ∉ P.filledBand r → φ y = -1 ∧ r < |P.sign y|) (hB : P.filledBand (2 * r) ⊆ W) :
    ∃ g, IsClimbAngle r k g ∧ ∀ y ∈ W, φ y = Circle.exp (g (P.sign y)) := by
  have hrr : -r ≤ r := by linarith
  set g : ℝ → ℝ := fun s => θ (projIcc (-r) r hrr s)
  have hgl : ∀ s ≤ -r, g s = π := fun s hs => by simp only [g, projIcc_of_le_left hrr hs, hl]
  have hgu : ∀ s, r ≤ s → g s = π + 2 * π * k := fun s hs => by
    simp only [g, projIcc_of_right_le hrr hs, hu]
  have hg : ∀ y ∈ W, φ y = Circle.exp (g (P.sign y)) := fun y hy => by
    by_cases hb : y ∈ P.filledBand r
    · rw [hφθ y hb]
      simp only [g, projIcc_of_mem hrr (abs_le.1 (filledBand_subset_band hb).2)]
    · obtain ⟨h1, h2⟩ := hW y hy hb
      rw [h1]
      rcases lt_abs.1 h2 with h | h
      · rw [hgu _ h.le, exp_add_turns]
      · rw [hgl _ (by linarith), Circle.coe_exp, Complex.exp_pi_mul_I]
  exact ⟨g, isClimbAngle_of_band hφ hx hr hr1 (fun s t hst => hmono (projIcc (-r) r hrr s).2
    (projIcc (-r) r hrr t).2 (monotone_projIcc hrr hst)) (hcont.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun s => (projIcc (-r) r hrr s).2)
    hgl hgu fun y hy => hg y (hB hy), hg⟩

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {γ : ℝ → M} {Q : Piece M}
  {τ : ℝ → ℝ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A neighbourhood of the part of the edge that a handle covers holds a wider annulus. -/
private theorem exists_annulus_subset (h : IsCollarChart ι P x e E)
    (hH : IsHandleChart ι γ P Q x e τ) {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ Ioo (-2 : ℝ) (-1))
    (hb₀ : b₀ ∈ Ioo (1 : ℝ) 2) (hends : ∀ t ∈ Ioo (-2 : ℝ) 2, τ t = 0 ↔ t ≤ a₀ ∨ b₀ ≤ t)
    {O : Set N} (hO : IsOpen O) (hAO : closure {y ∈ P.edge | ι y ∉ Q.edge} ⊆ O) {a₁ b₁ : ℝ}
    (ha₁ : a₁ < a₀) (hb₁ : b₀ < b₁) :
    ∃ a ∈ Ioo a₁ a₀, ∃ b ∈ Ioo b₀ b₁, ∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Ioo a b, E (w, t) ∈ O := by
  have hab : a₀ < b₀ := by linarith [ha₀.2, hb₀.1]
  have hsrc : sphere (0 : ℂ) 1 ×ˢ Icc a₀ b₀ ⊆ E.source := fun p hp =>
    h.mem_source_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hp.1)
      ⟨by linarith [hp.2.1, ha₀.1], by linarith [hp.2.2, hb₀.2]⟩
  have hcl : closure (sphere (0 : ℂ) 1 ×ˢ Ioo a₀ b₀) = sphere 0 1 ×ˢ Icc a₀ b₀ := by
    rw [closure_prod_eq, isClosed_sphere.closure_eq, closure_Ioo hab.ne]
  have hK : E '' (sphere 0 1 ×ˢ Icc a₀ b₀) ⊆ O := by
    rw [← hcl]
    refine ((E.continuousOn.mono (hcl ▸ hsrc)).image_closure).trans ((closure_mono ?_).trans hAO)
    rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    have hw1 := mem_sphere_zero_iff_norm.1 hw
    have hp : (w, t) ∈ E.source := hsrc ⟨hw, Ioo_subset_Icc_self ht⟩
    have ht2 : t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ht.1, ha₀.1], by linarith [ht.2, hb₀.2]⟩
    refine ⟨(h.mem_edge _ hp).2 hw1, fun h0 => ?_⟩
    rw [h.apply_eq _ hp, hH.mem_edge_iff ⟨mem_ball_zero_iff.2 (by rw [hw1]; norm_num), ht2⟩,
      handleHeight, hw1] at h0
    exact ((hends t ht2).1 (by linarith)).elim ht.1.not_ge ht.2.not_ge
  obtain ⟨u, v, -, hv, hu, hv', huv⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
    (isCompact_Icc (a := a₀) (b := b₀)) (E.isOpen_inter_preimage hO) fun p hp =>
      ⟨hsrc hp, hK (mem_image_of_mem E hp)⟩
  obtain ⟨l, l', hl, hlv⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (hv.mem_nhds (hv' (left_mem_Icc.2 hab.le)))
  obtain ⟨m, m', hm, hmv⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (hv.mem_nhds (hv' (right_mem_Icc.2 hab.le)))
  obtain ⟨a, ha, ha'⟩ := exists_between (max_lt hl.1 ha₁)
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min hm.2 hb₁)
  obtain ⟨hla, ha₁a⟩ := max_lt_iff.1 ha
  obtain ⟨hbm, hbb₁⟩ := lt_min_iff.1 hb'
  refine ⟨a, ⟨ha₁a, ha'⟩, b, ⟨hb, hbb₁⟩, fun w hw t ht =>
    (huv ⟨hu (mem_sphere_zero_iff_norm.2 hw), ?_⟩ : (w, t) ∈ _).2⟩
  rcases lt_or_ge t a₀ with h1 | h1
  · exact hlv ⟨hla.trans ht.1, h1.trans hl.2⟩
  rcases le_or_gt t b₀ with h2 | h2
  · exact hv' ⟨h1, h2⟩
  · exact hmv ⟨hm.1.trans h2, ht.2.trans hbm⟩

variable [T2Space M] [IsManifold (𝓡 3) ∞ M]

/-- A sheet that climbs with the level of the chart near the filled suture is capped straight. -/
private theorem exists_cap_of_levels (hQ : IsFilling ι γ P Q) (hx : x ∈ P.filled)
    (hf : IsConnected P.filled) (hC : IsCollarChart ι P x e E) (hH : IsHandleChart ι γ P Q x e τ)
    (hcov : ∀ y ∈ Q.side \ ι '' P.side, y ∈ e '' handleBox) {a₀ b₀ : ℝ}
    (ha₀ : a₀ ∈ Ioo (-2 : ℝ) (-1)) (hb₀ : b₀ ∈ Ioo (1 : ℝ) 2)
    (hends : ∀ t ∈ Ioo (-2 : ℝ) 2, τ t = 0 ↔ t ≤ a₀ ∨ b₀ ≤ t) {φ : N → ℂ} (hφ : P.IsSheet φ)
    {θ : ℝ → ℝ} (hθ : IsStraightAngle θ) {a b c ρ : ℝ} (ha : a ∈ Ioo (-2) a₀) (hb : b ∈ Ioo b₀ 2)
    (hc : 0 < c) {μ : ℝ ≃ₜ ℝ} (hμ : ContDiff ℝ ∞ μ) (hμd : ∀ t, 0 < deriv μ t) (hμm : StrictMono μ)
    (hμc : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), μ t = c * t) (h2' : μ (-2) = a) (h1' : μ (-1) = -1)
    (h1 : μ 1 = 1) (h2 : μ 2 = b) (hρ : 0 < ρ)
    (hlev : ∀ p ∈ E.source, 1 ≤ ‖p.1‖ → ‖p.1‖ < 1 + ρ → p.2 ∈ Icc a b →
      φ (E p) = Circle.exp (θ (p.2 / c)))
    (hpar : ∀ y ∈ P.rim φ, P.IsParallelToFilled φ y ↔ ∃ w t, ‖w‖ = 1 ∧ t ∈ Ioo a b ∧ E (w, t) = y) :
    ∃ (P₁ : Piece N) (Q₁ : Piece M) (ψ : M → ℂ), P.HasSameSets P₁ ∧ P₁.HasBandRim φ ∧
      IsStraightCap ι γ P₁ φ Q₁ ψ ∧ Q.HasSameSets Q₁ := by
  have hall : ∀ z ∈ P.filled, connectedComponentIn P.filled x = connectedComponentIn P.filled z :=
    fun z hz => connectedComponentIn_eq (hf.isPreconnected.subset_connectedComponentIn hx
      subset_rfl hz)
  have hμI : ∀ t, μ t ∈ Ioo a b ↔ t ∈ Ioo (-2 : ℝ) 2 := fun t => by
    rw [← h2', ← h2, mem_Ioo, hμm.lt_iff_lt, hμm.lt_iff_lt, mem_Ioo]
  have hsub : Ioo a b ⊆ Ioo (-2 : ℝ) 2 := Ioo_subset_Ioo ha.1.le hb.2.le
  have hθμ : ∀ t, θ (μ t / c) = θ t := fun t => by
    rcases le_or_gt t (1 / 2) with h | h
    · rcases le_or_gt (-(1 / 2)) t with h' | h'
      · rw [hμc t ⟨h', h⟩, mul_div_cancel_left₀ _ hc.ne']
      · have h3 := hμm h'
        rw [hμc (-(1 / 2)) (by norm_num)] at h3
        rw [hθ.eq_of_le t h'.le, hθ.eq_of_le]
        rw [div_le_iff₀ hc]
        linarith
    · have h3 := hμm h
      rw [hμc (1 / 2) (by norm_num)] at h3
      rw [hθ.eq_of_ge t h.le, hθ.eq_of_ge]
      rw [le_div_iff₀ hc]
      linarith
  have hH' : ∀ z ∈ P.filled, IsHandleChart ι γ P Q z (fun p => e (p.1, μ p.2)) fun t => τ (μ t) :=
    fun z hz => by
    have hHz : IsHandleChart ι γ P Q z e τ := { hH with circle := hall z hz ▸ hH.circle }
    refine isHandleChart_comp_level hHz hμ hμd hμm
      ((hμc 0 (by norm_num)).trans (mul_zero c)) h1 h1' ⟨h2.trans_le hb.2.le, μ.symm b₀, ?_, ?_⟩
      ⟨ha.1.le.trans h2'.ge, μ.symm a₀, ?_, ?_⟩
    · exact ⟨hμm.lt_iff_lt.1 (by rw [h1, μ.apply_symm_apply]; exact hb₀.1),
        hμm.lt_iff_lt.1 (by rw [h2, μ.apply_symm_apply]; exact hb.1)⟩
    · rw [μ.apply_symm_apply, hends b₀ ⟨by linarith [hb₀.1], hb₀.2⟩]
      exact .inr le_rfl
    · exact ⟨hμm.lt_iff_lt.1 (by rw [h2', μ.apply_symm_apply]; exact ha.2),
        hμm.lt_iff_lt.1 (by rw [h1', μ.apply_symm_apply]; exact ha₀.2)⟩
    · rw [μ.apply_symm_apply, hends a₀ ⟨ha₀.1, by linarith [ha₀.2]⟩]
      exact .inl le_rfl
  obtain ⟨U, -, hPU, hU, -⟩ := hQ.exists_nhds
  have hιi : InjOn ι P.side := (injOn_iff_injective.2 hU.injective).mono hPU
  have hpt : ∀ y ∈ P.side, ∀ p ∈ handleBox, ι y = e (p.1, μ p.2) →
      1 ≤ ‖p.1‖ ∧ (p.1, μ p.2) ∈ E.source ∧ E (p.1, μ p.2) = y := fun y hy p hp he => by
    have hq : (p.1, μ p.2) ∈ handleBox := ⟨hp.1, hsub ((hμI _).2 hp.2)⟩
    have h1 : 1 ≤ ‖p.1‖ := (hH.mem_side _ hq).1 ⟨y, hy, he⟩
    have hs := hC.mem_source _ hq h1
    exact ⟨h1, hs, (hιi hy ((hC.mem_side _ hs).2 h1) (he.trans (hC.apply_eq _ hs).symm)).symm⟩
  have hcov' : ∀ y ∈ Q.side \ ι '' P.side, y ∈ (fun p => e (p.1, μ p.2)) '' handleBox := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := hcov y hy
    have hp1 : ‖p.1‖ < 1 := not_le.1 fun h => hy.2 ((hH.mem_side p hp).2 h)
    have hτ : τ p.2 ≠ 0 := fun h => by
      have := (hH.mem_filling p hp).1 hy.1
      rw [handleHeight, h] at this
      nlinarith [norm_nonneg p.1]
    rw [ne_eq, hends p.2 hp.2, not_or, not_le, not_le] at hτ
    refine ⟨(p.1, μ.symm p.2), ⟨hp.1, (hμI _).1 ?_⟩, by simp only [μ.apply_symm_apply]⟩
    rw [μ.apply_symm_apply]
    exact ⟨ha.2.trans hτ.1, hτ.2.trans hb.1⟩
  have hpar' : ∀ y ∈ P.rim φ, P.IsParallelToFilled φ y ↔
      ∃ z ∈ P.filled, ι y ∈ (fun p => e (p.1, μ p.2)) '' handleBox := by
    refine fun y hy => (hpar y hy).trans ⟨?_, ?_⟩
    · rintro ⟨w, t, hw, ht, rfl⟩
      have hp := hC.mem_source_of_norm_eq_one (p := (w, t)) hw (hsub ht)
      refine ⟨x, hx, (w, μ.symm t), ⟨mem_ball_zero_iff.2 (by rw [hw]; norm_num), (hμI _).1 ?_⟩, ?_⟩
      · rwa [μ.apply_symm_apply]
      · simp only [μ.apply_symm_apply, hC.apply_eq _ hp]
    · rintro ⟨z, hz, p, hp, he⟩
      obtain ⟨-, hps, rfl⟩ := hpt y (Piece.edge_subset_side hy.1) p hp he.symm
      exact ⟨p.1, μ p.2, (hC.mem_edge _ hps).1 hy.1, (hμI _).2 hp.2, rfl⟩
  obtain ⟨P₁, Q₁, ψ, hs, hband, hcap, hside, hsign⟩ := hQ.exists_straightCap hφ
    (e := fun _ p => e (p.1, μ p.2)) (τ := fun _ t => τ (μ t)) (θ := fun _ => θ) hρ
    (fun z hz => ⟨hH' z hz, hθ, fun y hy p hp hpρ he => by
      obtain ⟨hp1, hps, rfl⟩ := hpt y hy p hp he
      rw [hlev _ hps hp1 hpρ (Ioo_subset_Icc_self ((hμI _).2 hp.2)), hθμ]⟩)
    (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
    (fun z hz y hy hn => absurd (hall z hz ▸ hall y hy ▸ mem_connectedComponentIn hy) hn)
    (fun y hy => ⟨x, hx, hcov' y hy⟩) hpar'
  exact ⟨P₁, Q₁, ψ, hs, hband, hcap, .of_side_eq hside hsign
    (hcap.isFilling.filled.trans hQ.filled.symm)⟩

variable [SigmaCompactSpace N]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The discs of a cap over a sheet that climbs with the level, and its values on the new part of
the edge. -/
private theorem eulerCharacteristic_sheet_of_levels (hN : IsOrientableManifold 3 N)
    (hf : IsConnected P.filled) (hC : IsCollarChart ι P x e E) (hH : IsHandleChart ι γ P Q x e τ)
    {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ Ioo (-2 : ℝ) (-1)) (hb₀ : b₀ ∈ Ioo (1 : ℝ) 2)
    (hends : ∀ t ∈ Ioo (-2 : ℝ) 2, τ t = 0 ↔ t ≤ a₀ ∨ b₀ ≤ t) {P₁ : Piece N} {Q₁ : Piece M}
    {φ : N → ℂ} {ψ : M → ℂ} (hP : P.HasSameSets P₁) (hQ : Q.HasSameSets Q₁)
    (hcap : IsStraightCap ι γ P₁ φ Q₁ ψ) {θ : ℝ → ℝ} {k : ℕ} (hθ : IsStraightAngle θ)
    (hl : θ (-(1 / 2)) = π) (hu : θ (1 / 2) = π + 2 * π * k) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hφ : ∀ t ∈ Icc a₀ b₀, φ (E (1, t)) = Circle.exp (θ (t / c))) :
    eulerCharacteristic ↥(Q₁.sheet ψ) = eulerCharacteristic ↥(P₁.sheet φ) + k ∧
      ∀ y ∈ Q.edge, y ∉ ι '' P.side → ψ y = -1 := by
  have h11 : ‖(1 : ℂ)‖ = 1 := norm_one
  set l : ℝ → ℝ := fun t => (1 - t) / 2 * a₀ + (1 + t) / 2 * b₀
  have hlc : Continuous l := by fun_prop
  have hl₀ : l (-1) = a₀ := by simp only [l]; ring
  have hl₁ : l 1 = b₀ := by simp only [l]; ring
  have hab₀ : a₀ < b₀ := by linarith [ha₀.2, hb₀.1]
  have hlI : ∀ t ∈ Icc (-1 : ℝ) 1, l t ∈ Icc a₀ b₀ := fun t ht =>
    ⟨by simp only [l]; nlinarith [ht.1, ht.2], by simp only [l]; nlinarith [ht.1, ht.2]⟩
  have hl2 : ∀ t ∈ Icc (-1 : ℝ) 1, l t ∈ Ioo (-2 : ℝ) 2 := fun t ht =>
    ⟨ha₀.1.trans_le (hlI t ht).1, (hlI t ht).2.trans_lt hb₀.2⟩
  have hE : ∀ t ∈ Icc (-1 : ℝ) 1, ((1 : ℂ), l t) ∈ E.source := fun t ht =>
    hC.mem_source_of_norm_eq_one h11 (hl2 t ht)
  have hedge : ∀ t ∈ Icc (-1 : ℝ) 1, E (1, l t) ∈ P.edge := fun t ht =>
    (hC.mem_edge _ (hE t ht)).2 h11
  have hQe : ∀ t ∈ Icc (-1 : ℝ) 1, ι (E (1, l t)) ∈ Q₁.edge ↔ l t ≤ a₀ ∨ b₀ ≤ l t := fun t ht => by
    rw [hQ.edge_eq, hC.apply_eq _ (hE t ht),
      hH.mem_edge_iff ⟨mem_ball_zero_iff.2 (by rw [h11]; norm_num), hl2 t ht⟩, handleHeight, h11,
      ← hends _ (hl2 t ht)]
    simp
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hs := hC.sign _ (hE _ hm1) h11
  have hs' := hC.sign _ (hE _ hp1) h11
  simp only [hl₀] at hs
  simp only [hl₁] at hs'
  have key := eulerCharacteristic_sheet_of_isStraightCap hN hcap (hP.filled_eq ▸ hf)
    (c := fun t => E (1, l t)) (f := fun t => θ (l t / c)) (k := k)
    (E.continuousOn.comp (by fun_prop) hE) (fun t ht => hP.edge_eq ▸ hedge t ht)
    (fun t ht h => by
      have h1 : 0 < (1 + t) * (b₀ - a₀) := mul_pos (by linarith [ht.1]) (by linarith)
      have h2 : 0 < (1 - t) * (b₀ - a₀) := mul_pos (by linarith [ht.2]) (by linarith)
      rcases (hQe t (Ioo_subset_Icc_self ht)).1 h with h | h
      · simp only [l] at h
        linarith
      · simp only [l] at h
        linarith)
    ⟨(hQe _ hm1).2 (.inl hl₀.le), (hP.sign_neg_iff (hedge _ hm1)).2 (by
      simp only [hl₀]
      exact lt_of_le_of_ne (not_lt.1 fun h => by linarith [hs.1.1 h, ha₀.2]) fun h => by
        linarith [hs.2.1 h, ha₀.2])⟩
    ⟨(hQe _ hp1).2 (.inr hl₁.ge), (hP.sign_pos_iff (hedge _ hp1)).2 (by
      simp only [hl₁]
      exact hs'.1.2 (by linarith [hb₀.1]))⟩
    (hθ.contDiff.continuous.comp (hlc.div_const c)).continuousOn (fun t ht => hφ _ (hlI t ht))
    (by
      simp only [hl₀]
      rw [hθ.eq_of_le _ (by rw [div_le_iff₀ hc]; linarith [ha₀.2]), hl])
    (by
      simp only [hl₁]
      rw [hθ.eq_of_ge _ (by rw [le_div_iff₀ hc]; linarith [hb₀.1]), hu])
  rwa [hQ.edge_eq, hP.side_eq] at key

/-- **A sheet turned and capped.** -/
theorem exists_turnedCap (hN : IsOrientableManifold 3 N) (hQ : IsFilling ι γ P Q)
    (hf : IsConnected P.filled) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc 0 r₀, ∀ (φ : N → ℂ) (θ : ℝ → ℝ) (k : ℕ), 0 < k →
      P.IsSheet φ → MonotoneOn θ (Icc (-r) r) → ContinuousOn θ (Icc (-r) r) → θ (-r) = π →
      θ r = π + 2 * π * k → (∀ y ∈ P.filledBand r, φ y = Circle.exp (θ (P.sign y))) →
      (∀ y, P.IsParallelToFilled φ y → y ∈ P.filledBand r) → ∀ O : Set N, IsOpen O →
      closure {y ∈ P.edge | ι y ∉ Q.edge} ⊆ O →
      (∀ y ∈ O, y ∈ P.edge → y ∉ P.filledBand r → φ y = -1) →
      ∃ (P₁ : Piece N) (φ₁ : N → ℂ) (Q₁ : Piece M) (ψ₁ : M → ℂ) (D : N → ℝ),
        P.IsMovedSheet φ P₁ φ₁ ∧ P₁.IsMovedSheet φ₁ P φ ∧ (P.IsNormal φ → P₁.IsNormal φ₁) ∧
        IsStraightCap ι γ P₁ φ₁ Q₁ ψ₁ ∧ Q.HasSameSets Q₁ ∧
        eulerCharacteristic ↥(Q₁.sheet ψ₁) = eulerCharacteristic ↥(P₁.sheet φ₁) + k ∧
        ContinuousOn D P.side ∧ (∀ y ∈ P.side, φ₁ y = φ y * (Circle.exp (D y) : ℂ)) ∧
        (∀ y ∈ P.edge, y ∉ P.filledBand r → D y = 0) ∧
        ∀ y ∈ Q.edge, y ∉ ι '' P.side → ψ₁ y = -1 := by
  obtain ⟨x, hx⟩ := hf.nonempty
  obtain ⟨e, τ, E, hH, hC, hcov, hxE⟩ : ∃ (e : ℂ × ℝ → M) (τ : ℝ → ℝ)
      (E : OpenPartialHomeomorph (ℂ × ℝ) N), IsHandleChart ι γ P Q x e τ ∧ IsCollarChart ι P x e E ∧
      (∀ y ∈ Q.side \ ι '' P.side, y ∈ e '' handleBox) ∧
      P.filled ⊆ E '' (sphere 0 1 ×ˢ {0}) := by
    obtain ⟨e, τ, E, hch, hconst, -, hcov⟩ := hQ.exists_collarCharts
    have hall : ∀ y ∈ P.filled, y ∈ connectedComponentIn P.filled x := fun y hy =>
      hf.isPreconnected.subset_connectedComponentIn hx subset_rfl hy
    refine ⟨e x, τ x, E x, (hch x hx).1, (hch x hx).2, fun y hy => ?_,
      fun y hy => (hch x hx).2.circle.ge (hall y hy)⟩
    obtain ⟨z, hz, h⟩ := hcov y hy
    rwa [(hconst x hx z (hall z hz)).1] at h
  obtain ⟨η, hη, hS⟩ := hC.exists_deriv_sign_pos
  obtain ⟨a₀, ha₀, b₀, hb₀, hends⟩ := hH.isHandleProfile.exists_ends
  obtain ⟨r', hr', hB, hfar, hin⟩ := exists_bandWidth hC hxE hη hS (a := (a₀ - 2) / 2)
    (b := (b₀ + 2) / 2) (by linarith [ha₀.1]) (by linarith [hb₀.2])
  refine ⟨r' / 2, ⟨half_pos hr'.1, by linarith [hr'.2]⟩, fun r hr φ θ k hk hφ hmono hcont hl hu hφθ
    hpar O hO hAO hout => ?_⟩
  have hr0 : 0 < r := hr.1
  have hrr' : r < r' := by linarith [hr.2]
  obtain ⟨a, ha, b, hb, hab⟩ := exists_annulus_subset hC hH ha₀ hb₀ hends hO hAO
    (a₁ := (a₀ - 2) / 2) (b₁ := (b₀ + 2) / 2) (by linarith [ha₀.1]) (by linarith [hb₀.2])
  have haI : a ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith [ha.1, ha₀.1], by linarith [ha.2, ha₀.2]⟩
  have hbI : b ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [hb.1, hb₀.1], by linarith [hb.2, hb₀.2]⟩
  have hcyl : ∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Ioo a b, (w, t) ∈ E.source ∧ E (w, t) ∈ P.edge :=
    fun w hw t ht => by
    have hp := hC.mem_source_of_norm_eq_one (p := (w, t)) hw ⟨haI.1.trans ht.1, ht.2.trans hbI.2⟩
    exact ⟨hp, (hC.mem_edge _ hp).2 hw⟩
  have hfar' : ∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Ioo a b, η ≤ |t| → r < |P.sign (E (w, t))| :=
    fun w hw t ht h => hrr'.trans (hfar w hw t ⟨ha.1.le.trans ht.1.le, ht.2.le.trans hb.2.le⟩ h)
  have hηab : Ioo (-η) η ⊆ Ioo a b := Ioo_subset_Ioo (by linarith [haI.2, hη.2])
    (by linarith [hbI.1, hη.2])
  set A := E '' (sphere 0 1 ×ˢ Ioo (-η) η)
  have hBA : P.filledBand r ⊆ A := (filledBand_mono hrr'.le).trans hB
  -- off the band the sheet is minus one on the annulus
  have hW : ∀ y ∈ E '' (sphere 0 1 ×ˢ Ioo a b), y ∉ P.filledBand r →
      φ y = -1 ∧ r < |P.sign y| := by
    rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩ hy
    have hw := mem_sphere_zero_iff_norm.1 hw
    refine ⟨hout _ (hab w hw t ht) (hcyl w hw t ht).2 hy, not_le.1 fun h => hy ?_⟩
    exact hin r hr0.le w hw t (not_lt.1 fun h' => (hfar' w hw t ht h'.le).not_ge h) h
  obtain ⟨g, hg, hφg⟩ := exists_climbAngle hφ hx hr0 (by linarith [hr.2, hr'.2]) hmono hcont hl hu
    hφθ hW ((filledBand_mono (by linarith [hr.2])).trans
      (hB.trans (image_mono (Set.prod_mono le_rfl hηab))))
  -- the turn
  obtain ⟨a', ha'⟩ := exists_between ha.2
  obtain ⟨b', hb'⟩ := exists_between hb.1
  obtain ⟨α, hα, hαl, hαu, c₀, hc₀, hturn⟩ := exists_capTurn hC (fun y hy => by
    obtain ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩ := hxE hy
    obtain rfl : t = 0 := ht
    exact ⟨w, mem_sphere_zero_iff_norm.1 hw, rfl⟩) hφ hη hS hr0 hg hk haI hbI hfar'
      (fun w hw t ht => hφg _ (mem_image_of_mem E ⟨mem_sphere_zero_iff_norm.2 hw, ht⟩))
      ⟨ha'.1, ha'.2.trans ha₀.2⟩ ⟨hb₀.1.trans hb'.1, hb'.2⟩
  obtain ⟨c₁, hc₁, hlevel⟩ := exists_levelChange (a := a') (b := b')
    ⟨haI.1.trans ha'.1, ha'.2.trans ha₀.2⟩ ⟨hb₀.1.trans hb'.1, hb'.2.trans hbI.2⟩
  obtain ⟨c, hc, hcc₀, hcc₁, hcη⟩ : ∃ c > 0, c ≤ c₀ ∧ c ≤ c₁ ∧ c ≤ η :=
    ⟨min c₀ (min c₁ η), lt_min hc₀ (lt_min hc₁ hη.1), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨φ₁, F, ρ, hρ, hmv, hmv', hF, hφF, hFe, hoff, hlev⟩ := hturn c ⟨hc, hcc₀⟩
  obtain ⟨μ, hμ, hμd, hμm, hμc, h2', h1', h1, h2⟩ := hlevel c ⟨hc, hcc₁⟩
  have hφ₁ := hmv.isSheet
  have hχ : ∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Icc a' b', φ₁ (E (w, t)) = Circle.exp (α (t / c)) :=
    fun w hw t ht => hlev (w, t) (hcyl w hw t ⟨ha'.1.trans_le ht.1, ht.2.trans_lt hb'.2⟩).1 hw.ge
      (hw.trans_lt (by linarith)) ht
  have hηab' : Icc (-η) η ⊆ Ioo a' b' := Icc_subset_Ioo (by linarith [ha'.2, ha₀.2, hη.2])
    (by linarith [hb'.1, hb₀.1, hη.2])
  have hα1 : ∀ t, η ≤ |t| → (Circle.exp (α (t / c)) : ℂ) = -1 := fun t ht => by
    rcases le_abs.1 (hcη.trans ht) with h | h
    · rw [hα.eq_of_ge _ (by rw [le_div_iff₀ hc]; linarith), hαu, exp_add_turns]
    · rw [hα.eq_of_le _ (by rw [div_le_iff₀ hc]; linarith), hαl, Circle.coe_exp,
        Complex.exp_pi_mul_I]
  -- the circles off the annulus are those of the sheet
  have hvalA : ∀ y ∈ P.edge, y ∉ A → φ₁ y = φ y := fun y hy hyA => by
    have h0 : F y = 0 := by_contra fun h => by
      obtain ⟨w, t, hw, ht, -, rfl⟩ := hFe y hy h
      exact hyA ⟨(w, t), ⟨mem_sphere_zero_iff_norm.2 hw, abs_lt.1 ht⟩, rfl⟩
    rw [hφF y (Piece.edge_subset_side hy), h0, Circle.exp_zero, Circle.coe_one, mul_one]
  have hneA : ∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Ioo a b, η ≤ |t| → φ (E (w, t)) = -1 := fun w hw t ht h =>
    (hW _ (mem_image_of_mem E ⟨mem_sphere_zero_iff_norm.2 hw, ht⟩) fun hb =>
      (filledBand_subset_band hb).2.not_gt (hfar' w hw t ht h)).1
  have hT : P.rim φ₁ \ A = P.rim φ \ A := Set.ext fun y =>
    ⟨fun hy => ⟨⟨hy.1.1, (hvalA y hy.1.1 hy.2).symm.trans hy.1.2⟩, hy.2⟩,
      fun hy => ⟨⟨hy.1.1, (hvalA y hy.1.1 hy.2).trans hy.1.2⟩, hy.2⟩⟩
  have hTc : Chartwise.IsClopenPart (P.rim φ \ A) (P.rim φ) := isClopenPart_diff hC
    (by linarith [hη.2]) hφ.contMDiff.continuous fun w hw t ht => by
      have := hηab' (abs_le.1 ht.le)
      rw [hneA w hw t ⟨ha'.1.trans this.1, this.2.trans hb'.2⟩ ht.ge]
      norm_num
  have hTc₁ : Chartwise.IsClopenPart (P.rim φ₁ \ A) (P.rim φ₁) := isClopenPart_diff hC
    (by linarith [hη.2]) hφ₁.contMDiff.continuous fun w hw t ht => by
      rw [hχ w hw t (Ioo_subset_Icc_self (hηab' (abs_le.1 ht.le))), hα1 t ht.ge]
      norm_num
  have hpar₁ : ∀ y ∈ P.rim φ₁, P.IsParallelToFilled φ₁ y ↔ y ∈ A := fun y hy => by
    refine ⟨fun hp => by_contra fun hyA => hyA (hBA (hpar y ?_)), ?_⟩
    · exact isParallelToFilled_of_isClopenPart hTc₁ (hT ▸ hTc) ⟨hy, hyA⟩ hp
    · rintro ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
      exact isParallelToFilled_of_level hC hα hc (by linarith [hη.2]) (fun v hv t ht =>
        hχ v hv t (Ioo_subset_Icc_self (hηab' (Ioo_subset_Icc_self ht))))
          (mem_sphere_zero_iff_norm.1 hw) hs hy
  have hpar₀ : ∀ y ∈ P.rim φ, P.IsParallelToFilled φ y ↔ y ∈ A := fun y hy => by
    refine ⟨fun hp => hBA (hpar y hp), fun hyA => ?_⟩
    obtain ⟨z, hz, hyz⟩ : y ∈ P.filledBand r := by_contra fun h => by
      have := (hW y (image_mono (Set.prod_mono le_rfl hηab) hyA) h).1.symm.trans hy.2
      norm_num at this
    exact hφ.isParallelToFilled_of_mem_band hz hr0 (by linarith [hr'.2]) hmono hcont
      (ne_one_of_coe_eq (by rw [hl, Circle.coe_exp, Complex.exp_pi_mul_I]))
      (ne_one_of_coe_eq (by rw [hu, exp_add_turns])) (fun u hu => hφθ u ⟨z, hz, hu⟩) hy hyz
  -- the cap
  obtain ⟨P₁, Q₁, ψ₁, hs, hband, hcap, hQ₁⟩ := exists_cap_of_levels hQ hx hf hC hH hcov ha₀ hb₀
    hends hφ₁ hα (a := a') (b := b') ⟨haI.1.trans ha'.1, ha'.2⟩ ⟨hb'.1, hb'.2.trans hbI.2⟩ hc hμ hμd
    hμm hμc h2' h1' h1 h2 hρ hlev fun y hy => (hpar₁ y hy).trans ⟨by
      rintro ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
      exact ⟨w, t, mem_sphere_zero_iff_norm.1 hw, hηab' (Ioo_subset_Icc_self ht), rfl⟩, by
      rintro ⟨w, t, hw, ht, rfl⟩
      refine ⟨(w, t), ⟨mem_sphere_zero_iff_norm.2 hw, abs_lt.1 (not_le.1 fun h => ?_)⟩, rfl⟩
      have := (hα1 t h).symm.trans ((hχ w hw t (Ioo_subset_Icc_self ht)).symm.trans hy.2)
      norm_num at this⟩
  obtain ⟨hk', hnew⟩ := eulerCharacteristic_sheet_of_levels hN hf hC hH ha₀ hb₀ hends hs hQ₁ hcap hα
    hαl hαu hc (hcη.trans hη.2) fun t ht =>
      hχ 1 norm_one t ⟨ha'.2.le.trans ht.1, ht.2.trans hb'.1.le⟩
  refine ⟨P₁, φ₁, Q₁, ψ₁, F, hmv.trans (.of_path hs (.const hφ₁) (F := 0) continuousOn_const
    fun y _ => by simp), .trans (.of_path hs.symm (.const (hs.isSheet hφ₁)) (F := 0)
      continuousOn_const fun y _ => by simp) hmv', fun hn => ?_, hcap, hQ₁, hk', hF, hφF,
    fun y hy hyB => by_contra fun h => hyB ?_, hnew⟩
  · refine hn.of_diffeomorph hφ (Ψ := Diffeomorph.refl (𝓡 3) N ∞)
      ⟨hs.side_eq, hs.rPlus_eq, hs.rMinus_eq, hs.filled_eq⟩ (hs.isSheet hφ₁) hband
      (Set.ext fun y => ?_) fun y hy hnp => ?_
    · rw [hs.rim_eq]
      refine .trans ⟨fun hy => ⟨hy.1, fun h => hy.2 (hs.isParallelToFilled ((hpar₁ y hy.1).2 h))⟩,
        fun hy => ⟨hy.1, fun h => hy.2 ((hpar₁ y hy.1).1 (hs.isParallelToFilled_iff.1 h))⟩⟩
        ((Set.ext_iff.1 hT y).trans ⟨fun hy => ⟨hy.1, fun h => hy.2 ((hpar₀ y hy.1).1 h)⟩,
          fun hy => ⟨hy.1, fun h => hy.2 ((hpar₀ y hy.1).2 h)⟩⟩)
    · rw [hs.rim_eq] at hy
      have hyA : y ∉ A := fun h => hnp (hs.isParallelToFilled ((hpar₁ y hy).2 h))
      refine hoff y hy.1 ?_
      rintro ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
      have hw1 := mem_sphere_zero_iff_norm.1 hw
      have hηt : η ≤ |t| := not_lt.1 fun h => hyA ⟨(w, t), ⟨hw, abs_lt.1 h⟩, rfl⟩
      have h1 := (hneA w hw1 t ht hηt).symm.trans ((hvalA _ hy.1 hyA).symm.trans hy.2)
      norm_num at h1
  · obtain ⟨w, t, hw, ht, hr, rfl⟩ := hFe y hy h
    exact hin r hr0.le w hw t ht.le hr.le

end FurtherTheorems.ZeroSurgery
