/-
Gluing keeps webs tight.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.Cut
import Canon.Lemmas.FurtherProofs.TightWeb.Innermost
import Canon.Lemmas.FurtherProofs.TightWeb.Off
import Canon.Lemmas.FurtherProofs.TightWeb.SphereBox

/-!
# Glued webs are tight

A smooth sphere in the new manifold is made vertical over circles of a glued sphere.  An innermost
disc of the sphere is off the web, so its rim bounds a disc off the web in the glued sphere, and
the sphere is cut along discs there until it is off the glued sphere.

## Main results

* `FurtherProofs.TightWeb.IsGluing.isTight`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace Space N]
  [TopologicalSpace N'] [ChartedSpace Space N'] {K V : Set N} {K' V' : Set N'}
  {b : Bool → Space → N} {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'}

/-- One of the circles in which a vertical sphere meets a glued sphere bounds a disc off the web in
the glued sphere, when the old web is tight. -/
theorem IsGluing.exists_disjoint_disc [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N'] (h : IsGluing K V K' V' b A q) (hK : IsClosed K) (ht : IsTight K V) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 2) {C : CircleBox N'}
    (hS : ∀ p ∈ C.chart.source, p.1 ∈ ball 0 1 →
      (C.chart p ∈ q '' (b false '' sphere 0 ρ) ↔ p.2 = 0)) {v : Space}
    (hv : v ∈ tripod ∩ sphere 0 ρ) (hvC : q (b false v) ∉ C.chart.target) {Z : Set N'}
    (hZ : Port.IsLevelSphere Z) (hZK : MeetsOnce K' (V' ∪ q '' (b false '' sphere 0 ρ)) Z)
    (hZS : Disjoint Z (q '' (b false '' sphere 0 ρ) \ C.chart '' ball 0 1 ×ˢ {0}))
    {J : Finset (Fin C.numCircles)} {w : ℝ} (hJ : C.IsVertical Z J w) (hne : J.Nonempty) :
    ∃ j ∈ J, Disjoint (C.disc j) K' := by
  set S := q '' (b false '' sphere 0 ρ)
  obtain ⟨hw, hwC, hV⟩ := hJ
  have hb (j) {z : ℂ} (hz : ‖z‖ ≤ 1) : C.circle j z ∈ ball 0 1 :=
    C.circle_subset j (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz))
  have hsrc (j) {z : ℂ} (hz : ‖z‖ ≤ 1) {t : ℝ} (ht0 : 0 ≤ t) (htw : t ≤ w) :
      (C.circle j z, t) ∈ C.chart.source :=
    C.box_subset ⟨ball_subset_closedBall (hb j hz), by linarith, by linarith⟩
  -- the circles
  let γ : Fin C.numCircles → Circle → N' := fun j θ => C.chart (C.circle j θ, 0)
  have hγ (j) : Continuous (γ j) := C.chart.continuousOn.comp_continuous
    (((C.circle j).continuous.comp continuous_subtype_val).prodMk continuous_const) fun θ =>
      hsrc j θ.norm_coe.le le_rfl hw.le
  have hi (j) : Injective (γ j) := fun θ θ' e => Subtype.ext ((C.circle j).injective
    (congrArg Prod.fst (C.chart.injOn (hsrc j θ.norm_coe.le le_rfl hw.le)
      (hsrc j θ'.norm_coe.le le_rfl hw.le) e)))
  have hsph (j) (θ : Circle) : C.circle j θ ∈ C.circle j '' sphere 0 1 :=
    mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 θ.norm_coe)
  have hγZ : ∀ j ∈ J, range (γ j) ⊆ Z := by
    rintro j hj _ ⟨θ, rfl⟩
    exact (hV _ (ball_subset_closedBall (hb j θ.norm_coe.le)) 0 ⟨by linarith, hw.le⟩).2
      ⟨j, hj, hsph j θ⟩
  have hγS (j θ) : γ j θ ∈ S :=
    (hS _ (hsrc j θ.norm_coe.le le_rfl hw.le) (hb j θ.norm_coe.le)).2 rfl
  have hd : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → Disjoint (range (γ j)) (range (γ k)) := by
    refine fun j _ k _ hjk => disjoint_left.2 ?_
    rintro _ ⟨θ, rfl⟩ ⟨θ', e⟩
    have e' : C.circle k θ' = C.circle j θ := congrArg Prod.fst (C.chart.injOn
      (hsrc k θ'.norm_coe.le le_rfl hw.le) (hsrc j θ.norm_coe.le le_rfl hw.le) e)
    exact disjoint_left.1 (C.disjoint_circle hjk) (hsph j θ) (e' ▸ hsph k θ')
  -- a point off the circles
  obtain ⟨x, hxZ, hx, hxK⟩ : ∃ x ∈ Z, (∀ j ∈ J, x ∉ range (γ j)) ∧ ∀ y ∈ Z, y ∈ K' → y = x := by
    rcases hZK with hZK | ⟨x, hxV, hxK, -⟩
    · obtain ⟨j, hj⟩ := hne
      refine ⟨C.chart (C.circle j 1, w), ?_, ?_,
        fun y hy hyK => absurd hyK (disjoint_left.1 hZK hy)⟩
      · exact (hV _ (ball_subset_closedBall (hb j norm_one.le)) w ⟨by linarith, le_rfl⟩).2
          ⟨j, hj, hsph j 1⟩
      · rintro k - ⟨θ, hθ⟩
        exact hw.ne (congrArg Prod.snd (C.chart.injOn (hsrc k θ.norm_coe.le le_rfl hw.le)
          (hsrc j norm_one.le hw.le le_rfl) hθ))
    · exact ⟨x, (hxK.superset rfl).1, fun k _ ⟨θ, hθ⟩ => hxV (.inr (hθ ▸ hγS k θ)),
        fun y hy hyK => hxK.subset ⟨hy, hyK⟩⟩
  obtain ⟨j, hj, φ, hφ, hφZ, hφγ, hxφ, hφd⟩ := exists_innermost_disc hZ.nonempty_homeomorph hne
    (fun j _ => hγ j) (fun j _ => hi j) hγZ hd hxZ hx
  have hφK : Disjoint (range φ) K' :=
    disjoint_left.2 fun y hy hyK => hxφ (hxK y (hφZ hy) hyK ▸ hy)
  have hγφ : range (γ j) ⊆ range φ := hφγ ▸ image_subset_range _ _
  have hrim : ∀ p, φ p ∈ S ↔ ‖p.1‖ = 1 := by
    refine fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · have hpZ := hφZ (mem_range_self p)
      obtain ⟨⟨c, t⟩, ⟨hc, ht0 : t = 0⟩, hcp⟩ :=
        not_not.1 fun hpC => disjoint_left.1 hZS hpZ ⟨hp, hpC⟩
      subst ht0
      rw [← hcp] at hpZ
      obtain ⟨k, hk, z, hz, rfl⟩ := (hV c (ball_subset_closedBall hc) 0 ⟨by linarith, hw.le⟩).1 hpZ
      have hpk : φ p ∈ range (γ k) := ⟨⟨z, hz⟩, hcp⟩
      obtain rfl : k = j := by_contra fun hkj =>
        disjoint_left.1 (hφd k hk hkj) (mem_range_self p) hpk
      obtain ⟨p', hp', hpp⟩ := hφγ.superset hpk
      exact hφ.injective hpp ▸ hp'
    · obtain ⟨θ, hθ⟩ := hφγ.subset ⟨p, hp, rfl⟩
      exact hθ ▸ hγS j θ
  have htr : ∀ p : Port.planeDisc, ‖p.1‖ = 1 → AreTransverseAt S Z (φ p) := fun p hp => by
    obtain ⟨θ, hθ⟩ := hφγ.subset ⟨p, hp, rfl⟩
    exact hθ ▸ CircleBox.IsVertical.areTransverseAt ⟨hw, hwC, hV⟩ hS hj θ.norm_coe
  refine ⟨j, hj, disjoint_left.2 ?_⟩
  rintro _ ⟨⟨c, t⟩, ⟨hc, ht0 : t = 0⟩, rfl⟩ hcK
  subst ht0
  have hDs : (C.circle j '' closedBall 0 1) ×ˢ Icc (-w) w ⊆ C.chart.source := fun p hp =>
    C.box_subset ⟨ball_subset_closedBall (C.circle_subset j hp.1), by linarith [hp.2.1],
      by linarith [hp.2.2]⟩
  have hw0 : (0 : ℝ) ∈ Icc (-w) w := ⟨by linarith, hw.le⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, huc⟩ := (hS (c, 0) (hDs ⟨hc, hw0⟩) (C.circle_subset j hc)).2 rfl
  obtain ⟨τ, -, -, hτs, hτ, -⟩ := h.exists_shellChart
  have hρs : sphere (0 : Space) ρ ⊆ τ.source := fun z hz =>
    hτs.superset (mem_preimage.2 (mem_sphere_zero_iff_norm.1 hz ▸ hρ))
  have hut : u ∈ tripod := by
    rw [← huc, h.mem_web _ ((h.mem_outside_iff _ _).2 (hτs.subset (hρs hu)).1)] at hcK
    exact (h.isConeChart false).preimage_web.subset hcK
  have hjoin := ((h.joinedIn_of_disc hK ht hρ hZ hφ hφZ hφK hrim htr ⟨hut, hu⟩
    hv).map_continuousOn (τ.continuousOn.mono fun z hz => hρs hz.1)).mono (V := S \ range φ) (by
      rintro _ ⟨z, ⟨hz, hzφ⟩, rfl⟩
      exact hτ z ▸ ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hzφ⟩)
  rw [hτ, hτ, huc] at hjoin
  -- the path does not leave the disc
  set D : Set N' := C.chart '' (C.circle j '' closedBall 0 1) ×ˢ Icc (-w) w
  set E : Set N' := C.chart '' (C.circle j '' ball 0 1) ×ˢ Ioo (-w) w
  have hEs := prod_mono (image_mono (f := C.circle j) (ball_subset_closedBall (x := 0) (ε := 1)))
    (Ioo_subset_Icc_self (a := -w) (b := w))
  have hE : IsOpen E := C.chart.isOpen_image_of_subset_source
    (((C.circle j).toHomeomorph.isOpenMap _ isOpen_ball).prod isOpen_Ioo) (hEs.trans hDs)
  have hD : closure E ⊆ D := closure_minimal (image_mono hEs)
    ((((isCompact_closedBall 0 1).image (C.circle j).continuous).prod
      isCompact_Icc).image_of_continuousOn (C.chart.continuousOn.mono hDs)).isClosed
  have hDE : ∀ y ∈ D, y ∈ S \ range φ → y ∈ E := by
    rintro _ ⟨⟨_, t⟩, ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩ ⟨hyS, hyφ⟩
    obtain rfl : t = 0 := (hS _ (hDs ⟨⟨z, hz, rfl⟩, ht⟩)
      (C.circle_subset j (mem_image_of_mem _ hz))).1 hyS
    refine ⟨(C.circle j z, 0), ⟨⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne
      fun hz1 => hyφ (hγφ ⟨⟨z, mem_sphere_zero_iff_norm.2 hz1⟩, rfl⟩)), rfl⟩, by linarith, hw⟩, rfl⟩
  obtain ⟨p, hp, hpv⟩ := (isPreconnected_range
    hjoin.somePath.continuous).subset_of_closure_inter_subset hE
      ⟨_, ⟨0, hjoin.somePath.source⟩, hDE _ ⟨(c, 0), ⟨hc, hw0⟩, rfl⟩ hjoin.source_mem⟩
      (fun y ⟨hy, t, hty⟩ => hDE y (hD hy) (hty ▸ hjoin.somePath_mem t)) ⟨1, hjoin.somePath.target⟩
  exact hvC (hpv ▸ C.chart.map_source (hDs (hEs hp)))

/-- **The glued web is tight** when the old one is. -/
theorem IsGluing.isTight [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [T2Space N']
    [IsManifold (𝓡 3) ∞ N'] (h : IsGluing K V K' V' b A q) (hK : IsClosed K) (hK' : IsClosed K')
    (ht : IsTight K V) : IsTight K' V' := by
  have key (Z : Set N') (hZ : Port.IsLevelSphere Z) (hZK : MeetsOnce K' V' Z) :
      Disjoint Z K' ∧ Port.BoundsSmoothBallIn K'ᶜ Z := by
    obtain ⟨ρ, hρ, C, w, hJ, hZK, hZS, hS, v, hv, hvC⟩ := h.exists_circleBox hZ hZK
    refine boundsSmoothBallIn_of_isVertical hK' C (disjoint_left.2 ?_) (fun Z hZ hZK hZS hZC => ?_)
      (fun Z J w hZ hZK hZS hJ hne => h.exists_disjoint_disc hK ht hρ hS hv hvC hZ hZK hZS hJ hne)
      hZ hZK hZS hJ
    · rintro _ ⟨hy, hyC⟩ ⟨p, hp, rfl⟩
      exact hyC ⟨p, ⟨hp.1, (hS p (C.box_subset ⟨ball_subset_closedBall hp.1, hp.2⟩) hp.1).1 hy⟩,
        rfl⟩
    · refine h.boundsSmoothBallIn_of_disjoint ht hρ hZ
        (hZK.imp_right fun ⟨x, hx, hxK⟩ => ⟨x, fun hxV => hx (.inl hxV), hxK⟩)
        (disjoint_left.2 fun y hy hyS => disjoint_left.1 hZS hy ⟨hyS, fun hyC => ?_⟩)
      exact disjoint_left.1 hZC hy (image_mono (prod_mono ball_subset_closedBall subset_rfl) hyC)
  exact ⟨fun Z hZ hd => (key Z hZ (.inl hd)).2, fun Z hZ x hxV hxK hc =>
    disjoint_left.1 (key Z hZ (.inr ⟨x, hxV, hxK, hc⟩)).1 (hxK.superset rfl).1
      (hxK.superset rfl).2⟩

end FurtherProofs.TightWeb
