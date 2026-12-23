/-
Cutting spheres along the discs of a box.
-/
import Canon.Lemmas.Port.Manifold.Chartwise.BallUnion
import Canon.Lemmas.FurtherProofs.TightWeb.Basic
import Canon.Lemmas.FurtherProofs.TightWeb.Box

/-!
# Cutting spheres along the discs of a box

A level sphere that is vertical over circles of a box, one of which bounds a disc off a closed set
`K`, is cut along an innermost such disc into two spheres with fewer circles.  If the spheres
without circles bound balls off `K`, so do all.

## Main results

* `FurtherProofs.TightWeb.CircleBox.IsVertical.exists_halves`: the two spheres.
* `FurtherProofs.TightWeb.boundsSmoothBallIn_of_isVertical`: the balls.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]

/-- A crossing depends on the surface near the point only. -/
theorem CrossesAt.congr {K Z Z' : Set N} {x : N} (h : CrossesAt K Z x)
    (hZ : ∀ᶠ y in 𝓝 x, y ∈ Z' ↔ y ∈ Z) : CrossesAt K Z' x := by
  obtain ⟨φ, hx, h0, hφ, hφ', h⟩ := h
  obtain ⟨W, hWZ, hW, hxW⟩ := eventually_nhds_iff.1 hZ
  exact ⟨φ.restrOpen W hW, ⟨hx, hxW⟩, h0, hφ.mono inter_subset_left, hφ'.mono inter_subset_left,
    fun y hy => ⟨(h y hy.1).1, (hWZ y hy.2).trans (h y hy.1).2⟩⟩

/-- Among the circles of a box whose discs are off a set there is an innermost one. -/
theorem CircleBox.exists_innermost (C : CircleBox N) {K : Set N} {J : Finset (Fin C.numCircles)}
    (h : ∃ j ∈ J, Disjoint (C.disc j) K) :
    ∃ j ∈ J, Disjoint (C.disc j) K ∧ ∀ k ∈ J, k ≠ j →
      Disjoint (C.circle k '' sphere 0 1) (C.circle j '' closedBall 0 1) := by
  classical
  let inside (j : Fin C.numCircles) : Finset (Fin C.numCircles) :=
    {k ∈ J | C.circle k '' sphere 0 1 ⊆ C.circle j '' ball 0 1}
  obtain ⟨i, hi, hiK⟩ := h
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image {j ∈ J | Disjoint (C.disc j) K}
    (fun j => (inside j).card) ⟨i, Finset.mem_filter.2 ⟨hi, hiK⟩⟩
  obtain ⟨hj, hjK⟩ := Finset.mem_filter.1 hj
  refine ⟨j, hj, hjK, fun k hk hkj => ?_⟩
  rcases Port.Alexander.subset_disc_or_compl (C.circle j)
    ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).image (C.circle k)
      (C.circle k).continuous.continuousOn) (C.disjoint_circle hkj) with h | h
  · have h1 := (image_mono ball_subset_closedBall).trans (Port.Alexander.closedDisc_subset_disc h)
    refine absurd (hmin k (Finset.mem_filter.2 ⟨hk, hjK.mono_left (image_mono (prod_mono
      ((Port.Alexander.closedDisc_subset_disc h).trans (image_mono ball_subset_closedBall))
        subset_rfl))⟩)) (not_le.2 (Finset.card_lt_card ⟨fun l hl => ?_, fun h2 => ?_⟩))
    · rw [Finset.mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.trans h1⟩
    · have h3 := (Finset.mem_filter.1 (h2 (Finset.mem_filter.2 ⟨hk, h⟩))).2
      exact Port.Alexander.not_subset_disc_both h3 h3
  · exact ((disjoint_image_iff (C.circle j).injective).2 disjoint_compl_left).mono_left h

variable [T2Space N]

/-- **Cutting a sphere** along an innermost disc of a box, near the disc. -/
theorem CircleBox.IsVertical.exists_halves {C : CircleBox N} {Z : Set N}
    {J : Finset (Fin C.numCircles)} {w : ℝ} (hJ : C.IsVertical Z J w) (hZ : Port.IsLevelSphere Z)
    {j : Fin C.numCircles} (hj : j ∈ J) (hoff : ∀ k ∈ J, k ≠ j →
      Disjoint (C.circle k '' sphere 0 1) (C.circle j '' closedBall 0 1)) {G : Set N}
    (hG : IsOpen G) (hjG : C.disc j ⊆ G) :
    ∃ (B : Set N) (Y : Bool → Set N), IsClosed B ∧ B ⊆ G ∧
      B ⊆ C.chart '' ball 0 1 ×ˢ Icc (-C.width) C.width ∧ Z ⊆ (⋃ i, Y i) ∪ B ∧
      (∀ i, Port.IsLevelSphere (Y i) ∧ Y i ⊆ Z ∪ B ∧
        (∀ x ∈ Y i, x ∉ B → ∀ᶠ y in 𝓝 x, y ∈ Y i ↔ y ∈ Z) ∧
        ∃ J' ⊂ J, ∃ w', C.IsVertical (Y i) J' w') ∧
      ∀ O, IsOpen O → B ⊆ O → (∀ i, Port.BoundsSmoothBallIn O (Y i)) →
        Port.BoundsSmoothBallIn O Z := by
  classical
  set ψ := C.circle
  obtain ⟨hw, hwC, hV⟩ := hJ
  -- the box of the circle
  let Ω : Set (ℂ × ℝ) := {p | (ψ j p.1, p.2) ∈ C.chart.source ∩ C.chart ⁻¹' G}
  have hψc (k) : Continuous (ψ k) := (ψ k).continuous
  have hΩ : IsOpen Ω := (C.chart.isOpen_inter_preimage hG).preimage (by fun_prop)
  obtain ⟨u, v, hu, hv, hBu, h0v, huv⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 1)
    (isCompact_singleton (x := (0 : ℝ))) hΩ fun p hp => by
      obtain ⟨p₁, p₂⟩ := p
      obtain ⟨h1, rfl : p₂ = 0⟩ := hp
      have h2 := mem_image_of_mem (ψ j) h1
      exact ⟨C.box_subset ⟨ball_subset_closedBall (C.circle_subset j h2), by
        linarith [C.width_pos], C.width_pos.le⟩, hjG ⟨_, ⟨h2, mem_singleton 0⟩, rfl⟩⟩
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  set O : Set ℂ := u ∩ ψ j ⁻¹' (ball 0 1 \ ⋃ k ∈ J.erase j, ψ k '' sphere 0 1)
  have hO : IsOpen O := hu.inter ((isOpen_ball.sdiff ((Finset.finite_toSet _).isClosed_biUnion
    fun k _ => ((isCompact_sphere 0 1).image (ψ k).continuous).isClosed)).preimage
      (ψ j).continuous)
  have hBO : closedBall (0 : ℂ) 1 ⊆ O := fun x hx => by
    refine ⟨hBu hx, C.circle_subset j (mem_image_of_mem _ hx), ?_⟩
    simp only [mem_iUnion, Finset.mem_erase, exists_prop, not_exists, not_and, and_imp]
    exact fun k hkj hk h => disjoint_left.1 (hoff k hk hkj) h (mem_image_of_mem _ hx)
  obtain ⟨ε, hε, hεO⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hO hBO
  rw [cthickening_closedBall hε.le zero_le_one, add_comm] at hεO
  obtain ⟨τ, hτ, hτw, hτδ⟩ : ∃ τ, 0 < τ ∧ 5 * τ < w ∧ 5 * τ < δ :=
    ⟨min w δ / 6, by positivity, by linarith [min_le_left w δ, lt_min hw hδ],
      by linarith [min_le_right w δ, lt_min hw hδ]⟩
  let σ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    ⟨⟨fun p => (ψ j p.1, τ * p.2), fun p => ((ψ j).symm p.1, p.2 / τ),
      fun p => by simp [hτ.ne'], fun p => by simp [mul_div_cancel₀ _ hτ.ne']⟩,
      (((ψ j).contDiff.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contMDiff,
      (((ψ j).symm.contDiff.comp contDiff_fst).prodMk (contDiff_snd.div_const _)).contMDiff⟩
  let κ : OpenPartialHomeomorph (ℂ × ℝ) N :=
    σ.toHomeomorph.toOpenPartialHomeomorph.trans C.chart
  have hσ (p) (hp : p ∈ Port.Alexander.cutBox ε) : (σ p).1 ∈ ball (0 : ℂ) 1 ∧
      |(σ p).2| < min w δ := by
    refine ⟨(hεO hp.1).2.1, ?_⟩
    change |τ * p.2| < _
    rw [abs_mul, abs_of_pos hτ, mul_comm]
    exact (mul_le_mul_of_nonneg_right (abs_le.2 hp.2) hτ.le).trans_lt (lt_min hτw hτδ)
  have hσw (p) (hp : p ∈ Port.Alexander.cutBox ε) : (σ p).2 ∈ Icc (-w) w :=
    abs_le.1 ((hσ p hp).2.le.trans (min_le_left w δ))
  have hsrc {x : ℂ} {z : ℝ} (hx : x ∈ closedBall 0 1) (hz : z ∈ Icc (-w) w) :
      (x, z) ∈ C.chart.source := C.box_subset ⟨hx, by linarith [hz.1], by linarith [hz.2]⟩
  have hσC (p) (hp : p ∈ Port.Alexander.cutBox ε) : σ p ∈ C.chart.source :=
    hsrc (ball_subset_closedBall (hσ p hp).1) (hσw p hp)
  have hbox : Port.Alexander.cutBox ε ⊆ κ.source := fun p hp => ⟨mem_univ _, hσC p hp⟩
  have hκ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ κ.source :=
    (C.smooth.comp σ.contDiff.contMDiff.contMDiffOn fun p hp => hp.2).congr fun p _ => rfl
  have hκ' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ κ.symm κ.target :=
    (σ.symm.contDiff.contMDiff.comp_contMDiffOn (C.smooth_symm.mono fun y hy => hy.1)).congr
      fun p _ => rfl
  have hcyl : ∀ p ∈ Port.Alexander.cutBox ε, κ p ∈ Z ↔ ‖p.1‖ = 1 := fun p hp => by
    refine (hV (σ p).1 (ball_subset_closedBall (hσ p hp).1) (σ p).2 (hσw p hp)).trans
      ⟨?_, fun h => ⟨j, hj, mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h)⟩⟩
    rintro ⟨k, hk, hkx⟩
    rcases eq_or_ne k j with rfl | hkj
    · exact mem_sphere_zero_iff_norm.1 ((ψ k).injective.mem_set_image.1 hkx)
    · exact absurd (mem_iUnion₂.2 ⟨k, Finset.mem_erase.2 ⟨hkj, hk⟩, hkx⟩) (hεO hp.1).2.2
  obtain ⟨P, Q, hP, hQ, hPQ, hZe, hPb, hQb, hPL, hQL⟩ :=
    hZ.exists_cappedHalves hε hκ hκ' hbox hcyl
  set B := κ '' Port.Alexander.cutBox ε
  have hB : IsClosed B := ((Port.Alexander.isCompact_cutBox ε).image_of_continuousOn
    (κ.continuousOn.mono hbox)).isClosed
  have hZB : Z ⊆ P ∪ Q ∪ B := by
    rw [hZe]
    rintro y ((h | ⟨p, hp, rfl⟩) | h)
    · exact .inl (.inl h)
    · exact .inr (mem_image_of_mem κ (Port.Alexander.mem_cutBox hε.le hp.1.le
        (by linarith [hp.2.1]) (by linarith [hp.2.2])))
    · exact .inl (.inr h)
  -- each capped half has fewer circles
  have key (S S' : Set N) (K : Set (ℂ × ℝ)) (hS : IsClosed S) (hS' : IsClosed S')
      (hSS' : Disjoint S S') (hSZ : S ⊆ Z) (hZS : Z ⊆ S ∪ S' ∪ B)
      (hK : ∀ p ∈ K, p ∈ Port.Alexander.cutBox ε ∧ 1 ≤ |p.2|)
      (hmid : ∀ p ∈ Port.Alexander.cutBox ε, |p.2| < 2 → κ p ∉ S) :
      S ∪ κ '' K ⊆ Z ∪ B ∧ (∀ x ∈ S ∪ κ '' K, x ∉ B → ∀ᶠ y in 𝓝 x, y ∈ S ∪ κ '' K ↔ y ∈ Z) ∧
        ∃ J' ⊂ J, ∃ w', C.IsVertical (S ∪ κ '' K) J' w' := by
    have hKB : κ '' K ⊆ B := image_mono fun p hp => (hK p hp).1
    refine ⟨union_subset_union hSZ hKB, fun x hx hxB => ?_, ?_⟩
    · have hxS : x ∈ S := hx.resolve_right fun h => hxB (hKB h)
      filter_upwards [hB.isOpen_compl.mem_nhds hxB,
        hS'.isOpen_compl.mem_nhds (disjoint_left.1 hSS' hxS)] with y hyB hyS'
      exact ⟨fun h => hSZ (h.resolve_right fun h => hyB (hKB h)),
        fun h => .inl (((hZS h).resolve_right hyB).resolve_right hyS')⟩
    let band (k : Fin C.numCircles) : Set N :=
      C.chart '' (ψ k '' sphere 0 1) ×ˢ Icc (-(τ / 2)) (τ / 2)
    have hsphere (k : Fin C.numCircles) : ψ k '' sphere 0 1 ⊆ closedBall 0 1 :=
      (image_mono sphere_subset_closedBall).trans
        ((C.circle_subset k).trans ball_subset_closedBall)
    have hzw {z : ℝ} (hz : z ∈ Icc (-(τ / 2)) (τ / 2)) : z ∈ Icc (-w) w :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hband (k) (hk : k ∈ J.erase j) (hne : (band k ∩ S).Nonempty) : band k ⊆ S := by
      have h1 : band k ⊆ S ∪ S' := by
        rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        refine (hZS ((hV a (hsphere k ha) b (hzw hb)).2
          ⟨k, Finset.mem_of_mem_erase hk, ha⟩)).resolve_right ?_
        rintro ⟨p, hp, hpe⟩
        have e : σ p = (a, b) := C.chart.injOn (hσC p hp) (hsrc (hsphere k ha) (hzw hb)) hpe
        refine (hεO hp.1).2.2 (mem_iUnion₂.2 ⟨k, hk, ?_⟩)
        rwa [show ψ j p.1 = a from congrArg Prod.fst e]
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 ((((isPreconnected_sphere
        (by simp [Complex.rank_real_complex]) 0 1).image _ (hψc k).continuousOn).prod
          isPreconnected_Icc).image _ (C.chart.continuousOn.mono ?_)) S S' hS hS' h1
            (by rw [hSS'.inter_eq, inter_empty])).resolve_right fun h => ?_
      · rintro ⟨a, b⟩ ⟨ha, hb⟩
        exact hsrc (hsphere k ha) (hzw hb)
      · obtain ⟨y, hy, hyS⟩ := hne
        exact disjoint_left.1 hSS' hyS (h hy)
    refine ⟨{k ∈ J.erase j | band k ⊆ S}, (Finset.filter_subset _ _).trans_ssubset
      (Finset.erase_ssubset hj), τ / 2, half_pos hτ, by linarith, fun x hx z hz => ⟨?_, ?_⟩⟩
    · rintro (hS' | ⟨p, hp, hpe⟩)
      · obtain ⟨k, hk, hkx⟩ := (hV x hx z (hzw hz)).1 (hSZ hS')
        have hk' : k ∈ J.erase j := Finset.mem_erase.2 ⟨fun hkj => ?_, hk⟩
        · exact ⟨k, Finset.mem_filter.2 ⟨hk', hband k hk' ⟨_, ⟨_, ⟨hkx, hz⟩, rfl⟩, hS'⟩⟩, hkx⟩
        subst hkj
        obtain ⟨a, ha, rfl⟩ := hkx
        have h1 : |z / τ| < 2 := by
          rw [abs_div, abs_of_pos hτ, div_lt_iff₀ hτ, abs_lt]
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        refine hmid (a, z / τ) (Port.Alexander.mem_cutBox hε.le (mem_sphere_zero_iff_norm.1 ha).le
          (by linarith [(abs_lt.1 h1).1]) (by linarith [(abs_lt.1 h1).2])) h1 ?_
        change C.chart (ψ k a, τ * (z / τ)) ∈ S
        rwa [mul_div_cancel₀ _ hτ.ne']
      · have e : σ p = (x, z) := C.chart.injOn (hσC p (hK p hp).1) (hsrc hx (hzw hz)) hpe
        have h2 : τ * p.2 = z := congrArg Prod.snd e
        exfalso
        rcases le_abs.1 (hK p hp).2 with h | h <;> nlinarith [hz.1, hz.2]
    · rintro ⟨k, hk, hkx⟩
      exact .inl ((Finset.mem_filter.1 hk).2 ⟨_, ⟨hkx, hz⟩, rfl⟩)
  obtain ⟨h1, h2, h3⟩ := key P Q (Port.Alexander.capBelow 2) hP.isClosed hQ.isClosed hPQ
    (hZe ▸ subset_union_left.trans subset_union_left) hZB (fun p hp => by
      obtain ⟨hz, hn⟩ := Port.Alexander.mem_capBelow_bounds hp
      exact ⟨Port.Alexander.mem_cutBox hε.le hn (by linarith [hz.1]) (by linarith [hz.2]),
        le_abs.2 (.inl (by linarith [hz.1]))⟩)
    fun p hp hz h => by linarith [((hPb p hp).1 h).2.1, (abs_lt.1 hz).2]
  obtain ⟨h1', h2', h3'⟩ := key Q P (Port.Alexander.capAbove (-2)) hQ.isClosed hP.isClosed
    hPQ.symm (hZe ▸ subset_union_right) (union_comm P Q ▸ hZB) (fun p hp => by
      obtain ⟨hz, hn⟩ := Port.Alexander.mem_capAbove_bounds hp
      exact ⟨Port.Alexander.mem_cutBox hε.le hn (by linarith [hz.1]) (by linarith [hz.2]),
        le_abs.2 (.inr (by linarith [hz.2]))⟩)
    fun p hp hz h => by linarith [((hQb p hp).1 h).2.2, (abs_lt.1 hz).1]
  refine ⟨B, fun i => bif i then P ∪ κ '' Port.Alexander.capBelow 2 else
    Q ∪ κ '' Port.Alexander.capAbove (-2), hB, ?_, ?_, ?_, Bool.forall_bool.2
      ⟨⟨hQL, h1', h2', h3'⟩, hPL, h1, h2, h3⟩, fun O hO hBO h =>
        hZ.boundsSmoothBallIn_of_cappedHalves hO hε hbox hκ hκ' hBO hZe hP hPQ hPb hQb
          (h true) (h false)⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h4 : (p.1, τ * p.2) ∈ u ×ˢ v := ⟨(hεO hp.1).1, hδv (mem_ball_zero_iff.2
      ((hσ p hp).2.trans_le (min_le_right w δ)))⟩
    exact (huv h4).2
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨σ p, ⟨(hσ p hp).1, by linarith [(hσw p hp).1], by linarith [(hσw p hp).2]⟩, rfl⟩
  · rintro y hy
    rcases hZB hy with (h | h) | h
    · exact .inl (mem_iUnion.2 ⟨true, .inl h⟩)
    · exact .inl (mem_iUnion.2 ⟨false, .inl h⟩)
    · exact .inr h

/-- If spheres off the disc of a box bound balls off `K`, and of the circles of every other sphere
one bounds a disc off `K`, then all spheres bound balls off `K`.  The spheres stay off a set `F`
outside the box. -/
theorem boundsSmoothBallIn_of_isVertical {K V F : Set N} (hK : IsClosed K) (C : CircleBox N)
    (hF : Disjoint F (C.chart '' ball 0 1 ×ˢ Icc (-C.width) C.width))
    (h₀ : ∀ Z, Port.IsLevelSphere Z → MeetsOnce K V Z → Disjoint Z F →
      Disjoint Z (C.chart '' closedBall 0 1 ×ˢ {0}) →
      Disjoint Z K ∧ Port.BoundsSmoothBallIn Kᶜ Z)
    (h₁ : ∀ Z (J : Finset (Fin C.numCircles)) (w : ℝ), Port.IsLevelSphere Z → MeetsOnce K V Z →
      Disjoint Z F → C.IsVertical Z J w → J.Nonempty → ∃ j ∈ J, Disjoint (C.disc j) K)
    {Z : Set N} {J : Finset (Fin C.numCircles)} {w : ℝ} (hZ : Port.IsLevelSphere Z)
    (hZK : MeetsOnce K V Z) (hZF : Disjoint Z F) (hJ : C.IsVertical Z J w) :
    Disjoint Z K ∧ Port.BoundsSmoothBallIn Kᶜ Z := by
  induction J using Finset.strongInduction generalizing Z w with
  | _ J ih =>
  rcases J.eq_empty_or_nonempty with rfl | hne
  · refine h₀ Z hZ hZK hZF (disjoint_left.2 ?_)
    rintro _ hy ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    obtain rfl : z = 0 := hz
    obtain ⟨k, hk, -⟩ := (hJ.2.2 x hx 0 ⟨by linarith [hJ.1], hJ.1.le⟩).1 hy
    exact absurd hk (Finset.notMem_empty k)
  obtain ⟨j, hj, hjK, hoff⟩ := C.exists_innermost (h₁ Z J w hZ hZK hZF hJ hne)
  obtain ⟨B, Y, hB, hBK, hBC, hZB, hY, hYZ⟩ :=
    hJ.exists_halves hZ hj hoff hK.isOpen_compl (disjoint_left.1 hjK)
  have h (i : Bool) : Disjoint (Y i) K ∧ Port.BoundsSmoothBallIn Kᶜ (Y i) := by
    obtain ⟨hYi, hYiZ, hloc, J', hJ', w', hv⟩ := hY i
    refine ih J' hJ' hYi ?_
      ((disjoint_union_left.2 ⟨hZF, hF.symm.mono_left hBC⟩).mono_left hYiZ) hv
    have h (y : N) (hy : y ∈ Y i) (hyK : y ∈ K) : y ∈ Z :=
      (hYiZ hy).resolve_right fun h => hBK h hyK
    rcases hZK with hZK | ⟨x, hxV, hx, hc⟩
    · exact .inl (disjoint_left.2 fun y hy hyK => disjoint_left.1 hZK (h y hy hyK) hyK)
    have hxK : x ∈ K := (hx.ge rfl).2
    by_cases hxY : x ∈ Y i
    · exact .inr ⟨x, hxV, subset_antisymm (fun y hy => hx.le ⟨h y hy.1 hy.2, hy.2⟩)
        (singleton_subset_iff.2 ⟨hxY, hxK⟩), hc.congr (hloc x hxY fun h => hBK h hxK)⟩
    · refine .inl (disjoint_left.2 fun y hy hyK => hxY ?_)
      rwa [← show y = x from hx.le ⟨h y hy hyK, hyK⟩]
  refine ⟨disjoint_left.2 fun y hy hyK => ?_, hYZ _ hK.isOpen_compl hBK fun i => (h i).2⟩
  rcases hZB hy with h' | h'
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exact disjoint_left.1 (h i).1 hi hyK
  · exact hBK h' hyK

end FurtherProofs.TightWeb
