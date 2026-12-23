/-
The corners of one disc region off crossing curves are one circuit.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.Germs
import Canon.Lemmas.Sutured.Slides.PotentialExtension

/-!
# Regions and complements

A region which is a disc has a connected collar at its boundary.  A function constant along faces
is a jump with a potential on the curves, and the potential on the collar makes the function
constant on the corners of the region.  So the corners of such a region are one circuit, and a
region next to a curve without crossings has no corner.  When the other regions are discs with
corners this turns a connected complement of some of the curves into connectedness of the code.

## Main results

* `FloerTheory.BorderedUniqueness.IsCodePicture.apply_eq_and_exists_arcSet`: one circuit for each
  disc.
* `FloerTheory.BorderedUniqueness.IsCodePicture.eventually_base`: next to a curve without crossings.
* `FloerTheory.BorderedUniqueness.IsCodePicture.forall_of_isPreconnected`: connected complements.
-/

noncomputable section

open Set Filter Topology Function Metric HeegaardFloer

namespace FloerTheory.BorderedUniqueness

/-- A function which is locally constant on a preconnected set is constant there. -/
theorem eq_of_eventually_eq {X α : Type*} [TopologicalSpace X] {G : Set X} (hG : IsPreconnected G)
    {u : X → α} (hu : ∀ x ∈ G, ∀ᶠ y in 𝓝[G] x, u y = u x) {x y : X} (hx : x ∈ G) (hy : y ∈ G) :
    u y = u x := by
  classical
  have hc : ContinuousOn (fun z => decide (u z = u x)) G := fun z hz =>
    (continuousWithinAt_const (b := decide (u z = u x))).congr_of_eventuallyEq
      ((hu z hz).mono fun w hw => by simp only [hw]) rfl
  simpa using hG.constant hc hy hx

/-- An open disc has a connected collar in every neighbourhood of its frontier, which reaches each
point of the frontier. -/
theorem exists_collar {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] {G : Set S}
    (hdisc : Nonempty (G ≃ₜ ball (0 : ℂ) 1)) {W : Set S} (hW : IsOpen W)
    (hGW : closure G \ G ⊆ W) :
    ∃ T, IsPreconnected T ∧ T ⊆ G ∧ T ⊆ W ∧
      ∀ x ∈ closure G \ G, ∀ᶠ y in 𝓝 x, y ∈ G → y ∈ T := by
  obtain ⟨e⟩ := hdisc
  set C := closure G \ W
  have hC : IsCompact C := (isClosed_closure.sdiff hW).isCompact
  have hCG : C ⊆ G := fun x hx => by_contra fun h => hx.2 (hGW ⟨hx.1, h⟩)
  have hC' : IsCompact ((fun x : G => ((e x : ball (0 : ℂ) 1) : ℂ)) '' (Subtype.val ⁻¹' C)) := by
    refine IsCompact.image ?_ (by fun_prop)
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.2 hCG]
    exact hC
  obtain ⟨ρ, hρ, hρ1, hCρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ x : G, (x : S) ∈ C → ‖((e x : ball (0 : ℂ) 1) : ℂ)‖ ≤ ρ := by
    rcases ((fun x : G => ((e x : ball (0 : ℂ) 1) : ℂ)) '' (Subtype.val ⁻¹' C)).eq_empty_or_nonempty
      with hE | hE
    · refine ⟨0, le_rfl, one_pos, fun x hx => ?_⟩
      exact absurd (hE.subset (mem_image_of_mem (fun x : G => ((e x : ball (0 : ℂ) 1) : ℂ))
        (show x ∈ Subtype.val ⁻¹' C from hx))) (notMem_empty _)
    · obtain ⟨z, ⟨x, -, rfl⟩, hmax⟩ := hC'.exists_isMaxOn hE continuous_norm.continuousOn
      exact ⟨_, norm_nonneg _, mem_ball_zero_iff.1 (e x).2, fun y hy =>
        hmax (mem_image_of_mem _ hy)⟩
  set A : Set (ball (0 : ℂ) 1) := {z | ρ < ‖(z : ℂ)‖}
  have hA : IsPreconnected A := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : (fun q : ℝ × Circle => (q.1 : ℂ) * q.2) '' (Ioo ρ 1 ×ˢ univ) =
        Subtype.val '' A := by
      ext z
      constructor
      · rintro ⟨⟨r, u⟩, ⟨hr, -⟩, rfl⟩
        have hn : ‖(r : ℂ) * u‖ = r := by
          rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
            Real.norm_of_nonneg (hρ.trans hr.1.le)]
        exact ⟨⟨_, mem_ball_zero_iff.2 (hn.trans_lt hr.2)⟩, hr.1.trans_eq hn.symm, rfl⟩
      · rintro ⟨⟨z, hz⟩, hzA : ρ < ‖z‖, rfl⟩
        refine ⟨(‖z‖, Circle.exp (Complex.arg z)), ⟨⟨hzA, mem_ball_zero_iff.1 hz⟩, mem_univ _⟩, ?_⟩
        simp [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    rw [← himg]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  refine ⟨(fun z => ((e.symm z : G) : S)) '' A, hA.image _ (by fun_prop), ?_, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact (e.symm z).2
  · rintro _ ⟨z, hz, rfl⟩
    refine by_contra fun hw => ?_
    have := hCρ (e.symm z) ⟨subset_closure (e.symm z).2, hw⟩
    rw [e.apply_symm_apply] at this
    exact absurd this (not_le.2 hz)
  · rintro x ⟨hxG, hxn⟩
    set B : Set S := (fun z : ball (0 : ℂ) 1 => ((e.symm z : G) : S)) '' {z | ‖(z : ℂ)‖ ≤ ρ}
    have hB : IsClosed B := by
      refine (IsCompact.image ?_ (by fun_prop)).isClosed
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      convert isCompact_closedBall (0 : ℂ) ρ using 1
      ext z
      simp only [mem_image, mem_closedBall_zero_iff]
      exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ hw, fun hz =>
        ⟨⟨z, mem_ball_zero_iff.2 (hz.trans_lt hρ1)⟩, hz, rfl⟩⟩
    have hxB : x ∉ B := fun ⟨z, _, hz⟩ => hxn (hz ▸ (e.symm z).2)
    filter_upwards [hB.isOpen_compl.mem_nhds hxB] with y hyB hyG
    refine ⟨e ⟨y, hyG⟩, show ρ < _ from not_le.1 fun hle => hyB ⟨e ⟨y, hyG⟩, hle, ?_⟩, ?_⟩ <;>
      simp

variable {m : ℕ} {S : Type*} [TopologicalSpace S] {κ : Type*} {K : κ → Circle → S}
  {own : Fin m × ZMod 4 → κ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {pt : Fin m → S}
  {c : Fin m → OpenPartialHomeomorph S ℂ} {strip : Fin m × ZMod 4 → ℝ → ℝ → S}
  {side : S → OpenPartialHomeomorph S ℂ}

/-- The point of a corner that names its region. -/
theorem middle_mem_cornerRegion (h : IsCodePicture K own edge pt c strip side)
    (d : Fin m × ZMod 4) :
    (c d.1).symm ((1 + Complex.I) / 4 * Complex.I ^ d.2.val) ∈ cornerRegion K c d :=
  h.corner_subset_region d (mem_image_of_mem _ (middle_mem_sector d.2))

namespace IsCodePicture

variable (h : IsCodePicture K own edge pt c strip side)
include h

/-- Every quarter comes up to its crossing. -/
theorem frequently_sector (p : Fin m) (j : ZMod 4) :
    ∃ᶠ x in 𝓝 (pt p), x ∈ (c p).source ∧ x ∉ curvePoints K ∧ c p x ∈ sector j ∧
      x ∈ cornerRegion K c (p, j) := by
  refine frequently_iff.2 fun {U} hU => ?_
  rw [← h.centre] at hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    (((c p).continuousAt_symm (h.target p ▸ mem_ball_self one_pos)).preimage_mem_nhds hU)
  obtain ⟨z, hz, hzr⟩ := Manifold3.exists_mem_sector_inter_ball j hr
  obtain ⟨hs, he⟩ := h.symm_mem (p := p) (Manifold3.sector_subset_ball j hz)
  exact ⟨_, hsub hzr, hs, h.corner_subset p j (mem_image_of_mem _ hz), by rwa [he],
    h.corner_subset_region (p, j) (mem_image_of_mem _ hz)⟩

/-- Each side of a point of a curve comes up to it. -/
theorem frequently_side {y : S} (hy : y ∈ curvePoints K \ range pt) (up : Prop) :
    ∃ᶠ x in 𝓝 y, x ∈ (side y).source ∧ x ∉ curvePoints K ∧ (0 < (side y x).im ↔ up) := by
  classical
  obtain ⟨hys, hy0, htgt⟩ := h.side_centre y hy
  refine frequently_iff.2 fun {U} hU => ?_
  have hsy : (side y).symm 0 = y := by rw [← hy0, (side y).left_inv hys]
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    (((side y).continuousAt_symm (htgt ▸ mem_ball_self one_pos)).preimage_mem_nhds
      (by rwa [hsy]))
  set t := min r 1 / 2
  have ht : 0 < t ∧ t < r ∧ t < 1 := by
    have := lt_min hr one_pos
    simp only [t]
    exact ⟨half_pos this, by linarith [min_le_left r 1], by linarith [min_le_right r 1]⟩
  set z : ℂ := (if up then (t : ℂ) else -(t : ℂ)) * Complex.I
  have hnorm : ‖z‖ = t := by simp only [z]; split_ifs <;> simp [abs_of_pos ht.1]
  have hzt : z ∈ (side y).target := htgt ▸ mem_ball_zero_iff.2 (hnorm ▸ ht.2.2)
  refine ⟨_, hsub (mem_ball_zero_iff.2 (hnorm ▸ ht.2.1)), (side y).map_target hzt, fun hm => ?_,
    ?_⟩
  · have := ((h.side_axis y hy _ ((side y).map_target hzt)).2).1 hm
    rw [(side y).right_inv hzt] at this
    simp only [z] at this
    split_ifs at this <;> simp [ht.1.ne'] at this
  · rw [(side y).right_inv hzt]
    simp only [z]
    split_ifs with hu <;> simp [hu, ht.1, ht.1.le]

/-- A point of a curve is in the closure of the region of each nearby point off the curves. -/
theorem mem_closure_component {x y : S} (hx : x ∈ curvePoints K \ range pt)
    (hys : y ∈ (side x).source) (hy : y ∉ curvePoints K) :
    x ∈ closure (connectedComponentIn (curvePoints K)ᶜ y) := by
  obtain ⟨hxs, hx0, htgt⟩ := h.side_centre x hx
  have hne : (side x y).im ≠ 0 := fun e => hy ((h.side_axis x hx y hys).2.2 e)
  set H : Set ℂ := ball 0 1 ∩ {z | 0 < (side x y).im * z.im}
  have hH : IsPreconnected H := ((convex_ball 0 1).inter
    (convex_halfSpace_gt ((side x y).im • Complex.imCLM).toLinearMap.isLinear 0)).isPreconnected
  have hsub : (side x).symm '' H ⊆ (curvePoints K)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hm
    have hzt : z ∈ (side x).target := htgt ▸ hz.1
    have := ((h.side_axis x hx _ ((side x).map_target hzt)).2).1 hm
    rw [(side x).right_inv hzt] at this
    have h2 : 0 < (side x y).im * z.im := hz.2
    rw [this, mul_zero] at h2
    exact lt_irrefl 0 h2
  have hmem : y ∈ (side x).symm '' H :=
    ⟨side x y, ⟨htgt ▸ (side x).map_source hys, mul_self_pos.2 hne⟩, (side x).left_inv hys⟩
  have hin := (hH.image _ ((side x).continuousOn_symm.mono fun z hz => htgt ▸ hz.1))
    |>.subset_connectedComponentIn hmem hsub
  refine mem_closure_iff_frequently.2 ((h.frequently_side hx (0 < (side x y).im)).mono
    fun z ⟨hzs, hz, hzy⟩ => hin ⟨side x z, ⟨htgt ▸ (side x).map_source hzs, ?_⟩,
      (side x).left_inv hzs⟩)
  have hzne : (side x z).im ≠ 0 := fun e => hz ((h.side_axis x hx z hzs).2.2 e)
  show 0 < (side x y).im * (side x z).im
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact mul_pos_of_neg_of_neg h1 (lt_of_le_of_ne (not_lt.1 fun e => h1.not_gt (hzy.1 e)) hzne)
  · exact mul_pos h1 (hzy.2 h1)

variable [T2Space S] [Finite κ] [CompactSpace S] [LocallyConnectedSpace S]

omit [CompactSpace S] in
/-- The frontier of a region is on the curves. -/
theorem closure_sdiff_subset (d : Fin m × ZMod 4) :
    closure (cornerRegion K c d) \ cornerRegion K c d ⊆ curvePoints K := by
  rintro x ⟨hx, hxn⟩
  refine by_contra fun hxΓ => hxn ?_
  have hopen := h.isClosed_curvePoints.isOpen_compl
  obtain ⟨z, hz, hzG⟩ := mem_closure_iff_nhds.1 hx _
    (hopen.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxΓ))
  rw [cornerRegion] at hzG ⊢
  rw [connectedComponentIn_eq hzG, ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hxΓ

/-- The corners of a disc region are one circuit, and it borders no curve without crossings. -/
theorem apply_eq_and_exists_arcSet {d : Fin m × ZMod 4}
    (hdisc : Nonempty (cornerRegion K c d ≃ₜ ball (0 : ℂ) 1)) {v : Fin m × ZMod 4 → ℚ}
    (hv : ∀ e, v (faceNext edge e) = v e) :
    (∀ e, cornerRegion K c e = cornerRegion K c d → v e = v d) ∧
      ∀ x ∈ closure (cornerRegion K c d) ∩ (curvePoints K \ range pt),
        ∃ e, x ∈ arcSet strip e := by
  classical
  have hΓ := h.isClosed_curvePoints
  let J : Jump m S :=
    { arc := v, corner := v, ray := fun _ => 0,
      upper := fun _ => v d + 1, lower := fun _ => v d + 1 }
  have hJ : J.IsConsistent edge pt K := by
    refine ⟨fun e => ⟨sub_zero _, ?_⟩, fun _ _ => Eventually.of_forall fun _ => ⟨rfl, rfl⟩⟩
    show v (e.1, e.2 - 1) - 0 = v (edge e)
    rw [sub_zero, ← hv (edge e), faceNext, h.edge_edge]
  set φ := J.cocycle K edge pt c strip side
  have hφ : IsLocalCocycle φ := J.isLocalCocycle_cocycle h hJ
  have hzero : ∀ x ∈ curvePoints K, ∀ᶠ y in 𝓝[curvePoints K] x, φ x y = 1 := by
    intro x hx
    by_cases hp : x ∈ range pt
    · obtain ⟨p, rfl⟩ := hp
      filter_upwards [nhdsWithin_le_nhds (h.eventually_cases p one_pos), self_mem_nhdsWithin]
        with y ⟨_, hy⟩ hyΓ
      rcases hy with rfl | ⟨hy, -⟩ | ⟨j, r, hr, -, hcy, -⟩
      · exact hφ.self _
      · exact absurd hyΓ hy
      · simp [φ, Jump.cocycle, J.germ_pt h.pt_injective, hcy, quarterValue_ray _ _ hr.1, J]
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp [φ, Jump.cocycle, J.germ_of_mem hp hy]
  have hk : FloerAnalysis.Killed φ (curvePoints K) :=
    ⟨fun _ => 1, fun x hx => (hzero x hx).mono fun y hy => by simp [hy]⟩
  obtain ⟨N, hN, hΓN, u, hu⟩ := hk.exists_isOpen hφ hΓ.isCompact
  set G := cornerRegion K c d
  have hGΓ := h.closure_sdiff_subset d
  have huΓ : ∀ x ∈ curvePoints K, ∀ᶠ y in 𝓝[curvePoints K] x, u y = u x := fun x hx => by
    filter_upwards [hzero x hx, nhdsWithin_le_nhds (hu x (hΓN hx))] with y h1 h2
    rw [h2, h1, one_mul]
  have hconst : ∀ a ∈ closure G \ G, ∀ b ∈ closure G \ G, u a = u b := by
    intro a ha b hb
    by_contra hne
    have hcl : ∀ P : Multiplicative ℚ → Prop,
        IsClosed (curvePoints K ∩ {x | P (u x)}) := fun P => by
      refine isClosed_of_closure_subset fun x hx => ?_
      have hxΓ : x ∈ curvePoints K := hΓ.closure_subset (closure_mono inter_subset_left hx)
      obtain ⟨y, hy, hyP⟩ := mem_closure_iff_nhds.1 hx _ (eventually_nhdsWithin_iff.1 (huΓ x hxΓ))
      exact ⟨hxΓ, show P (u x) from hy hyP.1 ▸ hyP.2⟩
    obtain ⟨W₁, W₂, hW₁, hW₂, h₁, h₂, hd⟩ :=
      SeparatedNhds.of_isCompact_isCompact (hcl (· = u a)).isCompact (hcl (· ≠ u a)).isCompact
        (disjoint_left.2 fun x hx hx' => hx'.2 hx.2)
    obtain ⟨T, hT, -, hTW, hnear⟩ := exists_collar hdisc (hW₁.union hW₂) fun x hx => by
      by_cases he : u x = u a
      · exact .inl (h₁ ⟨hGΓ hx, he⟩)
      · exact .inr (h₂ ⟨hGΓ hx, he⟩)
    obtain ⟨y, ⟨hy₁, hy'⟩, hyG⟩ := mem_closure_iff_nhds.1 ha.1 _
      ((hW₁.eventually_mem (h₁ ⟨hGΓ ha, rfl⟩)).and (hnear a ha))
    obtain ⟨z, ⟨hz₂, hz'⟩, hzG⟩ := mem_closure_iff_nhds.1 hb.1 _
      ((hW₂.eventually_mem (h₂ ⟨hGΓ hb, fun e => hne e.symm⟩)).and (hnear b hb))
    have hy := hy' hyG
    have hz := hz' hzG
    rcases isPreconnected_iff_subset_of_disjoint.1 hT W₁ W₂ hW₁ hW₂ hTW
      (by rw [hd.inter_eq, inter_empty]) with hsub | hsub
    · exact disjoint_left.1 hd (hsub hz) hz₂
    · exact disjoint_left.1 hd hy₁ (hsub hy)
  obtain ⟨T, hT, hTG, hTN, hTnear⟩ := exists_collar hdisc hN (hGΓ.trans hΓN)
  have huT : ∀ y ∈ T, ∀ y' ∈ T, u y' = u y := fun y hy y' hy' =>
    eq_of_eventually_eq hT (fun x hx => by
      have hxΓ : x ∉ curvePoints K := connectedComponentIn_subset _ _ (hTG hx)
      refine nhdsWithin_le_nhds ((hu x (hTN hx)).mono fun z hz => ?_)
      have e1 : φ x z = 1 := by simp [φ, Jump.cocycle, J.germ_of_notMem h hxΓ]
      rw [hz, e1, one_mul]) hy hy'
  have hnG : ∀ x ∈ curvePoints K, x ∉ G := fun x hx hxG =>
    connectedComponentIn_subset _ _ hxG hx
  have hpt : ∀ e, cornerRegion K c e = G → pt e.1 ∈ closure G \ G ∧
      ∃ y ∈ T, u (pt e.1) = Multiplicative.ofAdd (v e) * u y := by
    intro e he
    have hfr := h.frequently_sector e.1 e.2
    have hcl : pt e.1 ∈ closure G \ G := ⟨mem_closure_iff_frequently.2
      (hfr.mono fun y hy => he ▸ hy.2.2.2), hnG _ (h.pt_mem_curvePoints _)⟩
    obtain ⟨y, ⟨-, hyΓ, hsec, hyG⟩, hyT, hy⟩ := (hfr.and_eventually
      ((hTnear _ hcl).and (hu _ (hΓN (h.pt_mem_curvePoints _))))).exists
    refine ⟨hcl, y, hyT (he ▸ hyG), hy.trans (congrArg (· * u y) ?_)⟩
    show Multiplicative.ofAdd (J.germ K edge pt c strip side (pt e.1) y) = _
    simp [J.germ_pt h.pt_injective, quarterValue_of_mem _ _ hsec, J]
  obtain ⟨hd₀, y₀, hy₀, hud⟩ := hpt d rfl
  refine ⟨fun e he => ?_, fun x hx => by_contra fun hno => ?_⟩
  · obtain ⟨hde, y, hy, hue⟩ := hpt e he
    rw [hconst _ hde _ hd₀, hud, huT y₀ hy₀ y hy] at hue
    exact (Multiplicative.ofAdd.injective (mul_right_cancel hue)).symm
  · have hxf : x ∈ closure G \ G := ⟨hx.1, hnG x hx.2.1⟩
    obtain ⟨y, ⟨hyT', hy⟩, hyG⟩ := mem_closure_iff_nhds.1 hx.1 _
      ((hTnear x hxf).and (hu x (hΓN hx.2.1)))
    have hval : φ x y = Multiplicative.ofAdd (v d + 1) := by
      show Multiplicative.ofAdd (J.germ K edge pt c strip side x y) = _
      rw [J.germ_of_side hx.2 (connectedComponentIn_subset _ _ hyG), Jump.sideValue, dif_neg hno]
      simp [J]
    rw [hconst x hxf _ hd₀, hud, hval, huT y₀ hy₀ y (hyT' hyG)] at hy
    simpa using Multiplicative.ofAdd.injective (mul_right_cancel hy)

/-- Next to a point of a curve without crossings is the region of the base point, when the other
regions are discs with corners. -/
theorem eventually_base {d₀ : Fin m × ZMod 4}
    (hreg : ∀ y ∉ curvePoints K, y ∈ cornerRegion K c d₀ ∨
      ∃ d, y ∈ cornerRegion K c d ∧ Nonempty (cornerRegion K c d ≃ₜ ball (0 : ℂ) 1))
    {x : S} (hx : x ∈ curvePoints K \ range pt) (hno : ¬∃ d, x ∈ arcSet strip d) :
    ∀ᶠ y in 𝓝 x, y ∉ curvePoints K → y ∈ cornerRegion K c d₀ := by
  filter_upwards [(side x).open_source.eventually_mem (h.side_centre x hx).1] with y hys hy
  refine (hreg y hy).resolve_right fun ⟨d, hd, hdisc⟩ => ?_
  have hcl := h.mem_closure_component hx hys hy
  rw [← connectedComponentIn_eq hd] at hcl
  exact hno ((h.apply_eq_and_exists_arcSet hdisc (v := fun _ => 0) fun _ => rfl).2 x ⟨hcl, hx⟩)

/-- A property constant along faces and true at the base point has one value in each region. -/
theorem iff_of_cornerRegion_eq {d₀ : Fin m × ZMod 4}
    (hreg : ∀ y ∉ curvePoints K, y ∈ cornerRegion K c d₀ ∨
      ∃ d, y ∈ cornerRegion K c d ∧ Nonempty (cornerRegion K c d ≃ₜ ball (0 : ℂ) 1))
    {R : Fin m × ZMod 4 → Prop} (hbase : ∀ d, cornerRegion K c d = cornerRegion K c d₀ → R d)
    (hface : ∀ d, R (faceNext edge d) ↔ R d) {d e : Fin m × ZMod 4}
    (he : cornerRegion K c e = cornerRegion K c d) : R e ↔ R d := by
  classical
  have hy := middle_mem_cornerRegion h d
  have hyΓ := connectedComponentIn_subset (curvePoints K)ᶜ _ hy
  rcases hreg _ hyΓ with hb | ⟨d', hd', hdisc⟩
  · have : cornerRegion K c d = cornerRegion K c d₀ := by
      rw [cornerRegion] at hy hb
      rw [cornerRegion, cornerRegion, connectedComponentIn_eq hb]
    exact iff_of_true (hbase e (he.trans this)) (hbase d this)
  · have hdd : cornerRegion K c d = cornerRegion K c d' := by
      rw [cornerRegion] at hd'
      rw [cornerRegion, cornerRegion, connectedComponentIn_eq hd']
    rw [← hdd] at hdisc
    have := (h.apply_eq_and_exists_arcSet hdisc (v := fun x => if R x then 1 else 0)
      fun x => by simp only [hface x]).1 e he
    by_cases h1 : R d <;> by_cases h2 : R e <;> simp [h1, h2] at this ⊢

/-- **A connected complement of some curves connects the corners of the code.** -/
theorem forall_of_isPreconnected {d₀ : Fin m × ZMod 4}
    (hreg : ∀ y ∉ curvePoints K, y ∈ cornerRegion K c d₀ ∨
      ∃ d, y ∈ cornerRegion K c d ∧ Nonempty (cornerRegion K c d ≃ₜ ball (0 : ℂ) 1))
    (s : Set κ) (hs : IsPreconnected (⋃ k ∈ s, range (K k))ᶜ) (R : Fin m × ZMod 4 → Prop)
    (hbase : ∀ d, cornerRegion K c d = cornerRegion K c d₀ → R d)
    (hface : ∀ d, R (faceNext edge d) ↔ R d) (hedge : ∀ d, own d ∉ s → (R (edge d) ↔ R d)) :
    ∀ d, R d := by
  have hwd : ∀ {d e}, cornerRegion K c e = cornerRegion K c d → (R e ↔ R d) := fun he =>
    h.iff_of_cornerRegion_eq hreg hbase hface he
  have hdesc : ∀ {d e : Fin m × ZMod 4} {y : S}, y ∈ cornerRegion K c d →
      y ∈ cornerRegion K c e → (R e ↔ R d) := fun {d e y} hd he => hwd <| by
    rw [cornerRegion] at hd he
    rw [cornerRegion, cornerRegion, connectedComponentIn_eq hd, connectedComponentIn_eq he]
  set bad : Set S := ⋃ d ∈ {d | ¬R d}, cornerRegion K c d
  have hΓ := h.isClosed_curvePoints
  -- near a point off the chosen curves the regions have one value
  have hloc : ∀ x ∈ (⋃ k ∈ s, range (K k))ᶜ,
      (∀ᶠ y in 𝓝 x, y ∉ curvePoints K → y ∈ bad) ∨
        ∀ᶠ y in 𝓝 x, y ∉ curvePoints K → y ∉ bad := by
    intro x hx
    have hgood : ∀ {d y}, y ∈ cornerRegion K c d → R d → y ∉ bad := fun {d y} hy hR hb => by
      obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hb
      exact he ((hdesc hy hye).2 hR)
    by_cases hxΓ : x ∈ curvePoints K
    swap
    · have hcomp := hΓ.isOpen_compl.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn (show x ∈ (curvePoints K)ᶜ from hxΓ))
      have hsame : ∀ {y d}, y ∈ connectedComponentIn (curvePoints K)ᶜ x →
          (y ∈ cornerRegion K c d ↔ x ∈ cornerRegion K c d) := fun {y d} hy => by
        have e := connectedComponentIn_eq hy
        constructor <;> intro hm <;> rw [cornerRegion, connectedComponentIn_eq hm] <;>
          [rw [← e]; rw [e]] <;>
          exact mem_connectedComponentIn (by first | exact hxΓ |
            exact connectedComponentIn_subset _ _ hy)
      by_cases hb : x ∈ bad
      · left
        filter_upwards [hcomp] with y hy _
        obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hb
        exact mem_iUnion₂.2 ⟨d, hd, (hsame hy).2 hxd⟩
      · right
        filter_upwards [hcomp] with y hy _ hyb
        obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.1 hyb
        exact hb (mem_iUnion₂.2 ⟨d, hd, (hsame hy).1 hyd⟩)
    by_cases hp : x ∈ range pt
    · obtain ⟨p, rfl⟩ := hp
      have hall : ∀ j, R (p, j) ↔ R (p, 0) := by
        have hstep : ∀ j, R (p, j - 1) ↔ R (p, j) := fun j => by
          have hj : own (p, j) ∉ s := fun hm =>
            hx (mem_iUnion₂.2 ⟨_, hm, h.pt_mem_range (p, j)⟩)
          rw [← hedge (p, j) hj, ← hface (edge (p, j)), faceNext, h.edge_edge]
        have h1 := hstep 1
        have h2 := hstep 2
        have h3 := hstep 3
        rw [sub_self] at h1
        rw [show (2 : ZMod 4) - 1 = 1 from rfl] at h2
        rw [show (3 : ZMod 4) - 1 = 2 from rfl] at h3
        intro j
        rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
        exacts [Iff.rfl, h1.symm, h2.symm.trans h1.symm, h3.symm.trans (h2.symm.trans h1.symm)]
      have hρ := fun j : ZMod 4 => mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually_ray (p, j))
      by_cases hR : R (p, 0)
      · right
        filter_upwards [h.eventually_cases p one_pos] with y ⟨hys, hy⟩ hyΓ
        rcases hy with rfl | ⟨-, j, hj⟩ | ⟨j, r, hr, hr1, -, rfl⟩
        · exact absurd (h.pt_mem_curvePoints p) hyΓ
        · exact hgood (h.corner_subset_region (p, j) ⟨_, hj, (c p).left_inv hys⟩) ((hall j).2 hR)
        · exact absurd (h.ray_mem_curvePoints p j ⟨hr.1, hr1⟩) hyΓ
      · left
        filter_upwards [h.eventually_cases p one_pos] with y ⟨hys, hy⟩ hyΓ
        rcases hy with rfl | ⟨-, j, hj⟩ | ⟨j, r, hr, hr1, -, rfl⟩
        · exact absurd (h.pt_mem_curvePoints p) hyΓ
        · exact mem_iUnion₂.2 ⟨(p, j), fun h' => hR ((hall j).1 h'),
            h.corner_subset_region (p, j) ⟨_, hj, (c p).left_inv hys⟩⟩
        · exact absurd (h.ray_mem_curvePoints p j ⟨hr.1, hr1⟩) hyΓ
    · by_cases harc : ∃ d, x ∈ arcSet strip d
      · obtain ⟨d, hd⟩ := harc
        have hds : own d ∉ s := fun hm =>
          hx (mem_iUnion₂.2 ⟨_, hm, (h.arcSet_subset d hd).1⟩)
        have hev : ∀ᶠ y in 𝓝 x, y ∉ curvePoints K →
            y ∈ cornerRegion K c d ∨ y ∈ cornerRegion K c (edge d) :=
          (h.eventually_region d hd).mono fun y hy hyΓ => by
            obtain ⟨-, h1, h2⟩ := hy hyΓ
            exact (em _).imp h1 h2
        by_cases hR : R d
        · exact .inr (hev.mono fun y hy hyΓ =>
            (hy hyΓ).elim (hgood · hR) (hgood · ((hedge d hds).2 hR)))
        · exact .inl (hev.mono fun y hy hyΓ => (hy hyΓ).elim
            (fun hm => mem_iUnion₂.2 ⟨d, hR, hm⟩)
            (fun hm => mem_iUnion₂.2 ⟨edge d, fun h' => hR ((hedge d hds).1 h'), hm⟩))
      · exact .inr ((h.eventually_base hreg ⟨hxΓ, hp⟩ harc).mono fun y hy hyΓ =>
          hgood (hy hyΓ) (hbase d₀ rfl))
  set U₁ : Set S := {x | ∀ᶠ y in 𝓝 x, y ∉ curvePoints K → y ∈ bad}
  set U₂ : Set S := {x | ∀ᶠ y in 𝓝 x, y ∉ curvePoints K → y ∉ bad}
  have hdisj : ∀ x, x ∉ U₁ ∩ U₂ := fun x ⟨h1, h2⟩ => by
    by_cases hxΓ : x ∈ curvePoints K
    · have hfr : ∃ᶠ y in 𝓝 x, y ∉ curvePoints K := by
        by_cases hp : x ∈ range pt
        · obtain ⟨p, rfl⟩ := hp
          exact (h.frequently_sector p 0).mono fun y hy => hy.2.1
        · exact (h.frequently_side ⟨hxΓ, hp⟩ True).mono fun y hy => hy.2.1
      obtain ⟨y, hy, hy1, hy2⟩ := (hfr.and_eventually (h1.and h2)).exists
      exact hy2 hy (hy1 hy)
    · exact h2.self_of_nhds hxΓ (h1.self_of_nhds hxΓ)
  intro d
  by_contra hd
  have hmem : ∀ e : Fin m × ZMod 4, (c e.1).symm ((1 + Complex.I) / 4 * Complex.I ^ e.2.val) ∈
      (⋃ k ∈ s, range (K k))ᶜ ∧ (c e.1).symm ((1 + Complex.I) / 4 * Complex.I ^ e.2.val) ∉
        curvePoints K := fun e => by
    have hy := connectedComponentIn_subset _ _ (middle_mem_cornerRegion h e)
    refine ⟨fun hm => hy ?_, hy⟩
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hm
    exact mem_iUnion.2 ⟨k, hk⟩
  obtain ⟨hm, hmΓ⟩ := hmem d
  obtain ⟨hm₀, hm₀Γ⟩ := hmem d₀
  rcases isPreconnected_iff_subset_of_disjoint.1 hs U₁ U₂ isOpen_setOfPred_eventually_nhds
      isOpen_setOfPred_eventually_nhds (fun x hx => hloc x hx)
      (eq_empty_of_forall_notMem fun x hx => hdisj x hx.2) with hsub | hsub
  · obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 ((hsub hm₀).self_of_nhds hm₀Γ)
    exact he ((hdesc (middle_mem_cornerRegion h d₀) hye).2 (hbase d₀ rfl))
  · exact (hsub hm).self_of_nhds hmΓ (mem_iUnion₂.2 ⟨d, hd, middle_mem_cornerRegion h d⟩)

end IsCodePicture

end FloerTheory.BorderedUniqueness

end
