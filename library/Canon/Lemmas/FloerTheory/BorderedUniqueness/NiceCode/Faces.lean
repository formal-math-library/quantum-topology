/-
The faces of the bordered code of a diagram of the torus.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.Strips

/-!
# Faces

A region of the diagram is made of radii near the puncture, so it is homeomorphic to its part
outside the disc bounded by the rim, and that part is a region of the auxiliary pair.  The corners
of the pair there are those of the code and, beside each corner at the puncture, one on the rim.

## Main results

* `FloerTheory.BorderedUniqueness.NiceCode.nonempty_homeomorph_diff_disc`: the part outside the disc.
* `FloerTheory.BorderedUniqueness.NiceCode.exists_iterate_codeNext_eq`: in a region that is a disc
  the corners of the code form one face.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer BorderedFloer.AnalyticDiagramTest
  BorderedFloer.Gluing
open FloerAnalysis FloerAnalysis.Cells
open scoped Real ComplexConjugate Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.NiceCode

variable (H : AnalyticBorderedDiagram torusCircle)

/-! ### Moving along the radii -/

open Classical in
/-- The map that moves the points of the chart along their radii, the radius `r` to `g r`. -/
def moveRadius (g : ℝ → ℝ) (x : H.Surface) : H.Surface :=
  if x ∈ H.endChart.source then
    H.endChart.symm (((g ‖H.endChart x‖ / ‖H.endChart x‖ : ℝ) : ℂ) * H.endChart x)
  else x

theorem moveRadius_spec {g : ℝ → ℝ} {x : H.Surface} (hx : x ∈ H.endChart.source)
    (h0 : H.endChart x ≠ 0) (hg : g ‖H.endChart x‖ ∈ Ioo (0 : ℝ) 1) :
    moveRadius H g x ∈ H.endChart.source ∧
      H.endChart (moveRadius H g x) =
        ((g ‖H.endChart x‖ / ‖H.endChart x‖ : ℝ) : ℂ) * H.endChart x ∧
      ‖H.endChart (moveRadius H g x)‖ = g ‖H.endChart x‖ := by
  have hn : ‖((g ‖H.endChart x‖ / ‖H.endChart x‖ : ℝ) : ℂ) * H.endChart x‖ =
      g ‖H.endChart x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hg.1.le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]
  have ht := mem_endChart_target H (hn.trans_lt hg.2)
  rw [moveRadius, if_pos hx, H.endChart.right_inv ht]
  exact ⟨H.endChart.map_target ht, rfl, hn⟩

/-- A movement that fixes the radii above `7/8` is continuous. -/
theorem continuousOn_moveRadius {g : ℝ → ℝ} (hg : Continuous g) (hfix : ∀ r, 7 / 8 ≤ r → g r = r)
    {U : Set H.Surface} (hgU : ∀ x ∈ U, x ∈ H.endChart.source →
      H.endChart x ≠ 0 ∧ g ‖H.endChart x‖ ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (moveRadius H g) U := by
  intro x hxU
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hs : x ∈ H.endChart.source
  · obtain ⟨h0, hr⟩ := hgU x hxU hs
    have h1 : ContinuousAt (fun w : ℂ => ((g ‖w‖ / ‖w‖ : ℝ) : ℂ) * w) (H.endChart x) :=
      (Complex.continuous_ofReal.continuousAt.comp
        ((hg.continuousAt.comp continuous_norm.continuousAt).div continuous_norm.continuousAt
          (norm_ne_zero_iff.2 h0))).mul continuousAt_id
    have ht : ((g ‖H.endChart x‖ / ‖H.endChart x‖ : ℝ) : ℂ) * H.endChart x ∈
        H.endChart.target := by
      obtain ⟨h2, h3, -⟩ := moveRadius_spec H hs h0 hr
      exact h3 ▸ H.endChart.map_source h2
    refine (ContinuousAt.comp (f := fun y => ((g ‖H.endChart y‖ / ‖H.endChart y‖ : ℝ) : ℂ) *
      H.endChart y) (H.endChart.continuousAt_symm ht)
      (ContinuousAt.comp (f := H.endChart) h1 (H.endChart.continuousAt hs))).congr ?_
    filter_upwards [H.endChart.open_source.mem_nhds hs] with y hy
    simp [moveRadius, hy]
  · refine continuousAt_id.congr ?_
    filter_upwards [(isClosed_disc H (by norm_num)).isOpen_compl.mem_nhds
      (fun h => hs (disc_subset_source H (by norm_num : (7 / 8 : ℝ) < 1) h))] with y hy
    by_cases hys : y ∈ H.endChart.source
    · have hn : 7 / 8 < ‖H.endChart y‖ := not_le.1 fun h =>
        hy ((mem_disc_iff H (by norm_num)).2 ⟨hys, h⟩)
      simp [moveRadius, hys, hfix _ hn.le, div_self (by linarith : ‖H.endChart y‖ ≠ 0),
        H.endChart.left_inv hys]
    · simp [moveRadius, hys]

/-- A region of the diagram is made of radii near the puncture. -/
theorem isRadial_region (y : H.Surface) :
    IsRadial H (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) := by
  set A : Set H.Surface := H.alphaSet ∪ H.betaSet
  have key : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ∀ c : ℝ, 0 < c → (c : ℂ) * z ∈ ball (0 : ℂ) 1 →
      H.endChart.symm z ∈ connectedComponentIn Aᶜ y →
        H.endChart.symm ((c : ℂ) * z) ∈ connectedComponentIn Aᶜ y := by
    intro z hz hz0 c hc hcz hmem
    have hseg : ∀ a ∈ uIcc 1 c, 0 < a ∧ (a : ℂ) * z ∈ ball (0 : ℂ) 1 := fun a ha => by
      rw [mem_ball_zero_iff] at hz hcz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le] at hcz
      rcases mem_uIcc.1 ha with ha' | ha'
      · refine ⟨by linarith, ?_⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact (mul_le_mul_of_nonneg_right ha'.2 (norm_nonneg _)).trans_lt hcz
      · refine ⟨by linarith, ?_⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact (mul_le_of_le_one_left (norm_nonneg _) ha'.2).trans_lt hz
    have hsub : (fun a : ℝ => H.endChart.symm ((a : ℂ) * z)) '' uIcc 1 c ⊆ Aᶜ := by
      rintro _ ⟨a, ha, rfl⟩ hA
      have hy := connectedComponentIn_subset _ _ hmem
      exact hy (hA.imp (alphaSet_radial H z hz hz0 a (hseg a ha).1 (hseg a ha).2).1
        (betaSet_radial H z hz hz0 a (hseg a ha).1 (hseg a ha).2).1)
    have hcon : IsPreconnected ((fun a : ℝ => H.endChart.symm ((a : ℂ) * z)) '' uIcc 1 c) :=
      isPreconnected_uIcc.image _ (H.endChart.continuousOn_symm.comp (by fun_prop) fun a ha =>
        mem_endChart_target H (mem_ball_zero_iff.1 (hseg a ha).2))
    rw [connectedComponentIn_eq hmem]
    exact hcon.subset_connectedComponentIn ⟨1, left_mem_uIcc, by simp⟩ hsub
      ⟨c, right_mem_uIcc, rfl⟩
  intro z hz hz0 c hc hcz
  refine ⟨fun h => ?_, key z hz hz0 c hc hcz⟩
  have h1 := key _ hcz (mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') hz0) c⁻¹ (inv_pos.2 hc)
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one,
    one_mul] at h1
  exact h1 hz h

/-- A set made of radii is kept by a movement along them. -/
theorem moveRadius_mem_iff {A : Set H.Surface} (hA : IsRadial H A) {g : ℝ → ℝ} {x : H.Surface}
    (h : x ∈ H.endChart.source → H.endChart x ≠ 0 ∧ g ‖H.endChart x‖ ∈ Ioo (0 : ℝ) 1) :
    moveRadius H g x ∈ A ↔ x ∈ A := by
  by_cases hs : x ∈ H.endChart.source
  · obtain ⟨h0, hg⟩ := h hs
    obtain ⟨h1, h2, -⟩ := moveRadius_spec H hs h0 hg
    have hb : H.endChart x ∈ ball (0 : ℂ) 1 :=
      H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs
    have hiff := hA _ hb h0 _ (div_pos hg.1 (norm_pos_iff.2 h0))
      (h2 ▸ H.endChart_spec.2.2.1 ▸ H.endChart.map_source h1)
    rwa [← h2, H.endChart.left_inv h1, H.endChart.left_inv hs] at hiff
  · simp [moveRadius, hs]

/-- Movements along the radii compose. -/
theorem moveRadius_moveRadius {g g' : ℝ → ℝ} {x : H.Surface}
    (h : x ∈ H.endChart.source → H.endChart x ≠ 0 ∧ g ‖H.endChart x‖ ∈ Ioo (0 : ℝ) 1 ∧
      g' (g ‖H.endChart x‖) = ‖H.endChart x‖) :
    moveRadius H g' (moveRadius H g x) = x := by
  by_cases hs : x ∈ H.endChart.source
  · obtain ⟨h0, hg, hg'⟩ := h hs
    obtain ⟨h1, h2, h3⟩ := moveRadius_spec H hs h0 hg
    conv_lhs => rw [moveRadius, if_pos h1, h3, hg', h2, ← mul_assoc, ← Complex.ofReal_mul]
    rw [div_mul_div_cancel₀ hg.1.ne', div_self (norm_ne_zero_iff.2 h0), Complex.ofReal_one,
      one_mul, H.endChart.left_inv hs]
  · simp [moveRadius, hs]

/-- A region is homeomorphic to its part off the disc bounded by the rim. -/
theorem nonempty_homeomorph_diff_disc (y : H.Surface) :
    Nonempty (↥(connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) ≃ₜ
      ↥(connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y \ disc H (3 / 4))) := by
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y
  set g : ℝ → ℝ := fun r => max r (3 / 4 + r / 7) with hgdef
  set g' : ℝ → ℝ := fun r => min r (7 * (r - 3 / 4)) with hg'def
  have hp : H.puncture ∉ R := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl (Or.inl (Or.inl rfl)))
  have hR : ∀ x ∈ R, x ∈ H.endChart.source →
      H.endChart x ≠ 0 ∧ g ‖H.endChart x‖ ∈ Ioo (3 / 4 : ℝ) 1 ∧
        g' (g ‖H.endChart x‖) = ‖H.endChart x‖ := fun x hx hs => by
    have h0 := chart_ne_zero H hs fun e => hp (e ▸ hx)
    have hpos := norm_pos_iff.2 h0
    have h1 : ‖H.endChart x‖ < 1 :=
      mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs)
    refine ⟨h0, ⟨lt_max_of_lt_right (by linarith), max_lt h1 (by linarith)⟩, ?_⟩
    simp only [hgdef, hg'def]
    rcases le_total ‖H.endChart x‖ (3 / 4 + ‖H.endChart x‖ / 7) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h, min_eq_left (by linarith)]
  have hC : ∀ x ∈ R \ disc H (3 / 4), x ∈ H.endChart.source →
      H.endChart x ≠ 0 ∧ g' ‖H.endChart x‖ ∈ Ioo (0 : ℝ) 1 ∧
        g (g' ‖H.endChart x‖) = ‖H.endChart x‖ := fun x hx hs => by
    have hgt : 3 / 4 < ‖H.endChart x‖ := not_le.1 fun h =>
      hx.2 ((mem_disc_iff H (by norm_num)).2 ⟨hs, h⟩)
    have h1 : ‖H.endChart x‖ < 1 :=
      mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs)
    refine ⟨fun e => by rw [e, norm_zero] at hgt; linarith,
      ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt h1⟩, ?_⟩
    simp only [hgdef, hg'def]
    rcases le_total ‖H.endChart x‖ (7 * (‖H.endChart x‖ - 3 / 4)) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have hg01 : ∀ x ∈ R, x ∈ H.endChart.source →
      H.endChart x ≠ 0 ∧ g ‖H.endChart x‖ ∈ Ioo (0 : ℝ) 1 := fun x hx hs =>
    ⟨(hR x hx hs).1, Ioo_subset_Ioo_left (by norm_num) (hR x hx hs).2.1⟩
  have hto : ∀ x ∈ R, moveRadius H g x ∈ R \ disc H (3 / 4) := fun x hx => by
    refine ⟨(moveRadius_mem_iff H (isRadial_region H y) (hg01 x hx)).2 hx, fun hd => ?_⟩
    by_cases hs : x ∈ H.endChart.source
    · have h1 := ((mem_disc_iff H (by norm_num)).1 hd).2
      rw [(moveRadius_spec H hs (hg01 x hx hs).1 (hg01 x hx hs).2).2.2] at h1
      exact h1.not_gt (hR x hx hs).2.1.1
    · rw [moveRadius, if_neg hs] at hd
      exact hs (disc_subset_source H (by norm_num) hd)
  have hback : ∀ x ∈ R \ disc H (3 / 4), moveRadius H g' x ∈ R := fun x hx =>
    (moveRadius_mem_iff H (isRadial_region H y) fun hs => ⟨(hC x hx hs).1, (hC x hx hs).2.1⟩).2 hx.1
  exact ⟨{
    toFun := fun x => ⟨moveRadius H g x, hto x x.2⟩
    invFun := fun x => ⟨moveRadius H g' x, hback x x.2⟩
    left_inv := fun x => Subtype.ext <| moveRadius_moveRadius H fun hs =>
      ⟨(hR x x.2 hs).1, (hg01 x x.2 hs).2, (hR x x.2 hs).2.2⟩
    right_inv := fun x => Subtype.ext <| moveRadius_moveRadius H (hC x x.2)
    continuous_toFun := ((continuousOn_moveRadius H (by fun_prop) (fun r hr => max_eq_left
      (by linarith)) hg01).comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
    continuous_invFun := ((continuousOn_moveRadius H (by fun_prop) (fun r hr => min_eq_left
      (by linarith)) fun x hx hs => ⟨(hC x hx hs).1, (hC x hx hs).2.1⟩).comp_continuous
        continuous_subtype_val fun x => x.2).subtype_mk _ }⟩

/-! ### Regions of the pair and faces of the code -/

variable {H} {d : ℕ} {P : CurvePair H.Surface d} (hP : IsAuxPair H P)

include hP

/-- The part of a region off the disc is the region of the pair of each of its points. -/
theorem regionOf_eq {x y : H.Surface}
    (hx : x ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) (hxd : x ∉ disc H (3 / 4)) :
    P.regionOf x = connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y \ disc H (3 / 4) := by
  obtain ⟨φ⟩ := nonempty_homeomorph_diff_disc H y
  have hR : PreconnectedSpace ↥(connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hC : IsPreconnected (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y \ disc H (3 / 4)) := by
    rw [← Subtype.range_coe (s := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y \ _)]
    rw [← φ.surjective.range_comp]
    exact isPreconnected_range (continuous_subtype_val.comp φ.continuous)
  have hxoff : x ∈ P.off :=
    (mem_off_iff_of_notMem_disc hP hxd).2 (connectedComponentIn_subset _ _ hx)
  refine subset_antisymm (fun z hz => ?_) (hC.subset_connectedComponentIn ⟨hx, hxd⟩
    fun z hz => (mem_off_iff_of_notMem_disc hP hz.2).2 (connectedComponentIn_subset _ _ hz.1))
  have hrim : Disjoint (P.regionOf x) (rim H) := disjoint_left.2 fun z hz hr =>
    (P.mem_off_iff.1 (connectedComponentIn_subset _ _ hz)) true
      (hP.union_true ▸ Or.inr hr)
  have hd := disjoint_disc_of_isPreconnected H isPreconnected_connectedComponentIn hrim
    (mem_connectedComponentIn hxoff) hxd
  refine ⟨?_, disjoint_left.1 hd hz⟩
  rw [connectedComponentIn_eq hx]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxoff) (fun w hw => (mem_off_iff_of_notMem_disc hP
      (disjoint_left.1 hd hw)).1 (connectedComponentIn_subset _ _ hw)) hz

/-- The next corner of a corner of the code along its face. -/
def codeNext (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) :
    Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4 :=
  besideDart (codeEdge hP c) false

theorem codeNext_injective : Function.Injective (codeNext hP) := fun c c' h => by
  simp only [codeNext, besideDart, Bool.false_eq_true, if_false, Prod.mk.injEq,
    sub_left_inj] at h
  rw [← codeEdge_codeEdge hP c, ← codeEdge_codeEdge hP c', Prod.ext h.1 h.2]

theorem nonempty_codeCorner (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) :
    (codeCorner hP c).Nonempty := by
  obtain ⟨h, -, -, -, -, hq⟩ := exists_codeStrip hP (codeEdge hP (c.1, c.2 + 1))
  rw [codeEdge_codeEdge] at hq
  exact ⟨_, by simpa [besideDart] using hq 1 ⟨one_pos, le_rfl⟩⟩

/-- A corner of the code and the next one are in one region. -/
theorem codeCorner_codeNext_subset {c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4} {y : H.Surface}
    (hc : codeCorner hP c ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) :
    codeCorner hP (codeNext hP c) ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := by
  obtain ⟨h, hh, ⟨-, -, h0⟩, ⟨-, -, h1⟩⟩ := exists_codeStrip hP c
  have hs : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hpath : IsPreconnected ((fun t => h t 1) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (hh.continuousOn.comp (f := fun t : ℝ => (t, (1 : ℝ)))
      (by fun_prop) fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩)
  have hoff : (fun t => h t 1) '' Icc (0 : ℝ) 1 ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hh.off t ht 1 hs
  have hin : h 0 1 ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y :=
    hc (by simpa [besideDart] using h0 1 hs)
  have hend : h 1 1 ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := by
    rw [connectedComponentIn_eq hin]
    exact hpath.subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ hoff
      ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  rw [connectedComponentIn_eq hend]
  exact (isPreconnected_codeCorner hP _).subset_connectedComponentIn
    (by simpa [codeNext] using h1 1 hs) (codeCorner_subset hP _)

/-- The region of a corner of the code, off the disc, is that of its dart. -/
theorem cornerRegion_codeDart {c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4} {y : H.Surface}
    (hc : codeCorner hP c ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) :
    P.cornerRegion (codeDart hP c) =
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y \ disc H (3 / 4) := by
  obtain ⟨h, hh, hs, -, hb⟩ := exists_isSideStrip hP c
  obtain ⟨h', hh', ⟨-, -, h0⟩, l, -, η, hη, h1, -⟩ := exists_startsAt hP hh hs
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid : ∀ᶠ s in 𝓝[>] (0 : ℝ), h (1 / 2) (η * s) ∉ disc H (3 / 4) := by
    have hcont : ContinuousOn (fun s : ℝ => h (1 / 2) (η * s)) (Icc 0 1) :=
      hh.continuousOn.comp (f := fun s : ℝ => ((1 / 2 : ℝ), η * s)) (by fun_prop)
        fun s hs => ⟨hhalf, mul_nonneg hη.1.le hs.1, mul_le_one₀ hη.2 hs.1 hs.2⟩
    have ht := (hcont 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 by
        rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one]; exact nhdsWithin_mono _ Ioi_subset_Ici_self)
    refine ht.eventually ((isClosed_disc H (by norm_num)).isOpen_compl.mem_nhds ?_)
    rw [mul_zero, (hb _ hhalf).1]
    exact isOuter_codeDart hP c _ ⟨by norm_num, by norm_num⟩
  obtain ⟨s, hxd, hs1⟩ := (hmid.and (Ioc_mem_nhdsGT one_pos)).exists
  have hηs : η * s ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hη.1 hs1.1, mul_le_one₀ hη.2 hs1.1.le hs1.2⟩
  have hline : IsPreconnected ((fun t => h t (η * s)) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (hh.continuousOn.comp (f := fun t : ℝ => (t, η * s))
      (by fun_prop) fun t ht => ⟨ht, Ioc_subset_Icc_self hηs⟩)
  have hline' : IsPreconnected ((fun t => h' t s) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (hh'.continuousOn.comp (f := fun t : ℝ => (t, s))
      (by fun_prop) fun t ht => ⟨ht, Ioc_subset_Icc_self hs1⟩)
  have hin : h' 0 s ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y :=
    hc (by simpa [besideDart] using h0 s hs1)
  have hx : h (1 / 2) (η * s) ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := by
    have hend : h 1 (η * s) ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := by
      rw [connectedComponentIn_eq hin, ← h1 s]
      exact hline'.subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
        (by rintro _ ⟨t, ht, rfl⟩; exact hh'.off t ht s hs1)
        ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
    rw [connectedComponentIn_eq hend]
    exact hline.subset_connectedComponentIn ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hh.off t ht _ hηs) ⟨1 / 2, hhalf, rfl⟩
  rw [← regionOf_eq hP hx hxd]
  have hq : h 0 (η * s) ∈ P.cornerRegion (codeDart hP c) :=
    P.quarter_subset_cornerRegion _ (by simpa [besideDart] using hs.2.2 _ hηs)
  rw [CurvePair.cornerRegion, CurvePair.regionOf, connectedComponentIn_eq hq]
  exact connectedComponentIn_eq (hline.subset_connectedComponentIn
    ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact (hb t ht).2 _ hηs) ⟨1 / 2, hhalf, rfl⟩)

theorem endFamily_outerEnd (j : ZMod 4) : endFamily (outerEnd hP j) = false := by
  by_contra hf
  rw [Bool.not_eq_false] at hf
  refine isOuter_codeDart hP (none, j) (1 / 2) ⟨by norm_num, by norm_num⟩ (rim_subset_disc H ?_)
  have h := P.edgePath_mem_union (codeDart hP (none, j)) (1 / 2)
  rw [show P.family (codeDart hP (none, j)) = true from hf, hP.union_true] at h
  refine h.resolve_left fun hb => disjoint_right.1 (disjoint_betaSet_rim H)
    (rimPoint_mem_rim H j) ?_
  exact (edgePath_mem_of_family_true hP (e := codeDart hP (none, j)) hf (1 / 2)).1 hb

/-- The dart along the rim on the side `v` of the outer one. -/
def rimDart (j : ZMod 4) (v : Bool) : P.Dart :=
  (rimCrossing hP j, if v then outerEnd hP j + 1 else outerEnd hP j - 1)

/-- The edge of a dart along the rim runs in the corner on its side of the ray. -/
theorem edgePath_rimDart_mem (j : ZMod 4) (v : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    P.edgePath (rimDart hP j v) t ∈ (punctureChart H).symm ''
      sector (if v then j else j - 1) := by
  set e := rimDart hP j v with he
  set k := outerEnd hP j
  have hfk : endFamily (k - 1) = true := by
    have h1 := endFamily_add_one (k - 1)
    rw [sub_add_cancel, endFamily_outerEnd hP j] at h1
    simpa using h1.symm
  have hfam : P.family e = true := by
    cases v
    · exact hfk
    · show endFamily (k + 1) = true
      rw [endFamily_add_one, endFamily_outerEnd hP j]
      rfl
  have hrim : ∀ t, P.edgePath e t ∈ rim H := fun t => by
    have h := P.edgePath_mem_union e t
    rw [hfam, hP.union_true] at h
    refine h.resolve_left fun hb => disjoint_right.1 (disjoint_betaSet_rim H)
      (rimPoint_mem_rim H j) ?_
    exact (edgePath_mem_of_family_true hP hfam t).1 hb
  have hna : ∀ t ∈ Ioo (0 : ℝ) 1, P.edgePath e t ∉ H.alphaSet := fun t ht ha =>
    P.edgePath_not_mem_crossings e ht ((mem_crossings_iff hP).2 ⟨ha, Or.inr (hrim t)⟩)
  -- near its start the edge is on the side of the sector beside it
  obtain ⟨K, hK, hwedge⟩ := exists_rayWedge H j v
  set F := P.frame (rimCrossing hP j)
  obtain ⟨hps, hpu⟩ := endChart_rimPoint H j
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      P.edgePath e t ∈ (punctureChart H).symm '' sector (if v then j else j - 1) := by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((exists_outerEnd hP j).choose_spec.2 v)
    have hsrc : ∀ᶠ t in 𝓝[>] (0 : ℝ), P.edgePath e t ∈ H.endChart.source :=
      Eventually.of_forall fun t => ((mem_rim_iff H).1 (hrim t)).1
    have hlim : Tendsto (fun t => conj (ray H j) * H.endChart (P.edgePath e t)) (𝓝[>] 0)
        (𝓝 ((3 / 4 : ℝ) : ℂ)) := by
      have h1 : ContinuousAt (fun t => conj (ray H j) * H.endChart (P.edgePath e t)) 0 :=
        (continuous_const_mul _).continuousAt.comp ((H.endChart.continuousAt (by
          rw [P.edgePath_zero]; exact hps)).comp (P.continuous_edgePath e).continuousAt)
      have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [P.edgePath_zero, show (e.1 : H.Surface) = rimPoint H j from rfl, hpu, mul_left_comm,
        conj_ray_mul_ray, mul_one] at h2
    have hR := F.radius_pos
    have hl := (P.len_spec e).1
    filter_upwards [hlim.eventually ((show IsOpen {w : ℂ | sgn v * w.im < K * w.re} from
        isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by
          show sgn v * (((3 / 4 : ℝ) : ℂ)).im < K * (((3 / 4 : ℝ) : ℂ)).re
          simp [hK])),
      Ioo_mem_nhdsGT (div_pos (mul_pos hR (lt_min hδ one_pos)) hl), Ioo_mem_nhdsGT one_pos,
      hsrc] with t hK' htδ ht1 hs
    set a := P.len e * t / F.radius with hadef
    have ha : a ∈ Ioo (0 : ℝ) (min δ 1) := by
      refine ⟨div_pos (mul_pos hl ht1.1) hR, ?_⟩
      have := htδ.2
      rw [lt_div_iff₀ hl] at this
      rw [hadef, div_lt_iff₀ hR]
      linarith
    have hedge : P.edgePath e t = F.chart.symm ((a : ℂ) * dir e.2) :=
      P.edgePath_frameAxis e ht1.1.le (by
        have := (lt_min_iff.1 ha.2).2
        rwa [hadef, div_lt_one hR] at this)
    have hdn : ‖dir e.2‖ = 1 := by simp [dir]
    have hmem : (a : ℂ) * dir e.2 ∈ ball (0 : ℂ) (min δ 1) := by
      rw [mem_ball_zero_iff, norm_mul, hdn, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ha.1.le]
      exact ha.2
    -- the value on the axis is a limit of values in the sector
    have hge : 0 ≤ sgn v * (conj (ray H j) * H.endChart (P.edgePath e t)).im := by
      set w := fun ε : ℝ => (a : ℂ) * dir e.2 + (ε : ℂ) * dir k with hw
      have hw0 : Tendsto w (𝓝[>] 0) (𝓝 ((a : ℂ) * dir e.2)) :=
        ((by fun_prop : Continuous w).tendsto' 0 _ (by simp [hw])).mono_left nhdsWithin_le_nhds
      have hwin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w ε ∈ ball (0 : ℂ) (min δ 1) ∧
          w ε ∈ sector (if v then k else k - 1) := by
        filter_upwards [hw0.eventually (isOpen_ball.mem_nhds hmem), self_mem_nhdsWithin]
          with ε hε hεpos
        have hε0 : (0 : ℝ) < ε := hεpos
        refine ⟨hε, mem_sector_iff_dir.2 ⟨ball_subset_ball (min_le_right _ _) hε, ?_⟩⟩
        have hd : e.2 = if v then k + 1 else k - 1 := rfl
        rw [hw]
        cases v
        · simp only [Bool.false_eq_true, if_false] at hd ⊢
          rw [hd, show dir k = Complex.I * dir (k - 1) by rw [← dir_add_one, sub_add_cancel]]
          simp only [mul_add, mul_left_comm (conj (dir (k - 1))), conj_dir_mul_dir, mul_one]
          simp [ha.1, hε0]
        · simp only [↓reduceIte] at hd ⊢
          rw [hd, dir_add_one]
          simp only [mul_add, mul_left_comm (conj (dir k)), conj_dir_mul_dir, mul_one]
          simp [ha.1, hε0]
      have hT : ContinuousAt (fun z => sgn v * (conj (ray H j) *
          H.endChart (F.chart.symm z)).im) ((a : ℂ) * dir e.2) := by
        have h1 : ContinuousAt F.chart.symm ((a : ℂ) * dir e.2) := F.chart.continuousAt_symm
          (F.target_eq.symm ▸ ball_subset_ball (min_le_right _ _) hmem)
        exact continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
          (continuousAt_const.mul ((H.endChart.continuousAt (hedge ▸ hs)).comp h1)))
      rw [hedge]
      refine ge_of_tendsto (hT.tendsto.comp hw0) ?_
      filter_upwards [hwin] with ε hε
      exact (hball _ (ball_subset_ball (min_le_left _ _) hε.1) hε.2).le
    set z := H.endChart (P.edgePath e t)
    have hzn : ‖z‖ = 3 / 4 := ((mem_rim_iff H).1 (hrim t)).2
    have hne : sgn v * (conj (ray H j) * z).im ≠ 0 := fun h0 => by
      have him : (conj (ray H j) * z).im = 0 := (mul_eq_zero.1 h0).resolve_left (sgn_ne_zero v)
      have hK'' : (0 : ℝ) < K * (conj (ray H j) * z).re := by
        have h3 : sgn v * (conj (ray H j) * z).im < K * (conj (ray H j) * z).re := hK'
        rwa [him, mul_zero] at h3
      have hre := pos_of_mul_pos_right hK'' hK.le
      have hn : ‖conj (ray H j) * z‖ = 3 / 4 := by
        rw [norm_mul, Complex.norm_conj, ray, norm_polar zero_le_one, one_mul, hzn]
      have heq : conj (ray H j) * z = ((3 / 4 : ℝ) : ℂ) := by
        refine Complex.ext ?_ (by simp [him])
        rw [← hn, Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero,
          Real.sqrt_mul_self hre.le, Complex.ofReal_re]
      have hz : z = ((3 / 4 : ℝ) : ℂ) * ray H j := by
        have hu : ray H j * conj (ray H j) = 1 := by rw [mul_comm, conj_ray_mul_ray]
        linear_combination (ray H j) * heq - z * hu
      refine hna t ht1 ?_
      rw [← H.endChart.left_inv hs]
      show H.endChart.symm z ∈ _
      rw [hz, ← rimPoint_eq]
      exact rimPoint_mem_alphaSet H j
    rw [← H.endChart.left_inv hs]
    exact hwedge _ (hzn.trans_lt (by norm_num)) (lt_of_le_of_ne hge hne.symm) hK'
  -- the edge cannot change the corner
  obtain ⟨t₀, ht₀, ht₀'⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  have hopen : ∀ i : ZMod 4, IsOpen ((punctureChart H).symm '' sector i) := fun i => by
    refine (punctureChart H).symm.isOpen_image_of_subset_source ?_
      ((Manifold3.sector_subset_ball i).trans (punctureChart_target H).ge)
    simp only [sector, ofPred_and]
    exact (isOpen_lt continuous_norm continuous_const).inter ((isOpen_lt continuous_const
      (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop)))
  have hcon : IsPreconnected (P.edgePath e '' Ioo 0 1) :=
    isPreconnected_Ioo.image _ (P.continuous_edgePath e).continuousOn
  refine (?_ : P.edgePath e '' Ioo 0 1 ⊆ _) (mem_image_of_mem _ ht)
  refine hcon.subset_left_of_subset_union (hopen _)
    (isOpen_iUnion fun i : {i // i ≠ (if v then j else j - 1)} => hopen i) ?_ ?_
    ⟨P.edgePath e t₀, ⟨t₀, ht₀', rfl⟩, ht₀⟩
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    exact i.2 (eq_of_mem_punctureCorner H hi hx)
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, hi⟩ := exists_mem_punctureCorner H ((mem_rim_iff H).1 (hrim t)).1 (hna t ht)
    by_cases h : i = (if v then j else j - 1)
    exacts [Or.inl (h ▸ hi), Or.inr (mem_iUnion.2 ⟨⟨i, h⟩, hi⟩)]

/-- The corner after a rim corner is the next corner at the puncture. -/
theorem next_rimDart (j : ZMod 4) :
    P.dartMap.next (rimDart hP j false) = codeDart hP (none, j - 1) := by
  set e := rimDart hP j false
  rw [P.dartMap_next]
  have hfam : P.family e = true := by
    show endFamily (outerEnd hP j - 1) = true
    have h1 := endFamily_add_one (outerEnd hP j - 1)
    rw [sub_add_cancel, endFamily_outerEnd hP j] at h1
    simpa using h1.symm
  have hnb : (e.1 : H.Surface) ∉ H.betaSet :=
    disjoint_right.1 (disjoint_betaSet_rim H) (rimPoint_mem_rim H j)
  have hone : ((P.flipDart e).1 : H.Surface) ∉ H.betaSet := fun h => by
    rw [← P.edgePath_one e] at h
    exact hnb ((edgePath_mem_of_family_true hP hfam 1).1 h)
  obtain ⟨i, hi⟩ : ∃ i, rimCrossing hP i = (P.flipDart e).1 :=
    (crossing_cases hP _).resolve_left fun ⟨x, hx⟩ => hone (hx ▸ x.2.2)
  have hff : endFamily (P.flipDart e).2 = true := (P.flipDart_spec e).1.trans hfam
  obtain ⟨v, hv⟩ : ∃ v, P.flipDart e = rimDart hP i v := by
    have hk : (P.flipDart e).2 = outerEnd hP i + 1 ∨ (P.flipDart e).2 = outerEnd hP i - 1 := by
      have h0 := endFamily_outerEnd hP i
      revert h0 hff
      generalize (P.flipDart e).2 = a
      generalize outerEnd hP i = b
      revert a b
      decide
    rcases hk with hk | hk
    exacts [⟨true, Prod.ext hi.symm hk⟩, ⟨false, Prod.ext hi.symm hk⟩]
  have h1 := edgePath_rimDart_mem hP j false (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 := edgePath_rimDart_mem hP i v (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [← hv, P.edgePath_flipDart, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h2
  have hij := eq_of_mem_punctureCorner H h1 h2
  cases v
  · simp only [Bool.false_eq_true, if_false, sub_left_inj] at hij
    subst hij
    exact absurd hv (P.dartMap.flip_ne e)
  · simp only [Bool.false_eq_true, ↓reduceIte] at hij
    rw [hv, ← hij]
    exact Prod.ext rfl (add_sub_cancel_right _ _)

/-- A step of the pair from a corner of the code reaches the next one or its corner on the rim. -/
theorem next_codeDart (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) :
    P.dartMap.next (codeDart hP c) = codeDart hP (codeNext hP c) ∨
      (¬ IsOuter (P.dartMap.next (codeDart hP c)) ∧
        P.dartMap.next (P.dartMap.next (codeDart hP c)) = codeDart hP (codeNext hP c)) := by
  rw [P.dartMap_next (codeDart hP c), ← codeDart_codeEdge]
  rcases hc : codeEdge hP c with ⟨_ | x, j⟩
  · refine Or.inr ⟨fun hout => ?_, ?_⟩
    · have h := ((exists_outerEnd hP j).choose_spec.1 (outerEnd hP j - 1)).1 hout
      revert h
      show outerEnd hP j - 1 = outerEnd hP j → False
      generalize outerEnd hP j = a
      revert a
      decide
    · show P.dartMap.next (rimDart hP j false) = _
      rw [next_rimDart]
      simp [codeNext, besideDart, hc]
  · exact Or.inl (by simp [codeNext, besideDart, hc, codeDart])

/-- **In a region that is a disc the corners of the code form one face.** -/
theorem exists_iterate_codeNext_eq {y : H.Surface}
    (hR : Nonempty (↥(connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) ≃ₜ ball (0 : ℂ) 1))
    {c c' : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4}
    (hc : codeCorner hP c ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y)
    (hc' : codeCorner hP c' ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) :
    ∃ n : ℕ, (codeNext hP)^[n] c = c' := by
  obtain ⟨φ⟩ := hR
  obtain ⟨ψ⟩ := nonempty_homeomorph_diff_disc H y
  have he := cornerRegion_codeDart hP hc
  have hx : P.regionOf (P.cornerPoint (codeDart hP c)) =
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y \ disc H (3 / 4) := he
  have hdisc : Nonempty (P.regionOf (P.cornerPoint (codeDart hP c)) ≃ₜ ball (0 : ℂ) 1) :=
    ⟨((Homeomorph.setCongr hx).trans ψ.symm).trans φ⟩
  obtain ⟨m, hm⟩ := (P.sameCycle_of_isDisc hdisc (e := codeDart hP c) (e' := codeDart hP c') rfl
    ((cornerRegion_codeDart hP hc').trans hx.symm)).exists_nat_pow_eq
  have key : ∀ m : ℕ, ∃ n, (P.dartMap.next ^ m) (codeDart hP c) =
      codeDart hP ((codeNext hP)^[n] c) ∨ (P.dartMap.next ^ m) (codeDart hP c) =
        P.dartMap.next (codeDart hP ((codeNext hP)^[n] c)) := fun m => by
    induction m with
    | zero => exact ⟨0, Or.inl rfl⟩
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨n, h | h⟩ := ih
      · exact ⟨n, Or.inr (by rw [h])⟩
      · rcases next_codeDart hP ((codeNext hP)^[n] c) with h' | ⟨-, h'⟩
        · refine ⟨n + 1, Or.inr ?_⟩
          rw [h, h', Function.iterate_succ_apply']
        · refine ⟨n + 1, Or.inl ?_⟩
          rw [h, h', Function.iterate_succ_apply']
  obtain ⟨n, h | h⟩ := key m
  · exact ⟨n, (codeDart_injective hP (hm.symm.trans h)).symm⟩
  · rcases next_codeDart hP ((codeNext hP)^[n] c) with h' | ⟨h', -⟩
    · refine ⟨n + 1, (codeDart_injective hP ?_).symm⟩
      rw [← hm, h, h', Function.iterate_succ_apply']
    · exact absurd (h ▸ hm.symm ▸ isOuter_codeDart hP c') h'

end FloerTheory.BorderedUniqueness.NiceCode
