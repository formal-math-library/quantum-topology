/-
The sides of a line field along the boundary, read in a side patch.
-/
import Canon.Lemmas.HandleCalculus.LineField.RaySign
import Canon.Lemmas.FurtherTheory.RegionGleam.SideMatching

/-!
# Sides of a line field

A chart of a line field at a boundary point has pushed points on both sides of its plane near
every boundary point around, and each side is connected near the centre.  So in a side patch there
is a sign `σ` with the side of sign `s` off the graph of sign `σ s`: off a vertex each side lies on
one graph, and at a vertex a side that met a graph and left it would cross the triple line, on
which the coordinate has one sign near the vertex.

## Main definitions

* `FurtherTheory.RegionGleam.IsFieldChart`: charts with these properties.

## Main results

* `FurtherTheory.RegionGleam.IsFieldChart.exists_side`: the sign.
* `FurtherTheory.RegionGleam.isFieldChart_of_lifts`: line fields have such charts.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

/-- The part of `X` near the centre on the side `s` of the plane of a chart. -/
def sideSet {E : Type*} (X : Set E) (g : (Fin 4 → ℝ) → E) (δ s : ℝ) : Set (Fin 4 → ℝ) :=
  {x | ‖x‖ ≤ δ ∧ g x ∈ X ∧ 0 < s * x 2}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {y : Fin k → ℝ}
  {g gL : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N NL : Set (Fin k → ℝ)}

/-- An adapted chart at `y` with connected sides and with points of `X` on both sides near every
boundary point around. -/
structure IsFieldChart (W X : Set E) (C : SimplicialComplex ℝ (Fin k → ℝ)) (f : (Fin k → ℝ) → E)
    (y : Fin k → ℝ) (gL : (Fin 4 → ℝ) → E) (NL : Set (Fin k → ℝ)) : Prop where
  adapted : IsAdaptedChart W X C.space f y gL NL
  isPreconnected : ∀ s : ℝ, |s| = 1 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsPreconnected (sideSet X gL δ s)
  points : ∀ s : ℝ, |s| = 1 → ∀ w ∈ NL ∩ (C.boundary 2).space,
    ∀ U ∈ 𝓝 (cubeCoord gL (f w)), ∃ x ∈ U, gL x ∈ X ∧ 0 < s * x 2

omit [DecidableEq E] in
/-- An adapted chart with connected sides in which a line field has lifts is a field chart. -/
theorem isFieldChart_of_lifts {W X : Set E} {ε : ℝ} {a b : (Fin k → ℝ) → ℝ → Fin 4 → ℝ}
    (hA : IsAdaptedChart W X C.space f y gL NL) (htwo : IsTwoSided X gL) (hε : 0 < ε)
    (hc : ContinuousOn (fun z : (Fin k → ℝ) × ℝ => (a z.1 z.2, b z.1 z.2)) (NL ×ˢ Icc 0 ε))
    (h0 : ∀ w ∈ NL, a w 0 ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ b w 0 ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧
      gL (a w 0) = f w ∧ gL (b w 0) = f w)
    (hs : ∀ w ∈ NL ∩ (C.boundary 2).space, ∀ t ∈ Ioc (0 : ℝ) ε,
      gL (a w t) ∈ X ∧ gL (b w t) ∈ X ∧ a w t 2 * b w t 2 < 0) :
    IsFieldChart W X C f y gL NL := by
  refine ⟨hA, fun s hs1 => ?_, fun s hs1 w hw U hU => ?_⟩
  · filter_upwards [htwo] with δ hδ
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hs1 with rfl | rfl
    · simpa [sideSet] using hδ.1
    · simpa [sideSet] using hδ.2
  · obtain ⟨ha0, hb0, hga, hgb⟩ := h0 w hw.1
    have hinv : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, gL q = f w → q = cubeCoord gL (f w) :=
      fun q hq e => by rw [← e]; exact (hA.1.1.leftInvOn_invFunOn hq).symm
    have hlim : ∀ c : (Fin k → ℝ) → ℝ → Fin 4 → ℝ, c w 0 ∈ Icc (-1 : Fin 4 → ℝ) 1 →
        gL (c w 0) = f w →
        ContinuousOn (fun z : (Fin k → ℝ) × ℝ => c z.1 z.2) (NL ×ˢ Icc 0 ε) →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), c w t ∈ U := fun c h1 h2 h3 => by
      have hcw : ContinuousWithinAt (fun t => c w t) (Icc 0 ε) 0 :=
        (h3 (w, 0) ⟨hw.1, left_mem_Icc.2 hε.le⟩).comp
          (continuous_const.prodMk continuous_id).continuousWithinAt fun t ht => ⟨hw.1, ht⟩
      rw [← nhdsWithin_Ioc_eq_nhdsGT hε]
      exact (hcw.mono Ioc_subset_Icc_self).eventually_mem
        (show U ∈ 𝓝 (c w 0) by rw [hinv _ h1 h2]; exact hU)
    obtain ⟨t, hta, htb, ht⟩ := ((hlim a ha0 hga (continuous_fst.comp_continuousOn hc)).and
      ((hlim b hb0 hgb (continuous_snd.comp_continuousOn hc)).and (Ioc_mem_nhdsGT hε))).exists
    obtain ⟨haX, hbX, hab⟩ := hs w hw t ht
    rcases lt_trichotomy (s * a w t 2) 0 with h | h | h
    · refine ⟨_, htb, hbX, ?_⟩
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hs1 with e | e <;> rw [e] at h ⊢ <;> nlinarith
    · rcases mul_eq_zero.1 h with e | e
      · simp [e] at hs1
      · simp [e] at hab
    · exact ⟨_, hta, haX, h⟩

namespace IsFieldChart

variable (hF : IsFieldChart W.space X C f y gL NL) (hc : IsSheetChart ω X C f g κ O N)
  (h : IsCutSurface X (regionAt X x₀) C f) (hy : y ∈ N)
include hF hc h hy

omit h in
/-- Coordinates of the field chart near the point, from those of the patch. -/
theorem eventually_back {S : Set (Fin 4 → ℝ)} (hS : S ∈ 𝓝 (0 : Fin 4 → ℝ)) :
    ∀ᶠ q in 𝓝 (sheetPoint (sheetParam g f y)), q ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧
      cubeCoord gL (g q) ∈ S ∧ gL (cubeCoord gL (g q)) = g q := by
  obtain ⟨hPL, -, hn, h0, -⟩ := hF.adapted
  obtain ⟨-, hg, -, hnorm⟩ := hc.param_spec hy
  set p := sheetPoint (sheetParam g f y)
  have hcube : Icc (-1 : Fin 4 → ℝ) 1 ∈ 𝓝 p := closedBall_zero_one_eq ▸
    closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (hnorm.trans_lt (by norm_num)))
  have hlim : Tendsto g (𝓝 p) (𝓝[W.space] f y) := tendsto_nhdsWithin_iff.2
    ⟨hg ▸ hc.patch.isPositive.1.continuousOn.continuousAt hcube,
      Eventually.mono hcube fun q hq => hc.patch.image_subset (mem_image_of_mem g hq)⟩
  have hinv := hPL.continuousOn_invFunOn isCompact_Icc (f y) (h0 ▸ mem_image_of_mem gL (by simp))
  have hy0 : Function.invFunOn gL (Icc (-1) 1) (f y) = 0 := by
    rw [← h0]; exact hPL.1.leftInvOn_invFunOn (by simp)
  rw [ContinuousWithinAt, hy0] at hinv
  filter_upwards [hcube, hlim.eventually (nhdsWithin_le_of_mem hn (hinv.eventually_mem hS)),
    hlim.eventually hn] with q hq h1 h2
  exact ⟨hq, h1, Function.invFunOn_eq h2⟩

/-- Near the centre of the field chart: the patch and the correspondence of the sheets. -/
theorem exists_domain :
    ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ (0 : Fin 4 → ℝ) ∈ U ∧ U ⊆ ball 0 1 ∧
      ContinuousOn (sideTransition gL g) U ∧
      sideTransition gL g 0 = sheetPoint (sheetParam g f y) ∧
      ∀ x ∈ U, g (sideTransition gL g x) = gL x ∧
        cubeCoord gL (g (sideTransition gL g x)) = x ∧
        (gL x ∈ X ↔ InModel κ (sideTransition gL g x)) ∧
        (InSheet κ (sideTransition gL g x) → x 2 = 0 ∧ x 3 = 0) := by
  obtain ⟨hPL, hW, -, h0, hNC, hNn, -, hflat, -⟩ := hF.adapted
  obtain ⟨r, hr, hcov⟩ := hc.exists_preimage h hy hNn
  have hcb : ball (0 : Fin 4 → ℝ) 1 ⊆ Icc (-1) 1 :=
    closedBall_zero_one_eq ▸ ball_subset_closedBall
  set U₁ := ball (0 : Fin 4 → ℝ) 1 ∩ gL ⁻¹' O
  have hU₁ : IsOpen U₁ :=
    (hPL.continuousOn.mono hcb).isOpen_inter_preimage isOpen_ball hc.patch.isOpen
  have hspec : ∀ x ∈ U₁, gL x ∈ O ∩ W.space := fun x hx =>
    ⟨hx.2, hW (mem_image_of_mem gL (hcb hx.1))⟩
  have hH : ContinuousOn (sideTransition gL g) U₁ :=
    hc.patch.continuousOn_coord.comp (hPL.continuousOn.mono fun x hx => hcb hx.1) fun x hx =>
      hc.patch.inter_subset_image (hspec x hx)
  have hH0 : sideTransition gL g 0 = sheetPoint (sheetParam g f y) := by
    rw [sideTransition, h0, (hc.param_spec hy).1]
  refine ⟨U₁ ∩ sideTransition gL g ⁻¹' (planeCoord ⁻¹' ball (sheetParam g f y) r),
    hH.isOpen_inter_preimage hU₁ (continuous_planeCoord.isOpen_preimage _ isOpen_ball),
    ⟨⟨mem_ball_self one_pos, show gL 0 ∈ O from h0 ▸ (hc.mem y hy).1.1⟩, ?_⟩,
    fun x hx => hx.1.1, hH.mono inter_subset_left, hH0, fun x hx => ?_⟩
  · rw [mem_preimage, mem_preimage, hH0, planeCoord_sheetPoint]
    exact mem_ball_self hr
  obtain ⟨h1, -, h3⟩ := hc.patch.coord_spec (hspec x hx.1)
  refine ⟨h1, ?_, ?_, fun hS => ?_⟩
  · rw [sideTransition, h1]
    exact hPL.1.leftInvOn_invFunOn (hcb hx.1.1)
  · rw [← h1, sideTransition]
    exact (Iff.of_eq (by rw [h1])).trans (hc.patch.mem_iff _ h3)
  · obtain ⟨w, ⟨hwN, hwL⟩, hw⟩ := hcov _ hx.2 hS.2.2
    obtain ⟨q, hq, hq0, hqw⟩ := hflat w hwL
    have hxw : gL x = f w := by
      rw [← h1]
      conv_lhs => rw [show cubeCoord g (gL x) = sheetPoint (sheetParam g f w) from
        hw ▸ hS.eq_sheetPoint]
      exact (hc.param_spec hwN).2.1
    obtain rfl := hPL.1 (hcb hx.1.1) hq (hxw.trans hqw.symm)
    exact ⟨congrArg Complex.re hq0, congrArg Complex.im hq0⟩

/-- Every side comes arbitrarily close to every nearby point of the edges. -/
theorem eventually_edge {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hU0 : (0 : Fin 4 → ℝ) ∈ U)
    (hUc : ContinuousOn (sideTransition gL g) U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝 (sheetParam g f y), sideFun κ e = 0 → e ∉ sheetCore κ →
      ∀ S : Set (Fin 4 → ℝ), IsOpen S → sheetPoint e ∈ S → ∀ s : ℝ, |s| = 1 →
        ∃ x ∈ sideSet X gL δ s, x ∈ U ∧ sideTransition gL g x ∈ S := by
  obtain ⟨hPL, -, -, h0, hNC, hNn, -, hflat, -⟩ := hF.adapted
  have hcoord : ContinuousWithinAt (fun w => cubeCoord gL (f w)) NL y := by
    refine ((hPL.continuousOn_invFunOn isCompact_Icc).comp (h.continuousOn.mono hNC)
      fun w hw => ?_) y (mem_of_mem_nhdsWithin (hc.subset hy) hNn)
    obtain ⟨q, hq, -, hqw⟩ := hflat w hw
    exact ⟨q, hq, hqw⟩
  have hy0 : cubeCoord gL (f y) = 0 := by
    rw [← h0]; exact hPL.1.leftInvOn_invFunOn (by simp)
  have hM : NL ∩ (fun w => cubeCoord gL (f w)) ⁻¹' (ball 0 δ ∩ U) ∈ 𝓝[C.space] y :=
    inter_mem hNn (nhdsWithin_le_of_mem hNn (hcoord ((isOpen_ball.inter hU).mem_nhds
      (show cubeCoord gL (f y) ∈ _ by rw [hy0]; exact ⟨mem_ball_self hδ, hU0⟩))))
  obtain ⟨r, hr, hcov⟩ := hc.exists_preimage h hy hM
  filter_upwards [ball_mem_nhds _ hr] with e he he0 hen S hS heS s hs
  obtain ⟨w, ⟨hwN, hwL, hwδ, hwU⟩, rfl⟩ := hcov e he he0
  have hb : w ∈ (C.boundary 2).space := (hc.mem_boundary_iff h hwN).2 hen
  obtain ⟨q, hq, -, hqw⟩ := hflat w hwL
  have hgw : gL (cubeCoord gL (f w)) = f w := Function.invFunOn_eq ⟨q, hq, hqw⟩
  have hHw : sideTransition gL g (cubeCoord gL (f w)) ∈ S := by
    rw [sideTransition, hgw, (hc.param_spec hwN).1]
    exact heS
  obtain ⟨x, ⟨⟨hxδ, hxU⟩, hxS⟩, hxX, hxs⟩ := hF.points s hs w ⟨hwL, hb⟩
    ((ball 0 δ ∩ U) ∩ sideTransition gL g ⁻¹' S)
    (inter_mem ((isOpen_ball.inter hU).mem_nhds ⟨hwδ, hwU⟩)
      ((hUc.continuousAt (hU.mem_nhds hwU)).preimage_mem_nhds (hS.mem_nhds hHw)))
  exact ⟨x, ⟨(mem_ball_zero_iff.1 hxδ).le, hxX, hxs⟩, hxU, hxS⟩

/-- Off a vertex each side is on a graph of its own. -/
theorem exists_side_of_noncorner (hb : y ∈ (C.boundary 2).space)
    (hv : κ = 2 → sheetParam g f y ≠ 0) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ᶠ x in 𝓝 (0 : Fin 4 → ℝ), gL x ∈ X → ∀ s : ℝ, |s| = 1 →
      0 < s * x 2 → sideCoord κ (σ * s) (sideTransition gL g x) ≠ 0 := by
  obtain ⟨U, hU, hU0, hUb, hHc, hH0, hUs⟩ := hF.exists_domain hc h hy
  set u := sheetParam g f y
  set H := sideTransition gL g
  have hn := (hc.mem_boundary_iff h hy).1 hb
  obtain ⟨r, hr, hconv, hgraphs⟩ := exists_ball_frontier (hc.param_spec hy).2.2.1 hn hv
  have hHr : ∀ᶠ x in 𝓝 (0 : Fin 4 → ℝ), x ∈ U ∧ planeCoord (H x) ∈ ball u r :=
    (Filter.eventually_mem_set.2 (hU.mem_nhds hU0)).and
      ((hHc.continuousAt (hU.mem_nhds hU0)).eventually (p := fun q => planeCoord q ∈ ball u r) (by
        rw [hH0]
        exact continuous_planeCoord.continuousAt.preimage_mem_nhds
          (by rw [planeCoord_sheetPoint]; exact ball_mem_nhds _ hr)))
  have hoff : ∀ x, x ∈ U → planeCoord (H x) ∈ ball u r → gL x ∈ X → ∀ s : ℝ, 0 < s * x 2 →
      sideFun κ (planeCoord (H x)) < 0 ∧ H x 2 ≠ 0 ∧
        ∀ τ : ℝ, (τ = 1 ∧ H x 2 < 0 ∨ τ = -1 ∧ 0 < H x 2) → sideCoord κ τ (H x) = 0 := by
    intro x hxU hxr hxX s hs
    have hm := (hUs x hxU).2.2.1.1 hxX
    have habs : |H x 2| = -sideFun κ (planeCoord (H x)) := (hgraphs _ hxr).1 hm.2
    have hneg : sideFun κ (planeCoord (H x)) < 0 := lt_of_le_of_ne (sideFun_nonpos _ _) fun e => by
      rw [((hUs x hxU).2.2.2 (hm.inSheet e)).1, mul_zero] at hs
      exact lt_irrefl _ hs
    refine ⟨hneg, fun e => by rw [e, abs_zero] at habs; linarith, ?_⟩
    rintro τ (⟨rfl, ht⟩ | ⟨rfl, ht⟩) <;> refine sideCoord_eq_zero_iff.2 ⟨?_, hm.1⟩
    · rw [abs_of_neg ht] at habs; linarith
    · rw [abs_of_pos ht] at habs; linarith
  -- each side lies on one graph
  have one : ∀ s : ℝ, |s| = 1 → ∃ τ : ℝ, |τ| = 1 ∧ ∀ᶠ x in 𝓝 (0 : Fin 4 → ℝ),
      gL x ∈ X → 0 < s * x 2 → sideCoord κ τ (H x) = 0 ∧ sideFun κ (planeCoord (H x)) < 0 := by
    intro s hs
    obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.mem_nhds_iff.1 hHr
    obtain ⟨δ, hconn, hδ, hδlt⟩ :=
      ((hF.isPreconnected s hs).and (Ioo_mem_nhdsGT hδ₀)).exists
    have hS : ∀ x ∈ sideSet X gL δ s, x ∈ U ∧ planeCoord (H x) ∈ ball u r := fun x hx =>
      hsub (mem_ball_zero_iff.2 (hx.1.trans_lt hδlt))
    have hconnH : IsPreconnected (H '' sideSet X gL δ s) :=
      hconn.image _ (hHc.mono fun x hx => (hS x hx).1)
    rcases isPreconnected_iff_subset_of_disjoint.1 hconnH {q | q 2 < 0} {q | 0 < q 2}
        (isOpen_lt (continuous_apply 2) continuous_const)
        (isOpen_lt continuous_const (continuous_apply 2))
        (by
          rintro _ ⟨x, hx, rfl⟩
          exact lt_or_gt_of_ne (hoff x (hS x hx).1 (hS x hx).2 hx.2.1 s hx.2.2).2.1)
        (eq_empty_of_forall_notMem fun q ⟨_, h1, h2⟩ => lt_asymm (show q 2 < 0 from h1) h2)
      with hside | hside
    · refine ⟨1, abs_one, ?_⟩
      filter_upwards [closedBall_mem_nhds (0 : Fin 4 → ℝ) hδ, hHr] with x hxδ hxU hxX hxs
      obtain ⟨h1, -, h3⟩ := hoff x hxU.1 hxU.2 hxX s hxs
      exact ⟨h3 1 (.inl ⟨rfl, hside ⟨x, ⟨mem_closedBall_zero_iff.1 hxδ, hxX, hxs⟩, rfl⟩⟩), h1⟩
    · refine ⟨-1, by norm_num, ?_⟩
      filter_upwards [closedBall_mem_nhds (0 : Fin 4 → ℝ) hδ, hHr] with x hxδ hxU hxX hxs
      obtain ⟨h1, -, h3⟩ := hoff x hxU.1 hxU.2 hxX s hxs
      exact ⟨h3 _ (.inr ⟨rfl, hside ⟨x, ⟨mem_closedBall_zero_iff.1 hxδ, hxX, hxs⟩, rfl⟩⟩), h1⟩
  obtain ⟨τ, hτ, hpos⟩ := one 1 abs_one
  obtain ⟨τ', hτ', hneg⟩ := one (-1) (by norm_num)
  -- the two graphs differ
  have hne : τ ≠ τ' := by
    rintro rfl
    have hboth : ∀ᶠ x in 𝓝 (0 : Fin 4 → ℝ), x ∈ U ∧ (gL x ∈ X → x 2 ≠ 0 →
        sideCoord κ τ (H x) = 0 ∧ sideFun κ (planeCoord (H x)) < 0) := by
      filter_upwards [hU.mem_nhds hU0, hpos, hneg] with x hxU hp hm
      refine ⟨hxU, fun hX h2 => ?_⟩
      rcases h2.lt_or_gt with hlt | hlt
      · exact hm hX (by linarith)
      · exact hp hX (by linarith)
    obtain ⟨ρ₀, hρ₀, hρ₀sub⟩ := Metric.mem_nhds_iff.1 hboth
    -- the other graph lies in the plane near the point
    have hflatX : ∀ x ∈ ball (0 : Fin 4 → ℝ) ρ₀, gL x ∈ X → x 3 = 0 := fun x hx hX =>
      hF.adapted.2.2.2.2.2.2.2.2 x
        (closedBall_zero_one_eq ▸ ball_subset_closedBall (hUb (hρ₀sub hx).1)) hX
    have hgr : ∀ σ, graphPoint κ σ u = sheetPoint u := fun σ =>
      IsSidePatch.graphPoint_eq_sheetPoint (hc.param_spec hy).2.2.1 σ
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1
      (inter_mem (((continuous_graphPoint κ τ).tendsto' u _ (hgr τ)).eventually
          (hF.eventually_back hc hy (ball_mem_nhds 0 hρ₀)))
        (((continuous_graphPoint κ (-τ)).tendsto' u _ (hgr _)).eventually
          (hF.eventually_back hc hy (ball_mem_nhds 0 hρ₀))))
    have hback : ∀ σ, (σ = τ ∨ σ = -τ) → ∀ v ∈ ball u ρ,
        cubeCoord gL (g (graphPoint κ σ v)) ∈ ball 0 ρ₀ ∧
          gL (cubeCoord gL (g (graphPoint κ σ v))) ∈ X ∧
          H (cubeCoord gL (g (graphPoint κ σ v))) = graphPoint κ σ v := by
      intro σ hσ v hv
      have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simpa using hτ
      obtain ⟨hq, hin, hgg⟩ : graphPoint κ σ v ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧
          cubeCoord gL (g (graphPoint κ σ v)) ∈ ball 0 ρ₀ ∧
            gL (cubeCoord gL (g (graphPoint κ σ v))) = g (graphPoint κ σ v) := by
        rcases hσ with rfl | rfl
        exacts [(hρsub hv).1, (hρsub hv).2]
      refine ⟨hin, by rw [hgg]; exact hc.patch.graphPoint_mem hσ1 hq, ?_⟩
      show cubeCoord g (gL _) = _
      rw [hgg, hc.patch.coord_apply hq]
    have hplane : ∀ v ∈ ball u ρ, cubeCoord gL (g (graphPoint κ (-τ) v)) 2 = 0 := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := hback _ (.inr rfl) v hv
      by_contra h20
      obtain ⟨h4, h5⟩ := (hρ₀sub h1).2 h2 h20
      rw [h3] at h4 h5
      have := eq_of_sideCoord h5.ne h4 (sideCoord_graphPoint κ (-τ) v)
      have h0 : τ = 0 := by linarith
      simp [h0] at hτ
    -- so it covers the plane near the centre
    let ψ : ℂ → ℂ := fun v => planeCoord (cubeCoord gL (g (graphPoint κ (-τ) v)))
    have hψc : ContinuousOn ψ (ball u ρ) := by
      refine continuous_planeCoord.comp_continuousOn
        ((hF.adapted.1.continuousOn_invFunOn isCompact_Icc).comp
          (hc.patch.isPositive.1.continuousOn.comp (continuous_graphPoint κ (-τ)).continuousOn
            fun v hv => (hρsub hv).2.1) fun v hv => ?_)
      exact ⟨_, closedBall_zero_one_eq ▸
        ball_subset_closedBall (hUb (hρ₀sub (hρsub hv).2.2.1).1), (hρsub hv).2.2.2⟩
    have hψspec : ∀ v ∈ ball u ρ, cubeCoord gL (g (graphPoint κ (-τ) v)) = sheetPoint (ψ v) := by
      intro v hv
      obtain ⟨h1, h2, -⟩ := hback _ (.inr rfl) v hv
      ext i
      fin_cases i <;> simp [ψ, sheetPoint, planeCoord, hplane v hv, hflatX _ h1 h2]
    have hψi : InjOn ψ (ball u ρ) := fun v hv w hw e => by
      rw [← planeCoord_graphPoint κ (-τ) v, ← (hback _ (.inr rfl) v hv).2.2, hψspec v hv, e,
        ← hψspec w hw, (hback _ (.inr rfl) w hw).2.2, planeCoord_graphPoint]
    have hψ0 : ψ u = 0 := by
      show planeCoord (cubeCoord gL (g (graphPoint κ (-τ) u))) = 0
      rw [hgr, (hc.param_spec hy).2.1, ← hF.adapted.2.2.2.1,
        show cubeCoord gL (gL 0) = 0 from hF.adapted.1.1.leftInvOn_invFunOn (by simp)]
      rfl
    have himg : ψ '' ball u ρ ∈ 𝓝 (0 : ℂ) := hψ0 ▸
      (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_ball hψc hψi).mem_nhds
        (mem_image_of_mem ψ (mem_ball_self hρ))
    -- so the first graph is off the plane, on one side
    have hlim : Tendsto (fun v => planeCoord (cubeCoord gL (g (graphPoint κ τ v)))) (𝓝 u)
        (𝓝 (0 : ℂ)) :=
      fun S hS => ((continuous_graphPoint κ τ).tendsto' u _ (hgr τ)).eventually
        (hF.eventually_back hc hy (continuous_planeCoord.continuousAt.preimage_mem_nhds
          (show S ∈ 𝓝 (planeCoord 0) from hS))) |>.mono fun v hv => hv.2.1
    obtain ⟨ρ', hρ', hρ'sub⟩ := Metric.mem_nhds_iff.1 (inter_mem
      (inter_mem (hlim himg) (ball_mem_nhds u hρ)) (ball_mem_nhds u hr))
    set K := ball u ρ' ∩ {v | sideFun κ v < 0}
    have hKc : Convex ℝ K := by
      have : K = ball u ρ' ∩ (ball u r ∩ {v | sideFun κ v < 0}) := by
        ext v
        exact ⟨fun hv => ⟨hv.1, (hρ'sub hv.1).2, hv.2⟩, fun hv => ⟨hv.1, hv.2.2⟩⟩
      exact this ▸ (convex_ball _ _).inter hconv
    have hK2 : ∀ v ∈ K, cubeCoord gL (g (graphPoint κ τ v)) 2 ≠ 0 := by
      intro v ⟨hv, hv2⟩ h20
      obtain ⟨⟨⟨w, hw, hwe⟩, hvρ⟩, -⟩ := hρ'sub hv
      obtain ⟨h1, h2, h3⟩ := hback _ (.inl rfl) v hvρ
      have e : cubeCoord gL (g (graphPoint κ τ v)) = sheetPoint (ψ w) := by
        rw [hwe]
        ext i
        fin_cases i <;> simp [sheetPoint, planeCoord, h20, hflatX _ h1 h2]
      rw [← hψspec w hw] at e
      have e' := congrArg H e
      rw [h3, (hback _ (.inr rfl) w hw).2.2] at e'
      have hwv : w = v := by
        rw [← planeCoord_graphPoint κ (-τ) w, ← e', planeCoord_graphPoint]
      subst hwv
      have := eq_of_sideCoord (q := graphPoint κ τ w) (by
          rw [planeCoord_graphPoint]; exact ne_of_lt hv2)
        (sideCoord_graphPoint κ τ w) (e' ▸ sideCoord_graphPoint κ (-τ) w)
      have h0 : τ = 0 := by linarith
      simp [h0] at hτ
    have hKcont : ContinuousOn (fun v => cubeCoord gL (g (graphPoint κ τ v)) 2) K := by
      refine (continuous_apply (2 : Fin 4)).comp_continuousOn
        ((hF.adapted.1.continuousOn_invFunOn isCompact_Icc).comp
          (hc.patch.isPositive.1.continuousOn.comp (continuous_graphPoint κ τ).continuousOn
            fun v hv => (hρsub (hρ'sub hv.1).1.2).1.1) fun v hv => ?_)
      exact ⟨_, closedBall_zero_one_eq ▸ ball_subset_closedBall
        (hUb (hρ₀sub (hρsub (hρ'sub hv.1).1.2).1.2.1).1), (hρsub (hρ'sub hv.1).1.2).1.2.2⟩
    -- but both sides have points on it
    have hex : ∀ s : ℝ, |s| = 1 → ∃ v ∈ K, 0 < s * cubeCoord gL (g (graphPoint κ τ v)) 2 := by
      intro s hs
      obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hboth
      obtain ⟨x, ⟨-, hxX, hxs⟩, ⟨hxU, hxb⟩, hxS⟩ := (hF.eventually_edge hc h hy
        ((hU.inter isOpen_ball)) ⟨hU0, mem_ball_self hδ⟩ (hHc.mono inter_subset_left)
        one_pos).self_of_nhds (hc.param_spec hy).2.2.1 hn (planeCoord ⁻¹' ball u ρ')
        (continuous_planeCoord.isOpen_preimage _ isOpen_ball)
        (by rw [mem_preimage, planeCoord_sheetPoint]; exact mem_ball_self hρ') s hs
      have h2 : x 2 ≠ 0 := fun e => by rw [e, mul_zero] at hxs; exact lt_irrefl _ hxs
      obtain ⟨h4, h5⟩ := (hδsub hxb).2 hxX h2
      refine ⟨planeCoord (H x), ⟨hxS, h5⟩, ?_⟩
      rwa [← eq_graphPoint_of_sideCoord h4, (hUs x hxU).2.1]
    obtain ⟨a, haK, ha⟩ := hex 1 abs_one
    obtain ⟨b, hbK, hb'⟩ := hex (-1) (by norm_num)
    obtain ⟨c, hcK, hc0⟩ := hKc.isPreconnected.intermediate_value hbK haK hKcont
      (show (0 : ℝ) ∈ Icc (cubeCoord gL (g (graphPoint κ τ b)) 2)
        (cubeCoord gL (g (graphPoint κ τ a)) 2) from ⟨by linarith, by linarith⟩)
    exact hK2 c hcK hc0
  -- conclusion
  refine ⟨-τ, by simpa using hτ, ?_⟩
  filter_upwards [hpos, hneg] with x hp hm hX s hs hxs h0
  have hkey : ∀ τ₁ : ℝ, sideCoord κ τ₁ (H x) = 0 ∧ sideFun κ (planeCoord (H x)) < 0 →
      τ₁ = -τ * s := fun τ₁ hh => eq_of_sideCoord hh.2.ne hh.1 h0
  rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hs with rfl | rfl
  · have h1 := hkey τ (hp hX hxs)
    have : τ = 0 := by linarith
    simp [this] at hτ
  · exact hne (by linarith [hkey τ' (hm hX hxs)])

/-- At a vertex each side is off one of the graphs. -/
theorem exists_side_of_corner (hκ : κ = 2) (hu : sheetParam g f y = 0) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ᶠ x in 𝓝 (0 : Fin 4 → ℝ), gL x ∈ X → ∀ s : ℝ, |s| = 1 →
      0 < s * x 2 → sideCoord κ (σ * s) (sideTransition gL g x) ≠ 0 := by
  subst hκ
  obtain ⟨U, hU, hU0, hUb, hHc, hH0, hUs⟩ := hF.exists_domain hc h hy
  set H := sideTransition gL g
  have hback := fun S hS => hu ▸ hF.eventually_back hc hy (S := S) hS
  have hsp0 : sheetPoint (0 : ℂ) = 0 := by ext i; fin_cases i <;> simp [sheetPoint]
  -- on the triple lines the coordinate has a sign
  have hray : ∀ σ : ℝ, ∃ s : ℝ, |s| = 1 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      s * cubeCoord gL (g (graphPoint 2 σ (0 - ⟨t, t⟩))) 2 ≤ 0 := by
    intro σ
    obtain ⟨U', hU'sub, hU'o, hU'0⟩ := _root_.mem_nhds_iff.1
      (hsp0 ▸ hback (Icc (-1) 1) (closedBall_zero_one_eq ▸ closedBall_mem_nhds 0 one_pos))
    have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t • ![-1, -1, -2 * σ, (0 : ℝ)] = graphPoint 2 σ (0 - ⟨t, t⟩) :=
      eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => by
        have : sideFun 2 (-⟨t, t⟩ : ℂ) = 2 * -t := by simp [sideFun, ht.le]
        ext i
        fin_cases i <;> simp [graphPoint, this]
        ring
    rcases eventually_sign_along_ray hc.patch.isPositive.1 hF.adapted.1 hU'o hU'0
        (fun q hq => (hU'sub hq).1)
        (fun q hq => ⟨_, (hU'sub hq).2.1, (hU'sub hq).2.2⟩) ![-1, -1, -2 * σ, (0 : ℝ)] 2
      with hs | hs
    · refine ⟨-1, by norm_num, (hd.and hs).mono fun t ht => ?_⟩
      have := ht.2
      rw [ht.1] at this
      show -1 * Function.invFunOn gL (Icc (-1) 1) _ 2 ≤ 0
      linarith
    · refine ⟨1, abs_one, (hd.and hs).mono fun t ht => ?_⟩
      have := ht.2
      rw [ht.1] at this
      show 1 * Function.invFunOn gL (Icc (-1) 1) _ 2 ≤ 0
      linarith
  have hoff : ∀ᶠ x in 𝓝 (0 : Fin 4 → ℝ), x ∈ U ∧ ∀ s : ℝ, gL x ∈ X → 0 < s * x 2 →
      InModel 2 (H x) ∧ sideFun 2 (planeCoord (H x)) < 0 := by
    filter_upwards [hU.mem_nhds hU0] with x hxU
    refine ⟨hxU, fun s hX hs => ?_⟩
    have hm := (hUs x hxU).2.2.1.1 hX
    refine ⟨hm, lt_of_le_of_ne (sideFun_nonpos _ _) fun e => ?_⟩
    rw [((hUs x hxU).2.2.2 (hm.inSheet e)).1, mul_zero] at hs
    exact lt_irrefl _ hs
  -- a side of the other sign than the triple line stays off the graph
  have avoid : ∀ σ : ℝ, |σ| = 1 → ∀ s : ℝ, |s| = 1 → (∀ᶠ t in 𝓝[>] (0 : ℝ),
      s * cubeCoord gL (g (graphPoint 2 σ (0 - ⟨t, t⟩))) 2 ≤ 0) →
      ∀ᶠ x in 𝓝 (0 : Fin 4 → ℝ), gL x ∈ X → 0 < s * x 2 → sideCoord 2 σ (H x) ≠ 0 := by
    intro σ hσ s hs hray
    obtain ⟨τ, hτ, hτsub⟩ : ∃ τ > 0, ∀ t ∈ Ioo (0 : ℝ) τ,
        s * cubeCoord gL (g (graphPoint 2 σ (0 - ⟨t, t⟩))) 2 ≤ 0 :=
      (mem_nhdsGT_iff_exists_Ioo_subset.1 hray).imp fun τ hτ => ⟨hτ.1, fun t ht => hτ.2 ht⟩
    have hsmall : ∀ᶠ x in 𝓝 (0 : Fin 4 → ℝ), ‖H x‖ < τ :=
      (hHc.continuousAt (hU.mem_nhds hU0)).eventually (p := fun q => ‖q‖ < τ) (by
        rw [hH0, hu, hsp0]
        exact mem_of_superset (ball_mem_nhds 0 hτ) fun q hq => mem_ball_zero_iff.1 hq)
    obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.mem_nhds_iff.1 (hoff.and hsmall)
    obtain ⟨δ, hconn, hδ, hδlt⟩ := ((hF.isPreconnected s hs).and (Ioo_mem_nhdsGT hδ₀)).exists
    have hS : ∀ x ∈ sideSet X gL δ s, x ∈ U ∧ InModel 2 (H x) ∧
        sideFun 2 (planeCoord (H x)) < 0 ∧ ¬(H x 0 = H x 1 ∧ sideCoord 2 σ (H x) = 0) := by
      intro x hx
      obtain ⟨⟨hxU, hxm⟩, hxn⟩ := hsub (mem_ball_zero_iff.2 (hx.1.trans_lt hδlt))
      obtain ⟨hm, hneg⟩ := hxm s hx.2.1 hx.2.2
      refine ⟨hxU, hm, hneg, fun ⟨e01, e⟩ => ?_⟩
      have h0 : H x 0 < 0 := not_le.1 fun hge => hneg.ne ((sideFun_eq_zero_iff 2 _).2
        (.inr (.inr ⟨rfl, hge, hge.trans_eq e01⟩)))
      have hpt : graphPoint 2 σ (0 - ⟨-H x 0, -H x 0⟩) = H x := by
        conv_rhs => rw [eq_graphPoint_of_sideCoord e]
        congr 1
        apply Complex.ext <;> simp [planeCoord, e01]
      have := hτsub (-H x 0) ⟨by linarith, by
        linarith [(abs_le.1 ((norm_le_pi_norm (H x) 0).trans le_rfl)).1, hxn,
          Real.norm_eq_abs (H x 0)]⟩
      rw [hpt, (hUs x hxU).2.1] at this
      linarith [hx.2.2]
    -- the three parts
    let G₁ : Set (Fin 4 → ℝ) := {q | q 0 < q 1 ∧ σ * q 2 < 0}
    let G₂ : Set (Fin 4 → ℝ) := {q | q 1 < q 0 ∧ σ * q 2 < 0}
    let R : Set (Fin 4 → ℝ) := {q | sideCoord 2 σ q ≠ 0}
    have hGo : IsOpen G₁ ∧ IsOpen G₂ ∧ IsOpen R :=
      ⟨(isOpen_lt (continuous_apply (0 : Fin 4)) (continuous_apply (1 : Fin 4))).inter
          (isOpen_lt (continuous_const.mul (continuous_apply (2 : Fin 4))) continuous_const),
        (isOpen_lt (continuous_apply (1 : Fin 4)) (continuous_apply (0 : Fin 4))).inter
          (isOpen_lt (continuous_const.mul (continuous_apply (2 : Fin 4))) continuous_const),
        isOpen_ne_fun (continuous_sideCoord 2 σ) continuous_const⟩
    have hσσ : σ * σ = 1 := by
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hσ with rfl | rfl <;> norm_num
    have hcover : ∀ x ∈ sideSet X gL δ s, H x ∈ G₁ ∪ (G₂ ∪ R) ∧ ¬(H x ∈ G₁ ∧ H x ∈ G₂ ∪ R) ∧
        ¬(H x ∈ G₂ ∧ H x ∈ G₁ ∪ R) := by
      intro x hx
      obtain ⟨-, hm, hneg, hnr⟩ := hS x hx
      have hgraph : sideCoord 2 σ (H x) = 0 → σ * H x 2 < 0 := fun e => by
        rw [(sideCoord_eq_zero_iff.1 e).1, ← mul_assoc, hσσ, one_mul]
        exact hneg
      have hon : H x 0 ≠ H x 1 → σ * H x 2 < 0 → sideCoord 2 σ (H x) = 0 := fun hne h2 => by
        rcases hm.2 with h' | ⟨-, h01, -⟩
        · have habs : |H x 2| = -sideFun 2 (planeCoord (H x)) := h'
          refine sideCoord_eq_zero_iff.2 ⟨?_, hm.1⟩
          rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hσ with rfl | rfl <;>
            rcases abs_cases (H x 2) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> linarith
        · exact absurd h01 hne
      refine ⟨?_, ?_, ?_⟩
      · by_cases e : sideCoord 2 σ (H x) = 0
        · rcases lt_or_gt_of_ne (fun e01 => hnr ⟨e01, e⟩) with hl | hl
          exacts [.inl ⟨hl, hgraph e⟩, .inr (.inl ⟨hl, hgraph e⟩)]
        · exact .inr (.inr e)
      · rintro ⟨⟨h1, h2⟩, ⟨h3, -⟩ | h3⟩
        exacts [lt_asymm h1 h3, h3 (hon h1.ne h2)]
      · rintro ⟨⟨h1, h2⟩, ⟨h3, -⟩ | h3⟩
        exacts [lt_asymm h1 h3, h3 (hon h1.ne' h2)]
    have hconnH : IsPreconnected (H '' sideSet X gL δ s) :=
      hconn.image _ (hHc.mono fun x hx => (hS x hx).1)
    -- neither end part contains the whole side
    have hends : ∀ G : Set (Fin 4 → ℝ), (G ⊆ {q | q 0 < q 1} ∨ G ⊆ {q | q 1 < q 0}) →
        ¬H '' sideSet X gL δ s ⊆ G := by
      intro G hG hsubG
      have hev := hu ▸ hF.eventually_edge hc h hy hU hU0 hHc hδ
      obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 hev
      have hn : ∀ a b : ℝ, |a| < ρ / 2 → |b| < ρ / 2 → (⟨a, b⟩ : ℂ) ∈ ball (0 : ℂ) ρ :=
        fun a b ha hb => mem_ball_zero_iff.2 (lt_of_le_of_lt
          (Complex.norm_le_abs_re_add_abs_im _) (by simp; linarith))
      have hq : |ρ / 4| < ρ / 2 := by rw [abs_of_pos (by linarith)]; linarith
      have hz : |(0 : ℝ)| < ρ / 2 := by rw [abs_zero]; linarith
      rcases hG with hG | hG
      · obtain ⟨x, hx, -, hxS⟩ := hρsub (hn (ρ / 4) 0 hq hz)
          (by simp [sideFun, (by linarith : (0 : ℝ) ≤ ρ / 4)]) (by simp [sheetCore])
          {q | q 1 < q 0} (isOpen_lt (continuous_apply 1) (continuous_apply 0))
          (by simp [sheetPoint]; linarith) s hs
        exact lt_asymm (show H x 0 < H x 1 from hG (hsubG ⟨x, hx, rfl⟩))
          (show H x 1 < H x 0 from hxS)
      · obtain ⟨x, hx, -, hxS⟩ := hρsub (hn 0 (ρ / 4) hz hq)
          (by simp [sideFun, (by linarith : (0 : ℝ) ≤ ρ / 4)]) (by simp [sheetCore])
          {q | q 0 < q 1} (isOpen_lt (continuous_apply 0) (continuous_apply 1))
          (by simp [sheetPoint]; linarith) s hs
        exact lt_asymm (show H x 1 < H x 0 from hG (hsubG ⟨x, hx, rfl⟩))
          (show H x 0 < H x 1 from hxS)
    have hno : ∀ G G' : Set (Fin 4 → ℝ), IsOpen G → IsOpen G' →
        (∀ x ∈ sideSet X gL δ s, H x ∈ G ∪ G' ∧ ¬(H x ∈ G ∧ H x ∈ G')) →
        (G ⊆ {q | q 0 < q 1} ∨ G ⊆ {q | q 1 < q 0}) → H '' sideSet X gL δ s ⊆ G' :=
      fun G G' hG hG' hall hGs => (isPreconnected_iff_subset_of_disjoint.1 hconnH G G' hG hG'
        (fun q ⟨x, hx, e⟩ => e ▸ (hall x hx).1)
        (eq_empty_of_forall_notMem fun q ⟨⟨x, hx, e⟩, hq⟩ =>
          (hall x hx).2 (e ▸ hq))).resolve_left (hends G hGs)
    have h1 := hno G₁ (G₂ ∪ R) hGo.1 (hGo.2.1.union hGo.2.2)
      (fun x hx => ⟨(hcover x hx).1, (hcover x hx).2.1⟩) (.inl fun q hq => hq.1)
    have h2 := hno G₂ (G₁ ∪ R) hGo.2.1 (hGo.1.union hGo.2.2)
      (fun x hx => ⟨by
        rcases (hcover x hx).1 with e | e | e
        exacts [.inr (.inl e), .inl e, .inr (.inr e)], (hcover x hx).2.2⟩) (.inr fun q hq => hq.1)
    filter_upwards [closedBall_mem_nhds (0 : Fin 4 → ℝ) hδ] with x hxδ hxX hxs
    have hx : x ∈ sideSet X gL δ s := ⟨mem_closedBall_zero_iff.1 hxδ, hxX, hxs⟩
    rcases h1 ⟨x, hx, rfl⟩ with e | e
    · rcases h2 ⟨x, hx, rfl⟩ with e' | e'
      exacts [absurd e'.1 (lt_asymm e.1), e']
    · exact e
  obtain ⟨s₁, hs₁, h₁⟩ := hray 1
  obtain ⟨s₂, hs₂, h₂⟩ := hray (-1)
  have a₁ := avoid 1 abs_one s₁ hs₁ h₁
  have a₂ := avoid (-1) (by norm_num) s₂ hs₂ h₂
  -- no side avoids both graphs
  have hne : s₁ ≠ s₂ := by
    rintro rfl
    obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.mem_nhds_iff.1 (a₁.and (a₂.and hoff))
    have hev := hu ▸ hF.eventually_edge hc h hy (hU.inter isOpen_ball) ⟨hU0, mem_ball_self hρ₀⟩
      (hHc.mono inter_subset_left) one_pos
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 hev
    obtain ⟨x, ⟨-, hxX, hxs⟩, ⟨hxU, hxb⟩, hxS⟩ := hρsub
      (show (⟨ρ / 2, 0⟩ : ℂ) ∈ ball (0 : ℂ) ρ from mem_ball_zero_iff.2 (lt_of_le_of_lt
        (Complex.norm_le_abs_re_add_abs_im _) (by
          rw [abs_of_pos (by simpa using half_pos hρ), show (⟨ρ / 2, 0⟩ : ℂ).im = 0 from rfl,
            abs_zero]
          show ρ / 2 + 0 < ρ
          linarith)))
      (by simp [sideFun]; linarith) (by simp [sheetCore]) {q | q 1 < q 0}
      (isOpen_lt (continuous_apply 1) (continuous_apply 0))
      (by simp [sheetPoint]; linarith) s₁ hs₁
    obtain ⟨b1, b2, -, hm⟩ := hsub hxb
    obtain ⟨hm, hneg⟩ := hm s₁ hxX hxs
    obtain ⟨τ, hτ, hq, -⟩ :=
      exists_eventually_graph hm hneg (eventually_abs_eq_of_ne fun _ => (ne_of_lt hxS).symm)
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hτ with rfl | rfl
    exacts [b1 hxX hxs hq, b2 hxX hxs hq]
  refine ⟨s₁, hs₁, ?_⟩
  filter_upwards [a₁, a₂] with x e₁ e₂ hX s hs hxs
  rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hs₁ with rfl | rfl <;>
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hs₂ with rfl | rfl <;>
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hs with rfl | rfl <;>
        simp_all

/-- **The sides of a line field.**  In a side patch the side of sign `s` of a field chart avoids
the graph of sign `σ s`. -/
theorem exists_side (hb : y ∈ (C.boundary 2).space) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ᶠ x in 𝓝 (0 : Fin 4 → ℝ), gL x ∈ X → ∀ s : ℝ, |s| = 1 →
      0 < s * x 2 → sideCoord κ (σ * s) (sideTransition gL g x) ≠ 0 := by
  by_cases hcor : κ = 2 ∧ sheetParam g f y = 0
  · exact hF.exists_side_of_corner hc h hy hcor.1 hcor.2
  · exact hF.exists_side_of_noncorner hc h hy hb fun e1 e2 => hcor ⟨e1, e2⟩

end IsFieldChart

end FurtherTheory.RegionGleam

end
