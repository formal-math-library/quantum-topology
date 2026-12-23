/-
The sides of a sheet seen in two charts.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.SidePlanes

/-!
# Matching of sides

At a boundary point of the surface the change between two sheet charts carries each of the two
graphs onto one of the two, off a vertex because the germs of the graphs beside the sheet are
connected and at a vertex because they are connected up to the triple line between them.  Inside
the surface all graphs agree with the sheet.

## Main definitions

* `FurtherTheory.RegionGleam.SidesMatch`: the graphs of one sign go to those of a fixed multiple.

## Main results

* `FurtherTheory.RegionGleam.IsSheetChart.exists_sidesMatch`: at boundary points.
* `FurtherTheory.RegionGleam.IsSheetChart.sidesMatch_of_notMem_boundary`: at interior points.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V] [FiniteDimensional ℝ V]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ V} {f : V → E} {g g' : (Fin 4 → ℝ) → E} {κ κ' : Fin 3}
  {O O' : Set E} {N N' : Set V} {z : V}

/-- Near the point over `u` the graph of sign `σ` in the first chart is that of sign `η σ` in the
second. -/
def SidesMatch {E : Type*} (g g' : (Fin 4 → ℝ) → E) (κ κ' : Fin 3) (u : ℂ) (η : ℝ) : Prop :=
  ∀ σ : ℝ, |σ| = 1 → ∀ᶠ q in 𝓝 (sheetPoint u),
    (sideCoord κ σ q = 0 ↔ sideCoord κ' (η * σ) (sideTransition g g' q) = 0)

/-- The diagonal through a plane point. -/
theorem tendsto_sub_diagonal (u : ℂ) :
    Tendsto (fun t : ℝ => u - (⟨t, t⟩ : ℂ)) (𝓝[>] 0) (𝓝 u) := by
  refine (Continuous.tendsto' (continuous_const.sub
    ((Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_id)).congr
      fun t => by apply Complex.ext <;> simp)) 0 u ?_).mono_left nhdsWithin_le_nhds
  apply Complex.ext <;> simp

namespace IsSheetChart

omit [DecidableEq V] [FiniteDimensional ℝ V] in
/-- From inclusions of graphs in both directions the matching follows. -/
theorem exists_sidesMatch_of_forward (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N')
    (hz : z ∈ N) (hz' : z ∈ N') (hb : sheetParam g f z ∉ sheetCore κ)
    (hfw : ∀ σ : ℝ, |σ| = 1 → ∃ τ : ℝ, |τ| = 1 ∧ ∀ᶠ q in 𝓝 (sheetPoint (sheetParam g f z)),
      sideCoord κ σ q = 0 → sideCoord κ' τ (sideTransition g g' q) = 0)
    (hbw : ∀ σ : ℝ, |σ| = 1 → ∃ τ : ℝ, |τ| = 1 ∧ ∀ᶠ q in 𝓝 (sheetPoint (sheetParam g' f z)),
      sideCoord κ' σ q = 0 → sideCoord κ τ (sideTransition g' g q) = 0) :
    ∃ η : ℝ, |η| = 1 ∧ SidesMatch g g' κ κ' (sheetParam g f z) η := by
  choose! τ hτ hev using hfw
  choose! τ' hτ' hev' using hbw
  obtain ⟨hm, he⟩ := hc.transition_param hc' hz hz'
  set u := sheetParam g f z
  have back : ∀ σ : ℝ, |σ| = 1 → ∀ᶠ q in 𝓝 (sheetPoint u), q ∈ overlap g O O' ∧
      (sideCoord κ' σ (sideTransition g g' q) = 0 → sideCoord κ (τ' σ) q = 0) := fun σ hσ => by
    filter_upwards [(hc.patch.isOpen_overlap hc'.patch).mem_nhds hm,
      hc.patch.eventually_comp hc'.patch hm (he ▸ hev' σ hσ :
        ∀ᶠ x in 𝓝 (sideTransition g g' (sheetPoint u)),
          sideCoord κ' σ x = 0 → sideCoord κ (τ' σ) (sideTransition g' g x) = 0)] with q hq h1
    exact ⟨hq, fun h0 => (hc.patch.transition_spec hc'.patch hq).2.2.1 ▸ h1 h0⟩
  have hinv : ∀ σ : ℝ, |σ| = 1 → τ' (τ σ) = σ := by
    intro σ hσ
    have hu0 : sideFun κ u = 0 := (hc.param_spec hz).2.2.1
    have hlim : Tendsto (fun t => graphPoint κ σ (u - ⟨t, t⟩)) (𝓝[>] (0 : ℝ))
        (𝓝 (sheetPoint u)) :=
      ((continuous_graphPoint κ σ).tendsto' u _
        (IsSidePatch.graphPoint_eq_sheetPoint hu0 σ)).comp (tendsto_sub_diagonal u)
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := ((hlim.eventually ((hev σ hσ).and (back _ (hτ σ hσ)))).and
      self_mem_nhdsWithin).exists
    refine eq_of_sideCoord ?_ (ht2.2 (ht1 (sideCoord_graphPoint κ σ _)))
      (sideCoord_graphPoint κ σ _)
    rw [planeCoord_graphPoint]
    exact (sideFun_sub_diagonal_neg hb ht).ne
  have hlin : ∀ σ : ℝ, |σ| = 1 → τ σ = τ 1 * σ := by
    intro σ hσ
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hσ with rfl | rfl
    · rw [mul_one]
    · have h1 := hinv 1 abs_one
      have h2 := hinv (-1) (by norm_num)
      have hne : τ (-1) ≠ τ 1 := fun e => by rw [e, h1] at h2; norm_num at h2
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 (hτ 1 abs_one) with a | a <;>
        rcases abs_eq (zero_le_one (α := ℝ)) |>.1 (hτ (-1) (by norm_num)) with b | b <;>
          simp [a, b] at hne ⊢
  refine ⟨τ 1, hτ 1 abs_one, fun σ hσ => ?_⟩
  filter_upwards [hev σ hσ, back _ (hτ σ hσ)] with q h1 h2
  rw [← hlin σ hσ]
  exact ⟨h1, fun h0 => hinv σ hσ ▸ h2.2 h0⟩

/-- At an interior point every graph goes into every graph. -/
theorem sidesMatch_of_notMem_boundary (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    (hz : z ∈ N) (hz' : z ∈ N') (hb : z ∉ (C.boundary 2).space) (η : ℝ) :
    SidesMatch g g' κ κ' (sheetParam g f z) η := by
  obtain ⟨hm, he⟩ := hc.transition_param hc' hz hz'
  have hcore : ∀ {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N : Set V},
      IsSheetChart ω X C f g κ O N → z ∈ N → ∀ᶠ q in 𝓝 (sheetPoint (sheetParam g f z)),
        ∀ σ : ℝ, sideCoord κ σ q = 0 → InSheet κ q := by
    intro g κ O N hc hz
    have hu : sheetParam g f z ∈ sheetCore κ :=
      not_not.1 fun hn => hb ((hc.mem_boundary_iff h hz).2 hn)
    filter_upwards [eventually_eq_zero_of_mem_sheetCore hu] with q hq σ h0
    have hφ := sideFun_eq_zero_of_mem_sheetCore hq.1
    obtain ⟨h2, h3⟩ := sideCoord_eq_zero_iff.1 h0
    exact ⟨by rw [h2, hφ, mul_zero], h3, hφ⟩
  intro σ _
  filter_upwards [hc.eventually_inSheet_iff hc' h hz hz', hcore hc hz,
    hc.patch.eventually_comp hc'.patch hm (he ▸ hcore hc' hz' :
      ∀ᶠ x in 𝓝 (sideTransition g g' (sheetPoint (sheetParam g f z))),
        ∀ σ : ℝ, sideCoord κ' σ x = 0 → InSheet κ' x)] with q hS h1 h2
  exact ⟨fun h0 => (hS.2.1 (h1 σ h0)).sideCoord_eq_zero _,
    fun h0 => (hS.2.2 (h2 _ h0)).sideCoord_eq_zero _⟩

/-- Off the vertices each graph goes into one graph. -/
theorem exists_forward_of_noncorner (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    (hz : z ∈ N) (hz' : z ∈ N') (hb : z ∈ (C.boundary 2).space)
    (hv : κ = 2 → sheetParam g f z ≠ 0) (hv' : κ' = 2 → sheetParam g' f z ≠ 0)
    {σ : ℝ} (hσ : |σ| = 1) :
    ∃ τ : ℝ, |τ| = 1 ∧ ∀ᶠ q in 𝓝 (sheetPoint (sheetParam g f z)),
      sideCoord κ σ q = 0 → sideCoord κ' τ (sideTransition g g' q) = 0 := by
  obtain ⟨hm, he⟩ := hc.transition_param hc' hz hz'
  set u := sheetParam g f z
  have hn := (hc.mem_boundary_iff h hz).1 hb
  obtain ⟨r, hr, hconv, -⟩ := exists_ball_frontier (hc.param_spec hz).2.2.1 hn hv
  obtain ⟨r', hr', -, hgraphs⟩ :=
    exists_ball_frontier (hc'.param_spec hz').2.2.1 ((hc'.mem_boundary_iff h hz').1 hb) hv'
  have hnear : ∀ᶠ q in 𝓝 (sheetPoint u),
      planeCoord (sideTransition g g' q) ∈ ball (sheetParam g' f z) r' :=
    hc.patch.eventually_comp hc'.patch hm (p := fun x => planeCoord x ∈ ball _ r') (by
      rw [he]
      exact continuous_planeCoord.continuousAt.preimage_mem_nhds
        (by rw [planeCoord_sheetPoint]; exact ball_mem_nhds _ hr'))
  have hgr : graphPoint κ σ u = sheetPoint u :=
    IsSidePatch.graphPoint_eq_sheetPoint (hc.param_spec hz).2.2.1 σ
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 (((continuous_graphPoint κ σ).tendsto' u _
    hgr).eventually ((hc.eventually_inSheet_iff hc' h hz hz').and hnear))
  set K := ball u (min r ρ) ∩ {v | sideFun κ v < 0}
  have hKc : Convex ℝ K := by
    have : K = ball u (min r ρ) ∩ (ball u r ∩ {v | sideFun κ v < 0}) := by
      ext v
      simp only [K, mem_inter_iff, mem_ball, lt_min_iff]
      tauto
    exact this ▸ (convex_ball _ _).inter hconv
  set H := fun v => sideTransition g g' (graphPoint κ σ v)
  have hfacts : ∀ v ∈ K, graphPoint κ σ v ∈ overlap g O O' ∧ H v 2 ≠ 0 ∧
      ∀ τ : ℝ, (τ = 1 ∧ H v 2 < 0 ∨ τ = -1 ∧ 0 < H v 2) → sideCoord κ' τ (H v) = 0 := by
    rintro v ⟨hv1, hv2 : sideFun κ v < 0⟩
    obtain ⟨⟨ho, hiff⟩, hb'⟩ := hsub (ball_subset_ball (min_le_right _ _) hv1)
    have hm' : InModel κ' (H v) := (hc.patch.transition_spec hc'.patch ho).2.2.2.1
      (inModel_of_sideCoord hσ (sideCoord_graphPoint κ σ v))
    have habs := (hgraphs _ hb').1 hm'.2
    have hφ : sideFun κ' (planeCoord (H v)) ≠ 0 := fun e =>
      hv2.ne (planeCoord_graphPoint κ σ v ▸ (hiff.2 (hm'.inSheet e)).2.2)
    refine ⟨ho, fun e => hφ (neg_eq_zero.1 ?_), ?_⟩
    · rw [← habs]
      exact abs_eq_zero.2 e
    · rintro τ (⟨rfl, ht⟩ | ⟨rfl, ht⟩) <;> refine sideCoord_eq_zero_iff.2 ⟨?_, hm'.1⟩
      · rw [abs_of_neg ht] at habs; linarith
      · rw [abs_of_pos ht] at habs; linarith
  have hsign : (∀ v ∈ K, H v 2 < 0) ∨ ∀ v ∈ K, 0 < H v 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha, ha'⟩, b, hb', hb''⟩ := hcon
    have hcont : ContinuousOn (fun v => H v 2) K :=
      (continuous_apply (2 : Fin 4)).comp_continuousOn
        ((hc.patch.continuousOn_transition hc'.patch).comp (continuous_graphPoint κ σ).continuousOn
          fun v hv => (hfacts v hv).1)
    obtain ⟨c, hcK, hc0⟩ := hKc.isPreconnected.intermediate_value hb' ha hcont ⟨hb'', ha'⟩
    exact (hfacts c hcK).2.1 hc0
  obtain ⟨τ, hτ, hK⟩ : ∃ τ : ℝ, |τ| = 1 ∧ ∀ v ∈ K, sideCoord κ' τ (H v) = 0 := by
    rcases hsign with hs | hs
    · exact ⟨1, abs_one, fun v hv => (hfacts v hv).2.2 1 (.inl ⟨rfl, hs v hv⟩)⟩
    · exact ⟨-1, by norm_num, fun v hv => (hfacts v hv).2.2 _ (.inr ⟨rfl, hs v hv⟩)⟩
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [continuous_planeCoord.continuousAt.preimage_mem_nhds
    (show ball u (min r ρ) ∈ 𝓝 (planeCoord (sheetPoint u)) from
      ball_mem_nhds _ (lt_min hr hρ)), hc.eventually_inSheet hc' h hz hz'] with q hq hS h0
  rcases (sideFun_nonpos κ (planeCoord q)).lt_or_eq with hlt | heq
  · rw [eq_graphPoint_of_sideCoord h0]
    exact hK _ ⟨hq, hlt⟩
  · exact (hS ((inModel_of_sideCoord hσ h0).inSheet heq)).sideCoord_eq_zero _

/-- A vertex of one chart is a vertex of every chart. -/
theorem corner_of_corner (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    (hz : z ∈ N) (hz' : z ∈ N') (hκ : κ = 2) (hu : sheetParam g f z = 0) :
    κ' = 2 ∧ sheetParam g' f z = 0 := by
  by_contra hcon
  have hv' : κ' = 2 → sheetParam g' f z ≠ 0 := fun e1 e2 => hcon ⟨e1, e2⟩
  subst hκ
  have hb : z ∈ (C.boundary 2).space := (hc.mem_boundary_iff h hz).2 (by simp [hu, sheetCore])
  obtain ⟨r', hr', -, hgraphs⟩ :=
    exists_ball_frontier (hc'.param_spec hz').2.2.1 ((hc'.mem_boundary_iff h hz').1 hb) hv'
  obtain ⟨hm, he⟩ := hc.transition_param hc' hz hz'
  have hnear : ∀ᶠ q in 𝓝 (sheetPoint (sheetParam g f z)),
      planeCoord (sideTransition g g' q) ∈ ball (sheetParam g' f z) r' :=
    hc.patch.eventually_comp hc'.patch hm (p := fun x => planeCoord x ∈ ball _ r') (by
      rw [he]
      exact continuous_planeCoord.continuousAt.preimage_mem_nhds
        (by rw [planeCoord_sheetPoint]; exact ball_mem_nhds _ hr'))
  have hlim : Tendsto (fun t => graphPoint 2 1 (0 - (⟨t, t⟩ : ℂ))) (𝓝[>] (0 : ℝ))
      (𝓝 (sheetPoint (sheetParam g f z))) :=
    ((continuous_graphPoint 2 1).tendsto' 0 _ (by
      rw [hu]; exact IsSidePatch.graphPoint_eq_sheetPoint (by simp [sideFun]) 1)).comp
        (tendsto_sub_diagonal 0)
  obtain ⟨t, ⟨⟨ho, hiff⟩, hball⟩, ht : 0 < t⟩ :=
    ((hlim.eventually ((hc.eventually_inSheet_iff hc' h hz hz').and hnear)).and
      self_mem_nhdsWithin).exists
  obtain ⟨h1, h2, -, h4⟩ := hc.patch.transition_spec hc'.patch ho
  set q' := sideTransition g g' (graphPoint 2 1 (0 - ⟨t, t⟩))
  have hm' : InModel κ' q' := h4.1 (inModel_of_sideCoord abs_one (sideCoord_graphPoint _ _ _))
  have hφ : sideFun κ' (planeCoord q') < 0 := by
    refine lt_of_le_of_ne (sideFun_nonpos κ' _) fun e => ?_
    have hS := (hiff.2 (hm'.inSheet e)).2.2
    rw [planeCoord_graphPoint] at hS
    exact (sideFun_sub_diagonal_neg (by simp [sheetCore]) ht).ne hS
  obtain ⟨τ, hτ, hq', hev⟩ := exists_eventually_graph hm' hφ (by
    filter_upwards [continuous_planeCoord.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds hball)] with x hx hmx
    exact (hgraphs x hx).1 hmx.2)
  obtain ⟨v, hv, hre, hri⟩ : ∃ v : ℂ, 0 - ⟨t, t⟩ = v ∧ v.re < 0 ∧ v.re = v.im :=
    ⟨_, rfl, by simp [ht], by simp⟩
  rw [hv] at ho h1
  exact hc'.patch.false_of_planeGerm (mem_ball_zero_iff.1 h2.1) h2.2.1 hτ hev hq'
    hc.patch abs_one hri hre (mem_ball_zero_iff.1 ho.1) h1.symm

/-- At a vertex each graph goes into one graph. -/
theorem exists_forward_of_corner (hc : IsSheetChart ω X C f g 2 O N)
    (hc' : IsSheetChart ω X C f g' 2 O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    (hz : z ∈ N) (hz' : z ∈ N') (hu : sheetParam g f z = 0) (hu' : sheetParam g' f z = 0)
    {σ : ℝ} (hσ : |σ| = 1) :
    ∃ τ : ℝ, |τ| = 1 ∧ ∀ᶠ q in 𝓝 (sheetPoint (sheetParam g f z)),
      sideCoord 2 σ q = 0 → sideCoord 2 τ (sideTransition g g' q) = 0 := by
  obtain ⟨-, he⟩ := hc.transition_param hc' hz hz'
  rw [hu] at he ⊢
  have hgr : graphPoint 2 σ (0 : ℂ) = sheetPoint 0 :=
    IsSidePatch.graphPoint_eq_sheetPoint (by simp [sideFun]) σ
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 (((continuous_graphPoint 2 σ).tendsto' 0 _
    hgr).eventually (hu ▸ hc.eventually_inSheet_iff hc' h hz hz' :
      ∀ᶠ q in 𝓝 (sheetPoint 0), q ∈ overlap g O O' ∧
        (InSheet 2 q ↔ InSheet 2 (sideTransition g g' q))))
  set H := fun v => sideTransition g g' (graphPoint 2 σ v)
  have hHc : ContinuousOn H (ball 0 ρ) := (hc.patch.continuousOn_transition hc'.patch).comp
    (continuous_graphPoint 2 σ).continuousOn fun v hv => (hsub hv).1
  have hHφ : ∀ v ∈ ball (0 : ℂ) ρ, sideFun 2 v < 0 →
      InModel 2 (H v) ∧ sideFun 2 (planeCoord (H v)) < 0 := fun v hv hneg => by
    obtain ⟨ho, hiff⟩ := hsub hv
    have hm := (hc.patch.transition_spec hc'.patch ho).2.2.2.1
      (inModel_of_sideCoord hσ (sideCoord_graphPoint 2 σ v))
    exact ⟨hm, lt_of_le_of_ne (sideFun_nonpos _ _) fun e =>
      hneg.ne (planeCoord_graphPoint 2 σ v ▸ (hiff.2 (hm.inSheet e)).2.2)⟩
  -- the half of the graph on one side of the triple line, anchored at an edge of the sheet
  have half : ∀ e : ℂ, e ∈ ball (0 : ℂ) ρ → sideFun 2 e = 0 → e ∉ sheetCore 2 → e ≠ 0 →
      ∀ D : Set ℂ, Convex ℝ D → D ⊆ ball 0 ρ → IsOpen D →
        (∀ v ∈ D, sideFun 2 v < 0 ∧ v.re ≠ v.im) →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), e - ⟨t, t⟩ ∈ D) →
        (∀ w ∈ N ∩ N', sheetParam g f w = e → sheetParam g' f w ≠ 0) →
        (∃ w ∈ N ∩ N', sheetParam g f w = e) →
        ∃ τ : ℝ, |τ| = 1 ∧ ∀ v ∈ D, sideCoord 2 τ (H v) = 0 := by
    intro e heρ he0 hen hene D hDc hDρ hDo hD hDe hne' ⟨w, hw, hwe⟩
    have hbw : w ∈ (C.boundary 2).space := (hc.mem_boundary_iff h hw.1).2 (hwe ▸ hen)
    obtain ⟨τ, hτ, hev⟩ := hc.exists_forward_of_noncorner hc' h hw.1 hw.2 hbw
      (fun _ => hwe ▸ hene) (fun _ => hne' w hw hwe) hσ
    rw [hwe] at hev
    refine ⟨τ, hτ, ?_⟩
    set A := {v ∈ D | sideCoord 2 τ (H v) = 0}
    suffices D ⊆ A from fun v hv => (this hv).2
    have hA : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      rintro v ⟨hv, hv0⟩
      obtain ⟨ho, -⟩ := hsub (hDρ hv)
      obtain ⟨h1, h2, -, -⟩ := hc.patch.transition_spec hc'.patch ho
      obtain ⟨hm, hφ⟩ := hHφ v (hDρ hv) (hD v hv).1
      have hdiag : H v 0 ≠ H v 1 := by
        intro e01
        obtain ⟨τ₀, hτ₀, hq₀, hev₀⟩ := exists_eventually_graph
          (q := graphPoint 2 σ v) (inModel_of_sideCoord hσ (sideCoord_graphPoint 2 σ v))
          (by rw [planeCoord_graphPoint]; exact (hD v hv).1)
          (eventually_abs_eq_of_ne fun _ => (hD v hv).2)
        have hre : (planeCoord (H v)).re < 0 := by
          by_contra hge
          push Not at hge
          exact hφ.ne ((sideFun_eq_zero_iff 2 _).2
            (.inr (.inr ⟨rfl, hge, hge.trans_eq e01⟩)))
        exact hc.patch.false_of_planeGerm (mem_ball_zero_iff.1 ho.1) ho.2.1 hτ₀ hev₀ hq₀
          hc'.patch hτ (v := planeCoord (H v)) e01 hre
          (eq_graphPoint_of_sideCoord hv0 ▸ mem_ball_zero_iff.1 h2.1)
          (eq_graphPoint_of_sideCoord hv0 ▸ h1)
      obtain ⟨τ', -, hτ'v, hev'⟩ :=
        exists_eventually_graph hm hφ (eventually_abs_eq_of_ne fun _ => hdiag)
      obtain rfl := eq_of_sideCoord hφ.ne hv0 hτ'v
      filter_upwards [hDo.mem_nhds hv,
        (hHc.continuousAt (isOpen_ball.mem_nhds (hDρ hv))).eventually hev'] with w hwD hw'
      exact ⟨hwD, hw' (hHφ w (hDρ hwD) (hD w hwD).1).1⟩
    have hne : (D ∩ A).Nonempty := by
      have hlim : Tendsto (fun t => graphPoint 2 σ (e - (⟨t, t⟩ : ℂ))) (𝓝[>] (0 : ℝ))
          (𝓝 (sheetPoint e)) :=
        ((continuous_graphPoint 2 σ).tendsto' e _
          (IsSidePatch.graphPoint_eq_sheetPoint he0 σ)).comp (tendsto_sub_diagonal e)
      obtain ⟨t, ht1, ht2⟩ := (hDe.and (hlim.eventually hev)).exists
      exact ⟨_, ht1, ht1, ht2 (sideCoord_graphPoint _ _ _)⟩
    refine hDc.isPreconnected.subset_of_closure_inter_subset hA hne ?_
    rintro v ⟨hv, hvD⟩
    have hAsub : A ⊆ D := fun _ hx => hx.1
    refine ⟨hvD, ?_⟩
    have hc0 : ContinuousWithinAt (fun v => sideCoord 2 τ (H v)) A v :=
      ((continuous_sideCoord 2 τ).comp_continuousOn hHc v (hDρ hvD)).mono (hAsub.trans hDρ)
    simpa using hc0.mem_closure (t := {0}) hv fun x hx => hx.2
  -- the two halves
  obtain ⟨r, hr, hcov⟩ := hc.exists_preimage h hz (hc'.mem_nhds z hz')
  rw [hu] at hcov
  obtain ⟨s, hs0, hsρ⟩ := exists_between (lt_min hr hρ)
  have hs : s < r ∧ s < ρ := lt_min_iff.1 hsρ
  have hedge : ∀ e : ℂ, ‖e‖ = s → sideFun 2 e = 0 → (∀ w ∈ N ∩ N', sheetParam g f w = e →
      sheetParam g' f w ≠ 0) ∧ ∃ w ∈ N ∩ N', sheetParam g f w = e := fun e hn h0 => by
    refine ⟨fun w hw hwe h0' => ?_, hcov e (mem_ball_zero_iff.2 (hn ▸ hs.1)) h0⟩
    rw [hc'.injOn_param hw.2 hz' (h0'.trans hu'.symm), hu] at hwe
    rw [← hwe, norm_zero] at hn
    linarith
  set D₁ := ball (0 : ℂ) ρ ∩ ({v | v.re < 0} ∩ {v | v.re < v.im})
  set D₂ := ball (0 : ℂ) ρ ∩ ({v | v.im < 0} ∩ {v | v.im < v.re})
  have hlt : ∀ v : ℂ, v.re < 0 ∨ v.im < 0 → sideFun 2 v < 0 := fun v hv =>
    lt_of_le_of_ne (sideFun_nonpos 2 v) fun e => by
      rcases (sideFun_eq_zero_iff 2 v).1 e with h' | ⟨h', -⟩ | ⟨-, h1, h2⟩
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · rcases hv with hv | hv <;> linarith
  have hDconv : Convex ℝ {v : ℂ | v.re < v.im} ∧ Convex ℝ {v : ℂ | v.im < v.re} := by
    constructor <;> intro a ha b hb p q hp hq hpq <;>
      simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul] at ha hb ⊢ <;>
      rcases hp.eq_or_lt with rfl | hp' <;> first
        | (simp only [zero_add] at hpq; subst hpq; linarith)
        | nlinarith
  have hdiag : ∀ e : ℂ, Tendsto (fun t : ℝ => e - (⟨t, t⟩ : ℂ)) (𝓝[>] 0) (𝓝 e) :=
    tendsto_sub_diagonal
  have hb1 : (⟨0, s⟩ : ℂ) ∈ ball (0 : ℂ) ρ ∧ ‖(⟨0, s⟩ : ℂ)‖ = s := by
    have : ‖(⟨0, s⟩ : ℂ)‖ = s := by simp [Complex.norm_def, Complex.normSq, hs0.le]
    exact ⟨mem_ball_zero_iff.2 (this.symm ▸ hs.2), this⟩
  have hb2 : (⟨s, 0⟩ : ℂ) ∈ ball (0 : ℂ) ρ ∧ ‖(⟨s, 0⟩ : ℂ)‖ = s := by
    have : ‖(⟨s, 0⟩ : ℂ)‖ = s := by simp [Complex.norm_def, Complex.normSq, hs0.le]
    exact ⟨mem_ball_zero_iff.2 (this.symm ▸ hs.2), this⟩
  obtain ⟨hne1, hex1⟩ := hedge _ hb1.2 (by simp [sideFun, hs0.le])
  obtain ⟨τ₁, hτ₁, h1⟩ := half ⟨0, s⟩ hb1.1 (by simp [sideFun, hs0.le]) (by simp [sheetCore])
    (fun e => hs0.ne' (congrArg Complex.im e)) D₁
    ((convex_ball _ _).inter ((convex_halfSpace_re_lt 0).inter hDconv.1)) inter_subset_left
    (isOpen_ball.inter ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_re Complex.continuous_im)))
    (fun v hv => ⟨hlt v (.inl hv.2.1), ne_of_lt hv.2.2⟩)
    (by
      filter_upwards [(hdiag _).eventually_mem (isOpen_ball.mem_nhds hb1.1),
        self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      exact ⟨ht, by simpa using ht0, by simpa using hs0⟩) hne1 hex1
  obtain ⟨hne2, hex2⟩ := hedge _ hb2.2 (by simp [sideFun, hs0.le])
  obtain ⟨τ₂, hτ₂, h2⟩ := half ⟨s, 0⟩ hb2.1 (by simp [sideFun, hs0.le]) (by simp [sheetCore])
    (fun e => hs0.ne' (congrArg Complex.re e)) D₂
    ((convex_ball _ _).inter ((convex_halfSpace_im_lt 0).inter hDconv.2)) inter_subset_left
    (isOpen_ball.inter ((isOpen_lt Complex.continuous_im continuous_const).inter
      (isOpen_lt Complex.continuous_im Complex.continuous_re)))
    (fun v hv => ⟨hlt v (.inr hv.2.1), (ne_of_lt hv.2.2).symm⟩)
    (by
      filter_upwards [(hdiag _).eventually_mem (isOpen_ball.mem_nhds hb2.1),
        self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      exact ⟨ht, by simpa using ht0, by simpa using hs0⟩) hne2 hex2
  -- on the triple line both halves have their signs
  have hray : ∀ v ∈ ball (0 : ℂ) ρ, v.re = v.im → v.re < 0 →
      sideCoord 2 τ₁ (H v) = 0 ∧ sideCoord 2 τ₂ (H v) = 0 := by
    intro v hv hri hv0
    have key : ∀ (τ : ℝ) (D : Set ℂ) (d : ℂ), (∀ w ∈ D, sideCoord 2 τ (H w) = 0) →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), v + t • d ∈ D) → sideCoord 2 τ (H v) = 0 := by
      intro τ D d hD hd
      have hl : Tendsto (fun t : ℝ => v + t • d) (𝓝[>] 0) (𝓝 v) :=
        (Continuous.tendsto' (by fun_prop) 0 v (by simp)).mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique (((continuous_sideCoord 2 τ).continuousAt.comp
        (hHc.continuousAt (isOpen_ball.mem_nhds hv))).tendsto.comp hl)
          (tendsto_const_nhds.congr' (hd.mono fun t ht => (hD _ ht).symm))
    have hline : ∀ d : ℂ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        v + t • d ∈ ball (0 : ℂ) ρ ∧ (v + t • d).re < 0 ∧ (v + t • d).im < 0 := fun d => by
      have hl : Tendsto (fun t : ℝ => v + t • d) (𝓝[>] 0) (𝓝 v) :=
        (Continuous.tendsto' (by fun_prop) 0 v (by simp)).mono_left nhdsWithin_le_nhds
      exact hl.eventually_mem ((isOpen_ball.inter ((isOpen_lt Complex.continuous_re
        continuous_const).inter (isOpen_lt Complex.continuous_im continuous_const))).mem_nhds
          ⟨hv, hv0, show v.im < 0 from hri ▸ hv0⟩)
    constructor
    · refine key τ₁ D₁ (-1) h1 ?_
      filter_upwards [hline (-1), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      exact ⟨ht.1, ht.2.1, by simp; linarith⟩
    · refine key τ₂ D₂ 1 h2 ?_
      filter_upwards [hline 1, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      exact ⟨ht.1, ht.2.2, by simp; linarith⟩
  obtain rfl : τ₁ = τ₂ := by
    obtain ⟨t, ht, ht0⟩ := ((hdiag 0).eventually_mem (ball_mem_nhds 0 hρ) |>.and
      self_mem_nhdsWithin).exists
    obtain ⟨ha, hb⟩ := hray _ ht (by simp) (by simpa using ht0)
    exact eq_of_sideCoord (hHφ _ ht (hlt _ (.inl (by simpa using ht0)))).2.ne ha hb
  refine ⟨τ₁, hτ₁, ?_⟩
  filter_upwards [continuous_planeCoord.continuousAt.preimage_mem_nhds
      (show ball (0 : ℂ) ρ ∈ 𝓝 (planeCoord (sheetPoint 0)) from ball_mem_nhds _ hρ),
    (hu ▸ hc.eventually_inSheet hc' h hz hz' : ∀ᶠ q in 𝓝 (sheetPoint 0),
      InSheet 2 q → InSheet 2 (sideTransition g g' q))] with q hq hS h0
  rcases (sideFun_nonpos 2 (planeCoord q)).lt_or_eq with hneg | heq
  · rw [eq_graphPoint_of_sideCoord h0]
    set v := planeCoord q
    rcases lt_trichotomy v.re v.im with hl | hl | hl
    · exact h1 v ⟨hq, not_le.1 fun h0' => hneg.ne ((sideFun_eq_zero_iff 2 v).2
        (.inr (.inr ⟨rfl, h0', h0'.trans hl.le⟩))), hl⟩
    · exact (hray v hq hl (not_le.1 fun h0' => hneg.ne ((sideFun_eq_zero_iff 2 v).2
        (.inr (.inr ⟨rfl, h0', h0'.trans hl.le⟩))))).1
    · exact h2 v ⟨hq, not_le.1 fun h0' => hneg.ne ((sideFun_eq_zero_iff 2 v).2
        (.inr (.inr ⟨rfl, h0'.trans hl.le, h0'⟩))), hl⟩
  · exact (hS ((inModel_of_sideCoord hσ h0).inSheet heq)).sideCoord_eq_zero _

/-- At a boundary point the sides match. -/
theorem exists_sidesMatch (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    (hz : z ∈ N) (hz' : z ∈ N') (hb : z ∈ (C.boundary 2).space) :
    ∃ η : ℝ, |η| = 1 ∧ SidesMatch g g' κ κ' (sheetParam g f z) η := by
  refine hc.exists_sidesMatch_of_forward hc' hz hz' ((hc.mem_boundary_iff h hz).1 hb) ?_ ?_
  all_goals intro σ hσ; by_cases hcor : κ = 2 ∧ sheetParam g f z = 0
  · obtain ⟨rfl, hu⟩ := hcor
    obtain ⟨rfl, hu'⟩ := hc.corner_of_corner hc' h hz hz' rfl hu
    exact hc.exists_forward_of_corner hc' h hz hz' hu hu' hσ
  · exact hc.exists_forward_of_noncorner hc' h hz hz' hb (fun e1 e2 => hcor ⟨e1, e2⟩)
      (fun e1 e2 => hcor (hc'.corner_of_corner hc h hz' hz e1 e2)) hσ
  · obtain ⟨rfl, hu⟩ := hcor
    obtain ⟨rfl, hu'⟩ := hc.corner_of_corner hc' h hz hz' rfl hu
    exact hc'.exists_forward_of_corner hc h hz' hz hu' hu hσ
  · exact hc'.exists_forward_of_noncorner hc h hz' hz hb
      (fun e1 e2 => hcor (hc'.corner_of_corner hc h hz' hz e1 e2))
      (fun e1 e2 => hcor ⟨e1, e2⟩) hσ

end IsSheetChart

end FurtherTheory.RegionGleam

end
