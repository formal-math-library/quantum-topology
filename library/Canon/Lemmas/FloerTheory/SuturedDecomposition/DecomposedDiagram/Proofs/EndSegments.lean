/-
The segments of the lines into the ends.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.Segments

/-!
# Segments up to the ends

Along the lines of the end function the segments of the pieces have limits at the ends, and the two
exit times are continuous up to there.  A segment has its upper end on the surface on the side
`-1`, its lower one on the side `1`, and runs between the extreme heights without meeting the
surface on the side `0`.

## Main definitions and results

* `FarFloer.Sutured.CutData.endTimes`, `FarFloer.Sutured.CutData.side`
* `FarFloer.Sutured.CutData.endTimes_spec`: the three kinds of segments.
* `FarFloer.Sutured.CutData.continuousOn_endTimes`: continuity.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured _root_.Sutured.BalancedDiagram

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- The crossing of a first edge is at the height one, of a second at minus one. -/
theorem edge_crossing (ha : D.IsAdaptedTo C S) :
    (∀ p ∈ C.edgeA, p ∈ C.region ∧ ∃ t, ∃ y ∈ S.carrier,
      CurveReaches D.field (D.inclusion p) t y ∧ D.height y = 1) ∧
    (∀ p ∈ C.edgeB, p ∈ C.region ∧ ∃ t, ∃ y ∈ S.carrier,
      CurveReaches D.field (D.inclusion p) t y ∧ D.height y = -1) := by
  refine ⟨fun p hp => ⟨C.edgeA_subset hp, ?_⟩, fun p hp => ⟨C.edgeB_subset hp, ?_⟩⟩
  · obtain ⟨⟨t, y⟩, hr, -, hy, hR⟩ := ha.ends_edgeA p hp
    exact ⟨t, y, hy, hr, D.isGradientLike.2.2.2.2.2.2.1.2.2.1 _ hR⟩
  · obtain ⟨⟨t, y⟩, hr, -, hy, hR⟩ := ha.begins_edgeB p hp
    exact ⟨t, y, hy, hr, D.isGradientLike.2.2.2.2.2.2.1.2.1 _ hR⟩

namespace CutData

variable (K : CutData D C S)

/-- The point of a line. -/
def lineAt (b : C.Decomposed × ℝ) : C.Decomposed := K.line b.1 b.2

/-- Its point of the level, or the end. -/
def base (b : C.Decomposed × ℝ) : M :=
  if 0 < b.2 then D.inclusion (C.proj (K.lineAt b)) else K.endPoint b.1

/-- The points of the lines near the ends. -/
def lineParams : Set (C.Decomposed × ℝ) := {b | K.rho b.1 = 1 ∧ b.2 ∈ Ioc 0 (1 / 2)}

/-- The points of the lines near the ends, with the ends. -/
def endParams : Set (C.Decomposed × ℝ) := {b | K.rho b.1 = 1 ∧ b.2 ∈ Icc 0 (1 / 2)}

open Classical in
/-- The exits of the piece of a point of a line. -/
def lineExits (b : C.Decomposed × ℝ) : (ℝ × ℝ) × M × M :=
  if h : ∃ p : (ℝ × ℝ) × M × M, IsSegment D C S (K.lineAt b) p.1.1 p.1.2 p.2.1 p.2.2 then h.choose
  else ((0, 0), K.base b, K.base b)

/-- The exit times of the segments, also at the ends. -/
def endTimes (b : C.Decomposed × ℝ) : (ℝ × ℝ) × M × M := extendFrom K.lineParams K.lineExits b

open Classical in
/-- The side of the end of a segment that is on the surface. -/
def side (b : C.Decomposed × ℝ) : ℝ :=
  if 0 < b.2 then
    if K.lineAt b ∉ range C.liftB then -1 else if K.lineAt b ∉ range C.liftA then 1 else 0
  else if ∀ᶠ r in 𝓝[>] 0, K.line b.1 r ∈ D.firstSheet C then -1
  else if ∀ᶠ r in 𝓝[>] 0, K.line b.1 r ∈ D.secondSheet C then 1 else 0

theorem lineParams_subset_endParams : K.lineParams ⊆ K.endParams :=
  fun _ hb => ⟨hb.1, hb.2.1.le, hb.2.2⟩

theorem base_of_pos {b : C.Decomposed × ℝ} (hb : 0 < b.2) :
    K.base b = D.inclusion (C.proj (K.lineAt b)) := if_pos hb

theorem base_of_zero (l : C.Decomposed) : K.base (l, 0) = K.endPoint l := if_neg (lt_irrefl _)

theorem continuousOn_base : ContinuousOn K.base ({z | K.rho z < 2} ×ˢ Ico 0 2) :=
  K.isEndFunction.continuousOn_end

theorem continuousOn_lineAt : ContinuousOn K.lineAt ({z | K.rho z < 2} ×ˢ Ioo 0 2) :=
  K.isEndFunction.contMDiffOn_line.continuousOn

theorem mem_domain_of_mem {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams) :
    b ∈ {z | K.rho z < 2} ×ˢ Ico (0 : ℝ) 2 :=
  ⟨show K.rho b.1 < 2 by rw [hb.1]; norm_num, hb.2.1, by linarith [hb.2.2]⟩

theorem rho_lineAt {b : C.Decomposed × ℝ} (hb : b ∈ K.lineParams) : K.rho (K.lineAt b) = b.2 :=
  K.isEndFunction.apply_line _ (by rw [hb.1]; norm_num) _ ⟨hb.2.1, by linarith [hb.2.2]⟩

theorem lineExits_spec {b : C.Decomposed × ℝ} (hb : b ∈ K.lineParams) :
    IsSegment D C S (K.lineAt b) (K.lineExits b).1.1 (K.lineExits b).1.2 (K.lineExits b).2.1
      (K.lineExits b).2.2 := by
  obtain ⟨σ, τ, y₀, y₁, h⟩ := K.exists_segment (by rw [K.rho_lineAt hb]; exact hb.2.2)
  have hex : ∃ p : (ℝ × ℝ) × M × M, IsSegment D C S (K.lineAt b) p.1.1 p.1.2 p.2.1 p.2.2 :=
    ⟨((σ, τ), y₀, y₁), h⟩
  rw [lineExits, dif_pos hex]
  exact hex.choose_spec

theorem endPoint_height {l : C.Decomposed} (hl : K.rho l = 1) :
    D.height (K.endPoint l) = 0 := by
  have hsub : {l} ×ˢ Ioo (0 : ℝ) 1 ⊆ {z | K.rho z < 2} ×ˢ Ico 0 2 := fun b hb =>
    ⟨show K.rho b.1 < 2 by rw [show b.1 = l from hb.1, hl]; norm_num, hb.2.1.le,
      by linarith [hb.2.2]⟩
  have hc := ((D.isGradientLike.2.1.continuous.continuousAt).comp_continuousWithinAt
    ((K.continuousOn_base (l, 0) ⟨show K.rho l < 2 by rw [hl]; norm_num, le_rfl, by norm_num⟩).mono
      hsub))
  have hne : (𝓝[{l} ×ˢ Ioo (0 : ℝ) 1] (l, (0 : ℝ))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_prod_eq, closure_singleton, closure_Ioo (by norm_num)]
      exact ⟨rfl, left_mem_Icc.2 zero_le_one⟩)
  have h0 : Tendsto (fun b => D.height (K.base b)) (𝓝[{l} ×ˢ Ioo (0 : ℝ) 1] (l, 0)) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with b hb
      rw [K.base_of_pos hb.2.1, (D.inclusion_mem_level _).2])
  simpa [K.base_of_zero] using tendsto_nhds_unique hc.tendsto h0

theorem base_height {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams) : D.height (K.base b) = 0 := by
  rcases hb.2.1.eq_or_lt with h | h
  · rw [show b = (b.1, 0) from Prod.ext rfl h.symm, K.base_of_zero, K.endPoint_height hb.1]
  · rw [K.base_of_pos h, (D.inclusion_mem_level _).2]

theorem field_base_ne_zero {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams) :
    D.field (K.base b) ≠ 0 :=
  field_ne_zero_of_height_eq_zero (K.base_height hb)

/-- The points of a line accumulate at its end. -/
theorem endParams_subset_closure : K.endParams ⊆ closure K.lineParams := by
  rintro ⟨l, r⟩ ⟨hl, hr⟩
  have hsub : {l} ×ˢ Ioc (0 : ℝ) (1 / 2) ⊆ K.lineParams := fun b hb =>
    ⟨(congrArg K.rho (show b.1 = l from hb.1)).trans hl, hb.2⟩
  refine closure_mono hsub ?_
  rw [closure_prod_eq, closure_singleton, closure_Ioc (by norm_num)]
  exact ⟨rfl, hr⟩

/-- Near an end at which the lines are on and off a piece, an edge is over the lines. -/
theorem height_crossing_of_frequently {l : C.Decomposed} (hl : K.rho l = 1) {σ : ℝ}
    {B : Set C.Decomposed} {Ed : Set D.Surface}
    (hconn : ∀ {P : Set C.Decomposed}, IsPreconnected P → ∀ {z z'}, z ∈ P → z ∉ B → z' ∈ P →
      z' ∈ B → ∃ w ∈ P, C.proj w ∈ Ed)
    (hEd : ∀ p ∈ Ed, p ∈ C.region ∧ ∃ t, ∃ y ∈ S.carrier,
      CurveReaches D.field (D.inclusion p) t y ∧ D.height y = σ)
    (hoff : ∃ᶠ b in 𝓝[K.lineParams] (l, 0), K.lineAt b ∉ B)
    (hon : ∃ᶠ b in 𝓝[K.lineParams] (l, 0), K.lineAt b ∈ B) :
    ∀ T, ∀ y ∈ S.carrier, CurveReaches D.field (K.endPoint l) T y → D.height y = σ := by
  classical
  intro T y hy hr
  set big : Set (C.Decomposed × ℝ) := {z | K.rho z < 2} ×ˢ Ioo 0 2
  have hρ : IsOpen {z | K.rho z < 2} :=
    isOpen_lt K.isEndFunction.contMDiff.continuous continuous_const
  have hlρ : l ∈ {z | K.rho z < 2} := show K.rho l < 2 by rw [hl]; norm_num
  -- edges accumulate at the end
  have hfreq : ∃ᶠ b in 𝓝[big] (l, (0 : ℝ)), C.proj (K.lineAt b) ∈ Ed := by
    rw [Filter.frequently_iff]
    intro N hN
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (show N ∈ 𝓝[{z | K.rho z < 2}] l ×ˢ 𝓝[Ioo 0 2] 0
      by rw [← nhdsWithin_prod_eq]; exact hN)
    obtain ⟨ε, hε, hεV⟩ : ∃ ε ∈ Ioo (0 : ℝ) 2, Ioo 0 ε ⊆ V := by
      rw [show 𝓝[Ioo (0 : ℝ) 2] 0 = 𝓝[>] 0 from nhdsWithin_Ioo_eq_nhdsGT two_pos] at hV
      obtain ⟨ε, hε, hεV⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' two_pos).1 hV
      exact ⟨min ε 1, ⟨lt_min hε one_pos, by linarith [min_le_right ε (1 : ℝ)]⟩,
        (Ioo_subset_Ioo_right (min_le_left _ _)).trans hεV⟩
    have : LocallyConnectedSpace C.Decomposed := ChartedSpace.locallyConnectedSpace ℂ C.Decomposed
    obtain ⟨U', hU'U, hU'o, hlU'⟩ := mem_nhds_iff.1
      (inter_mem (nhdsWithin_eq_nhds.2 (hρ.mem_nhds hlρ) ▸ hU) (hρ.mem_nhds hlρ))
    set W := connectedComponentIn U' l
    have hW : W ⊆ U ∩ {z | K.rho z < 2} := (connectedComponentIn_subset _ _).trans hU'U
    have hWn : W ∈ 𝓝 l := hU'o.connectedComponentIn.mem_nhds (mem_connectedComponentIn hlU')
    have hbig : W ×ˢ Ioo 0 ε ⊆ big := fun b hb =>
      ⟨(hW hb.1).2, hb.2.1, hb.2.2.trans hε.2⟩
    have hev : ∀ᶠ b in 𝓝[K.lineParams] (l, (0 : ℝ)), b ∈ W ×ˢ Ioo 0 ε := by
      filter_upwards [nhdsWithin_le_nhds (prod_mem_nhds hWn (Iio_mem_nhds hε.1)),
        self_mem_nhdsWithin] with b hb hb'
      exact ⟨hb.1, hb'.2.1, hb.2⟩
    obtain ⟨b, hb, hbW⟩ := (hoff.and_eventually hev).exists
    obtain ⟨b', hb', hbW'⟩ := (hon.and_eventually hev).exists
    obtain ⟨w, ⟨c, hc, rfl⟩, hwE⟩ := hconn ((isPreconnected_connectedComponentIn.prod
      isPreconnected_Ioo).image K.lineAt (K.continuousOn_lineAt.mono hbig))
      (mem_image_of_mem _ hbW) hb (mem_image_of_mem _ hbW') hb'
    exact ⟨c, hUV ⟨(hW hc.1).1, hεV hc.2⟩, hwE⟩
  set F : Filter (C.Decomposed × ℝ) := 𝓝[big] (l, 0) ⊓ 𝓟 {b | C.proj (K.lineAt b) ∈ Ed}
  have : F.NeBot := frequently_iff_neBot.1 hfreq
  have hFb : Tendsto K.base F (𝓝 (K.endPoint l)) := by
    rw [← K.base_of_zero l]
    exact ((K.continuousOn_base (l, 0) ⟨hlρ, le_rfl, two_pos⟩).mono
      (prod_mono Subset.rfl Ioo_subset_Ico_self)).mono_left inf_le_left
  have hev : ∀ᶠ b in F, ∃ t y, y ∈ S.carrier ∧ CurveReaches D.field (K.base b) t y ∧
      D.height y = σ ∧ K.base b ∈ closure (D.inclusion '' C.region) := by
    filter_upwards [mem_inf_of_right (mem_principal_self _),
      mem_inf_of_left self_mem_nhdsWithin] with b (hbE : C.proj (K.lineAt b) ∈ Ed) hb
    obtain ⟨hreg, t, y', hy', hr', hh⟩ := hEd _ hbE
    rw [K.base_of_pos hb.2.1]
    exact ⟨t, y', hy', hr', hh, subset_closure (mem_image_of_mem _ hreg)⟩
  have : Nonempty M := ⟨y⟩
  choose! ts ys hys hrs hhs hcl using fun b (hb : ∃ t y, y ∈ S.carrier ∧
    CurveReaches D.field (K.base b) t y ∧ D.height y = σ ∧
      K.base b ∈ closure (D.inclusion '' C.region)) => hb
  obtain ⟨-, hyl⟩ := K.adapted.tendsto_crossing (ts := ts) (ys := ys)
    (hev.mono fun b hb => ⟨hcl b hb, hys b hb, hrs b hb⟩) hFb hy hr
  exact tendsto_nhds_unique ((D.isGradientLike.2.1.continuous.tendsto y).comp hyl)
    (tendsto_const_nhds.congr' (hev.mono fun b hb => (hhs b hb).symm))

/-- **The exits in one direction converge at an end.** -/
theorem exists_tendsto_exit {l : C.Decomposed} (hl : K.rho l = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {B : Set C.Decomposed} {Ed : Set D.Surface}
    (hconn : ∀ {P : Set C.Decomposed}, IsPreconnected P → ∀ {z z'}, z ∈ P → z ∉ B → z' ∈ P →
      z' ∈ B → ∃ w ∈ P, C.proj w ∈ Ed)
    (hEd : ∀ p ∈ Ed, p ∈ C.region ∧ ∃ t, ∃ y ∈ S.carrier,
      CurveReaches D.field (D.inclusion p) t y ∧ D.height y = σ)
    (hint : K.endPoint l ∉ (𝓡∂ 3).boundary M →
      (∃ p ∈ Ed, D.inclusion p = K.endPoint l) ∨
        (∃ᶠ b in 𝓝[K.lineParams] (l, 0), K.lineAt b ∉ B) ∧ ∃ T, ∃ y ∈ S.carrier,
          CurveReaches D.field (K.endPoint l) T y ∧ D.height y ≠ σ)
    {ts : C.Decomposed × ℝ → ℝ} {ys : C.Decomposed × ℝ → M}
    (hs : ∀ b ∈ K.lineParams, CurveReaches D.field (K.base b) (ts b) (ys b) ∧
      (ys b ∈ S.carrier ∨ D.height (ys b) = σ) ∧ (ys b ∈ S.carrier ↔ K.lineAt b ∉ B) ∧
      (K.lineAt b ∉ B → C.proj (K.lineAt b) ∈ C.region)) :
    ∃ T y, Tendsto ts (𝓝[K.lineParams] (l, 0)) (𝓝 T) ∧
      Tendsto ys (𝓝[K.lineParams] (l, 0)) (𝓝 y) := by
  set F := 𝓝[K.lineParams] (l, (0 : ℝ))
  have hev : ∀ᶠ b in F, b ∈ K.lineParams := self_mem_nhdsWithin
  have hmem0 : ((l, (0 : ℝ)) : C.Decomposed × ℝ) ∈ K.endParams := ⟨hl, le_rfl, by norm_num⟩
  have hF : Tendsto K.base F (𝓝 (K.endPoint l)) := by
    rw [← K.base_of_zero l]
    exact ((K.continuousOn_base (l, 0) (K.mem_domain_of_mem hmem0)).mono fun b hb =>
      K.mem_domain_of_mem (K.lineParams_subset_endParams hb))
  have hcl : ∀ b ∈ K.lineParams, K.lineAt b ∉ B →
      K.base b ∈ closure (D.inclusion '' C.region) := fun b hb hB => by
    rw [K.base_of_pos hb.2.1]
    exact subset_closure (mem_image_of_mem _ ((hs b hb).2.2.2 hB))
  by_cases hon : ∃ᶠ b in F, K.lineAt b ∈ B
  swap
  · -- all of them cross
    rw [not_frequently] at hon
    have : F.NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (K.endParams_subset_closure hmem0)
    obtain ⟨Bd, hBd⟩ := K.adapted.exists_crossing_of_mem_closure
    obtain ⟨T, -, y, hy, hr⟩ := hBd _ (isClosed_closure.mem_of_tendsto hF (by
      filter_upwards [hon, hev] with b hb hb'
      exact hcl b hb' hb))
    obtain ⟨h1, h2⟩ := K.adapted.tendsto_crossing (ts := ts) (ys := ys) (by
      filter_upwards [hon, hev] with b hb hb'
      exact ⟨hcl b hb' hb, (hs b hb').2.2.1.2 hb, (hs b hb').1⟩) hF hy hr
    exact ⟨T, y, h1, h2⟩
  have hmix : (∃ᶠ b in F, K.lineAt b ∉ B) → ∀ T, ∀ y ∈ S.carrier,
      CurveReaches D.field (K.endPoint l) T y → D.height y = σ :=
    fun hoff => K.height_crossing_of_frequently hl hconn hEd hoff hon
  obtain ⟨T, y, hr, hy⟩ : ∃ T y, CurveReaches D.field (K.endPoint l) T y ∧ D.height y = σ := by
    by_cases hb : K.endPoint l ∈ (𝓡∂ 3).boundary M
    · exact exists_extreme_of_boundary D hb (by rw [K.endPoint_height hl]; norm_num) hσ
    · rcases hint hb with ⟨p, hp, he⟩ | ⟨hoff, T, y, hy, hr, hne⟩
      · obtain ⟨-, t, y, -, hr, hh⟩ := hEd p hp
        exact ⟨t, y, he ▸ hr, hh⟩
      · exact absurd (hmix hoff T y hy hr) hne
  have hne0 : D.field (K.endPoint l) ≠ 0 := K.base_of_zero l ▸ K.field_base_ne_zero hmem0
  have key : ∀ g : Ultrafilter (C.Decomposed × ℝ), (g : Filter _) ≤ F →
      Tendsto ts g (𝓝 T) ∧ Tendsto ys g (𝓝 y) := fun g hg => by
    rcases g.em (fun b => K.lineAt b ∈ B) with hgB | hgB
    · refine tendsto_extremeTime hσ hne0 ?_ ?_ (hF.mono_left hg) hr hy
      · filter_upwards [hg hev] with b hb
        exact K.field_base_ne_zero (K.lineParams_subset_endParams hb)
      · filter_upwards [hg hev, hgB] with b hb hbB
        exact ⟨(hs b hb).1,
          (hs b hb).2.1.resolve_left fun h => (hs b hb).2.2.1.1 h hbB⟩
    · have hoff : ∃ᶠ b in F, K.lineAt b ∉ B :=
        (hgB.frequently).filter_mono hg
      obtain ⟨Bd, hBd⟩ := K.adapted.exists_crossing_of_mem_closure
      obtain ⟨T', -, y', hy', hr'⟩ := hBd _ (isClosed_closure.mem_of_tendsto (hF.mono_left hg) (by
        filter_upwards [hgB, hg hev] with b hb hb'
        exact hcl b hb' hb))
      obtain ⟨rfl, rfl⟩ := eq_of_reaches_height hne0 hr' hr
        ((hmix hoff T' y' hy' hr').trans hy.symm)
      refine K.adapted.tendsto_crossing ?_ (hF.mono_left hg) hy' hr'
      filter_upwards [hgB, hg hev] with b hb hb'
      exact ⟨hcl b hb' hb, (hs b hb').2.2.1.2 hb, (hs b hb').1⟩
  exact ⟨T, y, (tendsto_iff_ultrafilter _ _ _).2 fun g hg => (key g hg).1,
    (tendsto_iff_ultrafilter _ _ _).2 fun g hg => (key g hg).2⟩

theorem tendsto_lineParams_of_line {l : C.Decomposed} (hl : K.rho l = 1) :
    Tendsto (fun r : ℝ => (l, r)) (𝓝[>] 0) (𝓝[K.lineParams] (l, 0)) := by
  refine tendsto_nhdsWithin_iff.2
    ⟨(Continuous.prodMk_right l).continuousWithinAt.tendsto, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
  exact ⟨hl, hr⟩

/-- **The exits converge at an end.** -/
theorem exists_tendsto_lineExits {l : C.Decomposed} (hl : K.rho l = 1) :
    ∃ p, Tendsto K.lineExits (𝓝[K.lineParams] (l, 0)) (𝓝 p) := by
  have hl2 : K.rho l < 2 := by rw [hl]; norm_num
  have hnot : ∀ {p : D.Surface}, D.inclusion p = K.endPoint l →
      K.endPoint l ∉ (𝓡∂ 3).boundary M := fun {p} he hb =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (he ▸ (D.inclusion_mem_level p).1) hb
  have hcases := K.isEndFunction.end_cases l hl2
  obtain ⟨T₁, y₁, hT₁, hy₁⟩ := K.exists_tendsto_exit hl (σ := 1) (Or.inl rfl)
    (B := range C.liftB) (Ed := C.edgeA)
    (fun hP => exists_edgeA_of_isPreconnected K.adapted hP) (edge_crossing K.adapted).1
    (fun hb => by
      rcases hcases with ⟨-, ⟨hev, hE⟩ | ⟨-, hE⟩⟩ | ⟨hE, -⟩
      · obtain ⟨p, hp, he⟩ := hE.resolve_left hb
        obtain ⟨-, T, y, hy, hr, hh⟩ := (edge_crossing K.adapted).2 p hp
        refine Or.inr ⟨?_, T, y, hy, he ▸ hr, by rw [hh]; norm_num⟩
        refine (K.tendsto_lineParams_of_line hl).frequently (hev.frequently.mono fun r hr' hB => ?_)
        obtain ⟨x, hx, hxe⟩ := hr'
        obtain ⟨y', hy'⟩ := hB
        exact (C.liftA_eq_liftB_iff.1 (hxe.trans hy'.symm)).2 (interior_subset hx)
      · obtain ⟨p, hp, he⟩ := hE.resolve_left hb
        exact Or.inl ⟨p, hp, he⟩
      · exact absurd hE.1 hb)
    (ts := fun b => (K.lineExits b).1.2) (ys := fun b => (K.lineExits b).2.2) fun b hb => by
      have h := K.lineExits_spec hb
      exact ⟨by rw [K.base_of_pos hb.2.1]; exact h.reaches_upper, h.upper_out,
        h.upper_mem_iff K.adapted, fun hB => (C.mem_range_liftA_of_notMem_range_liftB hB).2⟩
  obtain ⟨T₀, y₀, hT₀, hy₀⟩ := K.exists_tendsto_exit hl (σ := -1) (Or.inr rfl)
    (B := range C.liftA) (Ed := C.edgeB)
    (fun hP => exists_edgeB_of_isPreconnected K.adapted hP) (edge_crossing K.adapted).2
    (fun hb => by
      rcases hcases with ⟨-, ⟨-, hE⟩ | ⟨hev, hE⟩⟩ | ⟨hE, -⟩
      · obtain ⟨p, hp, he⟩ := hE.resolve_left hb
        exact Or.inl ⟨p, hp, he⟩
      · obtain ⟨p, hp, he⟩ := hE.resolve_left hb
        obtain ⟨-, T, y, hy, hr, hh⟩ := (edge_crossing K.adapted).1 p hp
        refine Or.inr ⟨?_, T, y, hy, he ▸ hr, by rw [hh]; norm_num⟩
        refine (K.tendsto_lineParams_of_line hl).frequently (hev.frequently.mono fun r hr' hA => ?_)
        obtain ⟨x, hx, hxe⟩ := hr'
        obtain ⟨y', hy'⟩ := hA
        obtain ⟨h1, h2⟩ := C.liftA_eq_liftB_iff.1 (hy'.trans hxe.symm)
        exact h2 (h1 ▸ interior_subset hx)
      · exact absurd hE.1 hb)
    (ts := fun b => (K.lineExits b).1.1) (ys := fun b => (K.lineExits b).2.1) fun b hb => by
      have h := K.lineExits_spec hb
      exact ⟨by rw [K.base_of_pos hb.2.1]; exact h.reaches_lower, h.lower_out,
        h.lower_mem_iff K.adapted, fun hA => (C.mem_range_liftB_of_notMem_range_liftA hA).2⟩
  exact ⟨((T₀, T₁), y₀, y₁), (hT₀.prodMk_nhds hT₁).prodMk_nhds (hy₀.prodMk_nhds hy₁)⟩

theorem continuousOn_lineExits : ContinuousOn K.lineExits K.lineParams := by
  intro b hb
  have hlt : Tendsto K.lineAt (𝓝[K.lineParams] b) (𝓝 (K.lineAt b)) :=
    (K.continuousOn_lineAt b ⟨(K.mem_domain_of_mem (K.lineParams_subset_endParams hb)).1, hb.2.1,
      by linarith [hb.2.2]⟩).mono fun c hc =>
        ⟨(K.mem_domain_of_mem (K.lineParams_subset_endParams hc)).1, hc.2.1, by linarith [hc.2.2]⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := tendsto_segment K.adapted
    (by filter_upwards [self_mem_nhdsWithin] with c hc using K.lineExits_spec hc) hlt
    (K.lineExits_spec hb)
  exact (h1.prodMk_nhds h3).prodMk_nhds (h2.prodMk_nhds h4)

theorem exists_tendsto_lineExits_of_mem {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams) :
    ∃ p, Tendsto K.lineExits (𝓝[K.lineParams] b) (𝓝 p) := by
  rcases hb.2.1.eq_or_lt with h | h
  · rw [show b = (b.1, 0) from Prod.ext rfl h.symm]
    exact K.exists_tendsto_lineExits hb.1
  · exact ⟨_, K.continuousOn_lineExits b ⟨hb.1, h, hb.2.2⟩⟩

/-- **The exits are continuous up to the ends.** -/
theorem continuousOn_endTimes : ContinuousOn K.endTimes K.endParams :=
  continuousOn_extendFrom K.endParams_subset_closure fun _ hb =>
    K.exists_tendsto_lineExits_of_mem hb

theorem endTimes_of_mem {b : C.Decomposed × ℝ} (hb : b ∈ K.lineParams) :
    K.endTimes b = K.lineExits b :=
  extendFrom_extends K.continuousOn_lineExits b hb

theorem isSegment_endTimes {b : C.Decomposed × ℝ} (hb : b ∈ K.lineParams) :
    IsSegment D C S (K.lineAt b) (K.endTimes b).1.1 (K.endTimes b).1.2 (K.endTimes b).2.1
      (K.endTimes b).2.2 := by
  rw [K.endTimes_of_mem hb]
  exact K.lineExits_spec hb

/-- **The three kinds of segments.** -/
theorem endTimes_spec {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams) :
    CurveReaches D.field (K.base b) (K.endTimes b).1.1 (K.endTimes b).2.1 ∧
    CurveReaches D.field (K.base b) (K.endTimes b).1.2 (K.endTimes b).2.2 ∧
    (K.endTimes b).1.1 ≤ (K.endTimes b).1.2 ∧
    ((K.side b = -1 ∧ (K.endTimes b).2.2 ∈ S.carrier ∧ D.height (K.endTimes b).2.1 = -1) ∨
      (K.side b = 1 ∧ (K.endTimes b).2.1 ∈ S.carrier ∧ D.height (K.endTimes b).2.2 = 1) ∨
      (K.side b = 0 ∧ D.height (K.endTimes b).2.1 = -1 ∧ D.height (K.endTimes b).2.2 = 1 ∧
        ∀ r p, CurveReaches D.field (K.base b) r p → p ∉ S.carrier)) := by
  classical
  rcases hb.2.1.eq_or_lt with h0 | h0
  swap
  · have hb' : b ∈ K.lineParams := ⟨hb.1, h0, hb.2.2⟩
    have h := K.isSegment_endTimes hb'
    rw [K.base_of_pos h0]
    refine ⟨h.reaches_lower, h.reaches_upper, h.lt.le, ?_⟩
    rw [side, if_pos h0]
    by_cases hB : K.lineAt b ∉ range C.liftB
    · rw [if_pos hB]
      exact Or.inl ⟨rfl, (h.upper_mem_iff K.adapted).2 hB, h.lower_out.resolve_left fun hy =>
        (h.lower_mem_iff K.adapted).1 hy (C.mem_range_liftA_of_notMem_range_liftB hB).1⟩
    rw [if_neg hB]
    by_cases hA : K.lineAt b ∉ range C.liftA
    · rw [if_pos hA]
      exact Or.inr (Or.inl ⟨rfl, (h.lower_mem_iff K.adapted).2 hA,
        h.upper_out.resolve_left fun hy => (h.upper_mem_iff K.adapted).1 hy (not_not.1 hB)⟩)
    rw [if_neg hA]
    refine Or.inr (Or.inr ⟨rfl, h.lower_out.resolve_left fun hy =>
      (h.lower_mem_iff K.adapted).1 hy (not_not.1 hA),
      h.upper_out.resolve_left fun hy => (h.upper_mem_iff K.adapted).1 hy (not_not.1 hB),
      fun r p hr hp => ?_⟩)
    exact C.notMem_range_liftB_of_mem_range_liftA (K.adapted.mem_region_of_crossing hp hr)
      (not_not.1 hA) (not_not.1 hB)
  obtain ⟨l, r⟩ := b
  obtain rfl : (0 : ℝ) = r := h0
  have hl : K.rho l = 1 := hb.1
  obtain ⟨p, hp⟩ := K.exists_tendsto_lineExits hl
  have : (𝓝[K.lineParams] ((l, 0) : C.Decomposed × ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (K.endParams_subset_closure hb)
  have he : K.endTimes (l, 0) = p := extendFrom_eq (K.endParams_subset_closure hb) hp
  rw [he, K.base_of_zero]
  have hbase : Tendsto K.base (𝓝[K.lineParams] (l, 0)) (𝓝 (K.endPoint l)) := by
    rw [← K.base_of_zero l]
    exact ((K.continuousOn_base (l, 0) (K.mem_domain_of_mem hb)).mono fun b hb =>
      K.mem_domain_of_mem (K.lineParams_subset_endParams hb))
  have hev : ∀ᶠ b in 𝓝[K.lineParams] (l, (0 : ℝ)),
      CurveReaches D.field (K.base b) (K.lineExits b).1.1 (K.lineExits b).2.1 ∧
      CurveReaches D.field (K.base b) (K.lineExits b).1.2 (K.lineExits b).2.2 ∧
      (K.lineExits b).1.1 ≤ (K.lineExits b).1.2 := by
    filter_upwards [self_mem_nhdsWithin] with b hb'
    rw [K.base_of_pos hb'.2.1]
    exact ⟨(K.lineExits_spec hb').reaches_lower, (K.lineExits_spec hb').reaches_upper,
      (K.lineExits_spec hb').lt.le⟩
  have h11 := ((continuous_fst.comp continuous_fst).tendsto p).comp hp
  have h12 := ((continuous_snd.comp continuous_fst).tendsto p).comp hp
  have h21 := ((continuous_fst.comp continuous_snd).tendsto p).comp hp
  have h22 := ((continuous_snd.comp continuous_snd).tendsto p).comp hp
  simp only [comp_def] at h11 h12 h21 h22
  have hr₀ : CurveReaches D.field (K.endPoint l) p.1.1 p.2.1 := by
    obtain ⟨y, hy, hyl⟩ := exists_curveReaches_of_tendsto D.isGradientLike.1
      (hev.mono fun b hb => hb.1) hbase h11
    rwa [tendsto_nhds_unique h21 hyl]
  have hr₁ : CurveReaches D.field (K.endPoint l) p.1.2 p.2.2 := by
    obtain ⟨y, hy, hyl⟩ := exists_curveReaches_of_tendsto D.isGradientLike.1
      (hev.mono fun b hb => hb.2.1) hbase h12
    rwa [tendsto_nhds_unique h22 hyl]
  refine ⟨hr₀, hr₁, le_of_tendsto_of_tendsto h11 h12 (hev.mono fun b hb => hb.2.2), ?_⟩
  -- the limits along the line
  set c : ℝ → C.Decomposed × ℝ := fun r => (l, r)
  have hline := K.tendsto_lineParams_of_line hl
  have hg21 := h21.comp hline
  have hg22 := h22.comp hline
  have hmem : ∀ᶠ r in 𝓝[>] (0 : ℝ), c r ∈ K.lineParams := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
    exact ⟨hl, hr⟩
  have hextreme : ∀ {f : ℝ → M} {y : M} {σ : ℝ}, Tendsto f (𝓝[>] 0) (𝓝 y) →
      (∀ᶠ r in 𝓝[>] 0, D.height (f r) = σ) → D.height y = σ := fun hf hh =>
    tendsto_nhds_unique ((D.isGradientLike.2.1.continuous.tendsto _).comp hf)
      (tendsto_const_nhds.congr' (hh.mono fun r hr => hr.symm))
  rw [side, if_neg (lt_irrefl _)]
  by_cases h1 : ∀ᶠ r in 𝓝[>] 0, K.line l r ∈ D.firstSheet C
  · rw [if_pos h1]
    have key : ∀ᶠ r in 𝓝[>] (0 : ℝ), (K.lineExits (l, r)).2.2 ∈ S.carrier ∧
        D.height (K.lineExits (l, r)).2.1 = -1 := by
      filter_upwards [h1, hmem] with r ⟨x, hx, hxe⟩ hr
      have h := K.lineExits_spec hr
      refine ⟨(h.upper_mem_iff K.adapted).2 ?_, h.lower_out.resolve_left fun hy =>
        (h.lower_mem_iff K.adapted).1 hy ⟨x, hxe⟩⟩
      rintro ⟨y, hy⟩
      exact (C.liftA_eq_liftB_iff.1 (hxe.trans hy.symm)).2 (interior_subset hx)
    exact Or.inl ⟨rfl, S.isClosed_carrier.mem_of_tendsto hg22 (key.mono fun r hr => hr.1),
      hextreme hg21 (key.mono fun r hr => hr.2)⟩
  rw [if_neg h1]
  by_cases h2 : ∀ᶠ r in 𝓝[>] 0, K.line l r ∈ D.secondSheet C
  · rw [if_pos h2]
    have key : ∀ᶠ r in 𝓝[>] (0 : ℝ), (K.lineExits (l, r)).2.1 ∈ S.carrier ∧
        D.height (K.lineExits (l, r)).2.2 = 1 := by
      filter_upwards [h2, hmem] with r ⟨x, hx, hxe⟩ hr
      have h := K.lineExits_spec hr
      refine ⟨(h.lower_mem_iff K.adapted).2 ?_, h.upper_out.resolve_left fun hy =>
        (h.upper_mem_iff K.adapted).1 hy ⟨x, hxe⟩⟩
      rintro ⟨y, hy⟩
      obtain ⟨e1, e2⟩ := C.liftA_eq_liftB_iff.1 (hy.trans hxe.symm)
      exact e2 (e1 ▸ interior_subset hx)
    exact Or.inr (Or.inl ⟨rfl, S.isClosed_carrier.mem_of_tendsto hg21 (key.mono fun r hr => hr.1),
      hextreme hg22 (key.mono fun r hr => hr.2)⟩)
  rw [if_neg h2]
  rcases K.isEndFunction.end_cases l (by rw [hl]; norm_num) with
    ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨⟨-, hncl⟩, hout⟩
  · exact absurd h h1
  · exact absurd h h2
  have key : ∀ᶠ r in 𝓝[>] (0 : ℝ), D.height (K.lineExits (l, r)).2.1 = -1 ∧
      D.height (K.lineExits (l, r)).2.2 = 1 := by
    filter_upwards [hout, hmem] with r hr hr'
    have h := K.lineExits_spec hr'
    exact ⟨h.lower_out.resolve_left fun hy =>
      hr (C.mem_range_liftB_of_notMem_range_liftA ((h.lower_mem_iff K.adapted).1 hy)).2,
      h.upper_out.resolve_left fun hy =>
      hr (C.mem_range_liftA_of_notMem_range_liftB ((h.upper_mem_iff K.adapted).1 hy)).2⟩
  refine Or.inr (Or.inr ⟨rfl, hextreme hg21 (key.mono fun r hr => hr.1),
    hextreme hg22 (key.mono fun r hr => hr.2), fun r y hr hy => hncl ?_⟩)
  obtain ⟨q, hq, t, ht⟩ := K.adapted.exists_start_mem_closure hy
  obtain ⟨-, rfl⟩ := eq_of_reaches_level (height_eq_zero_of_mem_closure hq)
    (K.endPoint_height hl) (ht.trans D.isGradientLike.1 hr.symm)
  exact hq

end CutData

end FarFloer.Sutured

end
