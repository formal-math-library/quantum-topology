/-
Trisections cut out by three functions and wall systems of a field.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Cuts
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Walls

Three functions `left`, `right`, `top`, the last two of opposite signs on the level of `left` and
equal up to sign there near the surface `{left = 0, right = 0}`, cut a four-manifold into the three
pieces `{left ≤ 0, right ≤ 0}`, `{0 ≤ right, top ≤ 0}` and `{0 ≤ left, 0 ≤ top}` around this
surface.  They form a wall system of a
field when they are cuts of it, `left` and `right` with the zeros of index at most one below and
`top` with those of index at most two below.  Every orbit into a zero of index two then crosses the
level of `right` below that of `left`.

## Main definitions

* `HandleCalculus.Trisect.WallTriple M`: three functions, with `piece`, `surface` and `side`.
* `HandleCalculus.Trisect.WallTriple.IsRegular`: the three walls meet only in the surface, and
  transversally there.
* `HandleCalculus.Trisect.IsWallSystem X φ W`: the walls of a field with linear zeros.

## Main results

* `HandleCalculus.Trisect.WallTriple.IsRegular.iUnion_piece`, `piece_zero_inter_one`,
  `piece_one_inter_two`, `piece_two_inter_zero`, `iInter_piece`.
* `HandleCalculus.Trisect.IsWallSystem.isRegular`.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- Three real functions, the walls of a decomposition into three pieces. -/
structure WallTriple (M : Type*) where
  /-- The wall between the first and the third piece. -/
  left : M → ℝ
  /-- The wall between the first and the second piece. -/
  right : M → ℝ
  /-- The wall between the second and the third piece. -/
  top : M → ℝ

namespace WallTriple

variable {M : Type*} (W : WallTriple M)

/-- The three pieces. -/
def piece : Fin 3 → Set M :=
  ![{x | W.left x ≤ 0 ∧ W.right x ≤ 0},
    {x | 0 ≤ W.right x ∧ W.top x ≤ 0},
    {x | 0 ≤ W.left x ∧ 0 ≤ W.top x}]

/-- The surface on which the three walls meet. -/
def surface : Set M := {x | W.left x = 0 ∧ W.right x = 0}

/-- The open side of the surface in the level of `right`, below `left`. -/
def side : Set M := {x | W.right x = 0 ∧ W.left x < 0}

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The walls are smooth, their levels regular where they bound pieces; on the level of `left` the
other two have opposite signs, and are opposite near the surface; `top` is positive where `left` is
positive and `right` is not, and not positive where `right` is not negative and `left` not
positive; any two walls are transverse on the surface. -/
structure IsRegular [IsManifold (𝓡 4) ∞ M] : Prop where
  /-- The first wall is smooth. -/
  contMDiff_left : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ W.left
  /-- The second wall is smooth. -/
  contMDiff_right : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ W.right
  /-- The third wall is smooth. -/
  contMDiff_top : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ W.top
  /-- The level of the first wall is regular not above the second. -/
  left_ne_zero : ∀ x, W.left x = 0 → W.right x ≤ 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x ≠ 0
  /-- The level of the second wall is regular not above the first. -/
  right_ne_zero : ∀ x, W.right x = 0 → W.left x ≤ 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x ≠ 0
  /-- The level of the third wall is regular not below the first. -/
  top_ne_zero : ∀ x, W.top x = 0 → 0 ≤ W.left x → differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x ≠ 0
  /-- On the first wall, below the second one is above the third. -/
  top_pos_of_neg : ∀ x, W.left x = 0 → W.right x < 0 → 0 < W.top x
  /-- On the first wall, above the second one is below the third. -/
  top_neg_of_pos : ∀ x, W.left x = 0 → 0 < W.right x → W.top x < 0
  /-- On the first wall the other two are opposite near the surface. -/
  top_eq_near : ∀ x, W.left x = 0 → W.right x = 0 →
    ∀ᶠ y in 𝓝 x, W.left y = 0 → W.top y = -W.right y
  /-- Not above the first and not below the second wall one is not above the third. -/
  top_nonpos : ∀ x, W.left x ≤ 0 → 0 ≤ W.right x → W.top x ≤ 0
  /-- Above the first and not above the second wall one is above the third. -/
  top_pos : ∀ x, 0 < W.left x → W.right x ≤ 0 → 0 < W.top x
  /-- The first two walls are transverse. -/
  indep_left_right : ∀ x, W.left x = 0 → W.right x = 0 → LinearIndependent ℝ
    ![differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x, differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x]
  /-- The last two walls are transverse. -/
  indep_right_top : ∀ x, W.left x = 0 → W.right x = 0 → LinearIndependent ℝ
    ![differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x, differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x]

namespace IsRegular

variable {W} [IsManifold (𝓡 4) ∞ M] (h : W.IsRegular)
include h

/-- On the first wall the third vanishes exactly with the second. -/
theorem top_eq_zero_iff {x : M} (ha : W.left x = 0) : W.top x = 0 ↔ W.right x = 0 := by
  refine ⟨fun hc => ?_, fun hb => ?_⟩
  · rcases lt_trichotomy (W.right x) 0 with hb | hb | hb
    · exact absurd hc (h.top_pos_of_neg x ha hb).ne'
    · exact hb
    · exact absurd hc (h.top_neg_of_pos x ha hb).ne
  · rw [(h.top_eq_near x ha hb).self_of_nhds ha, hb, neg_zero]

/-- The pieces cover the manifold. -/
theorem iUnion_piece : ⋃ c, W.piece c = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  rcases le_or_gt (W.left x) 0 with ha | ha
  · rcases le_or_gt (W.right x) 0 with hb | hb
    · exact ⟨0, ha, hb⟩
    · exact ⟨1, hb.le, h.top_nonpos x ha hb.le⟩
  · rcases le_or_gt 0 (W.top x) with hc | hc
    · exact ⟨2, ha.le, hc⟩
    · refine ⟨1, ?_, hc.le⟩
      by_contra hb
      exact absurd (h.top_pos x ha (le_of_lt (not_le.1 hb))) hc.asymm

/-- The first two pieces meet in the second wall below the first. -/
theorem piece_zero_inter_one :
    W.piece 0 ∩ W.piece 1 = {x | W.right x = 0 ∧ W.left x ≤ 0} := by
  ext x
  constructor
  · rintro ⟨⟨ha, hb⟩, hb', -⟩
    exact ⟨le_antisymm hb hb', ha⟩
  · rintro ⟨hb, ha⟩
    exact ⟨⟨ha, hb.le⟩, hb.ge, h.top_nonpos x ha hb.ge⟩

/-- The last two pieces meet in the third wall above the first. -/
theorem piece_one_inter_two :
    W.piece 1 ∩ W.piece 2 = {x | W.top x = 0 ∧ 0 ≤ W.left x} := by
  ext x
  constructor
  · rintro ⟨⟨-, hc'⟩, ha, hc⟩
    exact ⟨le_antisymm hc' hc, ha⟩
  · rintro ⟨hc, ha⟩
    refine ⟨⟨?_, hc.le⟩, ha, hc.ge⟩
    rcases ha.eq_or_lt with ha0 | ha0
    · exact ((h.top_eq_zero_iff ha0.symm).1 hc).ge
    · by_contra hb
      have := h.top_pos x ha0 (le_of_lt (not_le.1 hb))
      linarith

/-- The third and the first piece meet in the first wall below the second. -/
theorem piece_two_inter_zero :
    W.piece 2 ∩ W.piece 0 = {x | W.left x = 0 ∧ W.right x ≤ 0} := by
  ext x
  constructor
  · rintro ⟨⟨ha, -⟩, ha', hb⟩
    exact ⟨le_antisymm ha' ha, hb⟩
  · rintro ⟨ha, hb⟩
    refine ⟨⟨ha.ge, ?_⟩, ha.le, hb⟩
    rcases hb.eq_or_lt with hb0 | hb0
    · exact ((h.top_eq_zero_iff ha).2 hb0).ge
    · exact (h.top_pos_of_neg x ha hb0).le

/-- The pieces meet in the surface. -/
theorem iInter_piece : ⋂ c, W.piece c = W.surface := by
  ext x
  constructor
  · intro hx
    have h0 := mem_iInter.1 hx 0
    have h1 := mem_iInter.1 hx 1
    have h2 := mem_iInter.1 hx 2
    exact ⟨le_antisymm h0.1 h2.1, le_antisymm h0.2 h1.1⟩
  · rintro ⟨ha, hb⟩
    have hc : W.top x = 0 := (h.top_eq_zero_iff ha).2 hb
    refine mem_iInter.2 fun c => ?_
    fin_cases c
    · exact ⟨ha.le, hb.le⟩
    · exact ⟨hb.ge, hc.le⟩
    · exact ⟨ha.ge, hc.ge⟩

end IsRegular

end WallTriple

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- If `c = -b` near a point of a regular level of `a` on this level, their differentials at the
point are opposite along it. -/
theorem differential_add_eq_zero_of_eq_neg {a b c : M → ℝ} (ha : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ a)
    (hb : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b) (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ c)
    {x : M} (he : ∀ᶠ y in 𝓝 x, a y = 0 → c y = -b y) (hx : a x = 0) {w : EuclideanSpace ℝ (Fin 4)}
    (hw : differential (𝓡 4) 𝓘(ℝ, ℝ) a x w ≠ 0) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : differential (𝓡 4) 𝓘(ℝ, ℝ) a x v = 0) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) c x v + differential (𝓡 4) 𝓘(ℝ, ℝ) b x v = 0 := by
  set e := chartAt (EuclideanSpace ℝ (Fin 4)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hstrict : ∀ {u : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u →
      HasStrictFDerivAt (u ∘ e.symm) (fderiv ℝ (u ∘ e.symm) (e x)) (e x) := fun hu =>
    ((contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x)))).contDiffAt
        (e.open_target.mem_nhds (e.map_source hxe))).hasStrictFDerivAt (by simp)
  have hd : ∀ {u : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u → ∀ z,
      differential (𝓡 4) 𝓘(ℝ, ℝ) u x z = fderiv ℝ (u ∘ e.symm) (e x) z := fun hu z => by
    rw [differential, ((hu x).mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have hext : IsLocalExtrOn ((c + b) ∘ e.symm) {z | (a ∘ e.symm) z = (a ∘ e.symm) (e x)}
      (e x) := by
    refine .inl ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((e.tendsto_symm hxe).eventually he)] with z hz hez
    have hz0 : a (e.symm z) = 0 := by
      simpa [e.left_inv hxe, hx] using (hz : a (e.symm z) = a (e.symm (e x)))
    exact le_of_eq (by simp [hez hz0, e.left_inv hxe, he.self_of_nhds hx])
  obtain ⟨r, s, hne, hrs⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d (hstrict ha)
    ((hstrict hc).add (hstrict hb))
  have hA : ∀ z, r * differential (𝓡 4) 𝓘(ℝ, ℝ) a x z + s * (differential (𝓡 4) 𝓘(ℝ, ℝ) c x z +
      differential (𝓡 4) 𝓘(ℝ, ℝ) b x z) = 0 := fun z => by
    have := DFunLike.congr_fun hrs z
    simpa [hd ha, hd hb, hd hc, mul_add] using this
  have h1 := hA v
  rw [hv, mul_zero, zero_add] at h1
  refine (mul_eq_zero.1 h1).resolve_left fun hs0 => hne ?_
  have h2 := hA w
  rw [hs0, zero_mul, add_zero] at h2
  exact Prod.ext ((mul_eq_zero.1 h2).resolve_right hw) hs0

/-- The walls `W` form a wall system of the field `X` with the flow `φ`: all three are cuts, the
first two with the zeros of index at most one below and the third with those of index at most two
below; on the first level the other two have opposite signs and are opposite near the surface, and
the first two are transverse on the surface.  Every orbit runs between zeros. -/
structure IsWallSystem (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (W : WallTriple M) :
    Prop extends IsConvergentFlow X φ where
  /-- The first wall is crossed upwards. -/
  cut_left : IsFlowCut X W.left
  /-- The second wall is crossed upwards. -/
  cut_right : IsFlowCut X W.right
  /-- The third wall is crossed upwards. -/
  cut_top : IsFlowCut X W.top
  /-- The zeros below the first wall are those of index at most one. -/
  left_neg_iff : ∀ p i, IsLinearZero X p i → (W.left p < 0 ↔ i ≤ 1)
  /-- The zeros below the second wall are those of index at most one. -/
  right_neg_iff : ∀ p i, IsLinearZero X p i → (W.right p < 0 ↔ i ≤ 1)
  /-- The zeros below the third wall are those of index at most two. -/
  top_neg_iff : ∀ p i, IsLinearZero X p i → (W.top p < 0 ↔ i ≤ 2)
  /-- On the first wall, below the second one is above the third. -/
  top_pos_of_neg : ∀ x, W.left x = 0 → W.right x < 0 → 0 < W.top x
  /-- On the first wall, above the second one is below the third. -/
  top_neg_of_pos : ∀ x, W.left x = 0 → 0 < W.right x → W.top x < 0
  /-- On the first wall the other two are opposite near the surface. -/
  top_eq_near : ∀ x, W.left x = 0 → W.right x = 0 →
    ∀ᶠ y in 𝓝 x, W.left y = 0 → W.top y = -W.right y
  /-- The first two walls are transverse. -/
  indep_left_right : ∀ x, W.left x = 0 → W.right x = 0 → LinearIndependent ℝ
    ![differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x, differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x]

namespace IsWallSystem

variable {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {W : WallTriple M}
  (h : IsWallSystem X φ W)
include h

/-- An orbit which is not below the first wall and not above the second has passed the first wall
where it was below the second, so it is above the third. -/
theorem top_pos {y : M} (ha : 0 < W.left y) (hb : W.right y ≤ 0) : 0 < W.top y := by
  obtain ⟨p, hp, hlim⟩ := h.exists_tendsto_atBot y
  obtain ⟨i, hi⟩ := h.isLinearZero p hp
  have hC : ∀ {u : M → ℝ}, IsFlowCut X u →
      Tendsto (fun t => u (φ t y)) atBot (𝓝 (u p)) :=
    fun hu => (hu.contMDiff.continuous.tendsto p).comp hlim
  have hbp : W.right p < 0 := by
    refine (h.cut_right.ne_zero_of_field_eq_zero hp).lt_or_gt.resolve_right fun hpos => ?_
    obtain ⟨s, hs, hs0⟩ := (((hC h.cut_right).eventually (eventually_gt_nhds hpos)).and
      (eventually_lt_atBot 0)).exists
    have := h.cut_right.pos_of_lt h.isFlow hs.le hs0
    rw [h.isFlow.map_zero] at this
    linarith
  have hap : W.left p < 0 := (h.left_neg_iff p i hi).2 ((h.right_neg_iff p i hi).1 hbp)
  obtain ⟨s, hs, hs0⟩ := (((hC h.cut_left).eventually (eventually_lt_nhds hap)).and
    (eventually_lt_atBot 0)).exists
  have hc : Continuous fun t => W.left (φ t y) := h.cut_left.contMDiff.continuous.comp
    (h.isFlow.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Ioo hs0.le hc.continuousOn
    (show (0 : ℝ) ∈ Ioo (W.left (φ s y)) (W.left (φ 0 y)) from
      ⟨hs, by rwa [h.isFlow.map_zero]⟩)
  have hbu : W.right (φ u y) < 0 := by
    by_contra hcon
    have := h.cut_right.pos_of_lt h.isFlow (not_lt.1 hcon) hu.2
    rw [h.isFlow.map_zero] at this
    linarith
  have hcu : 0 < W.top (φ u y) := h.top_pos_of_neg _ hu0 hbu
  have := h.cut_top.pos_of_lt h.isFlow hcu.le hu.2
  rwa [h.isFlow.map_zero] at this

/-- An orbit which is not above the first wall and not below the second reaches the first wall, if
ever, above the second, where it is below the third. -/
theorem top_nonpos {y : M} (ha : W.left y ≤ 0) (hb : 0 ≤ W.right y) : W.top y ≤ 0 := by
  by_contra! hc
  rcases ha.eq_or_lt with ha0 | ha0
  · rcases hb.eq_or_lt with hb0 | hb0
    · rw [(h.top_eq_near y ha0 hb0.symm).self_of_nhds ha0, ← hb0, neg_zero] at hc
      exact lt_irrefl _ hc
    · exact (h.top_neg_of_pos y ha0 hb0).not_gt hc
  obtain ⟨p, hp, hlim⟩ := h.exists_tendsto_atTop y
  obtain ⟨i, hi⟩ := h.isLinearZero p hp
  have hC : ∀ {u : M → ℝ}, IsFlowCut X u →
      Tendsto (fun t => u (φ t y)) atTop (𝓝 (u p)) :=
    fun hu => (hu.contMDiff.continuous.tendsto p).comp hlim
  have hcp : 0 < W.top p := by
    refine (h.cut_top.ne_zero_of_field_eq_zero hp).lt_or_gt.resolve_left fun hneg => ?_
    obtain ⟨s, hs, hs0⟩ := (((hC h.cut_top).eventually (eventually_lt_nhds hneg)).and
      (eventually_gt_atTop 0)).exists
    have := h.cut_top.pos_of_lt h.isFlow (s := 0) (t := s) (x := y)
      (by rw [h.isFlow.map_zero]; exact hc.le) hs0
    exact this.not_gt hs
  have hap : 0 < W.left p := (h.cut_left.ne_zero_of_field_eq_zero hp).lt_or_gt.resolve_left
    fun hneg => by
      have h1 := (h.left_neg_iff p i hi).1 hneg
      exact hcp.not_gt ((h.top_neg_iff p i hi).2 (h1.trans one_le_two))
  obtain ⟨s, hs, hs0⟩ := (((hC h.cut_left).eventually (eventually_gt_nhds hap)).and
    (eventually_gt_atTop 0)).exists
  have hcont : Continuous fun t => W.left (φ t y) := h.cut_left.contMDiff.continuous.comp
    (h.isFlow.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Ioo hs0.le hcont.continuousOn
    (show (0 : ℝ) ∈ Ioo (W.left (φ 0 y)) (W.left (φ s y)) from
      ⟨by rwa [h.isFlow.map_zero], hs⟩)
  have hbu : 0 < W.right (φ u y) :=
    h.cut_right.pos_of_lt h.isFlow (s := 0) (by rwa [h.isFlow.map_zero]) hu.1
  have hcu : 0 < W.top (φ u y) :=
    h.cut_top.pos_of_lt h.isFlow (s := 0) (by rw [h.isFlow.map_zero]; exact hc.le) hu.1
  exact hcu.not_gt (h.top_neg_of_pos _ hu0 hbu)

/-- The walls of a wall system are regular. -/
theorem isRegular : W.IsRegular where
  contMDiff_left := h.cut_left.contMDiff
  contMDiff_right := h.cut_right.contMDiff
  contMDiff_top := h.cut_top.contMDiff
  left_ne_zero x hx _ e := by simpa [e] using h.cut_left.pos x hx
  right_ne_zero x hx _ e := by simpa [e] using h.cut_right.pos x hx
  top_ne_zero x hx _ e := by simpa [e] using h.cut_top.pos x hx
  top_pos_of_neg := h.top_pos_of_neg
  top_neg_of_pos := h.top_neg_of_pos
  top_eq_near := h.top_eq_near
  top_nonpos _ := h.top_nonpos
  top_pos _ := h.top_pos
  indep_left_right := h.indep_left_right
  indep_right_top x hx hy := by
    have hz : W.top x = 0 := by rw [(h.top_eq_near x hx hy).self_of_nhds hx, hy, neg_zero]
    set A := differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x
    set B := differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x
    set C := differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x
    have hB : 0 < B (X x) := h.cut_right.pos x hy
    have hC : 0 < C (X x) := h.cut_top.pos x hz
    refine (LinearIndependent.pair_iff' fun e => by simp [e] at hB).2 fun r hr => ?_
    -- on the kernel of `A` the differentials `B` and `C` are opposite
    have hker : ∀ v, A v = 0 → C v = -B v := fun v hv =>
      eq_neg_of_add_eq_zero_left (differential_add_eq_zero_of_eq_neg h.cut_left.contMDiff
        h.cut_right.contMDiff h.cut_top.contMDiff (h.top_eq_near x hx hy) hx
            (h.cut_left.pos x hx).ne'
        hv)
    have hr' : 0 < r := by
      have e : r * B (X x) = C (X x) := by rw [← hr]; rfl
      by_contra hcon
      nlinarith [not_lt.1 hcon]
    have hBker : ∀ v, A v = 0 → B v = 0 := fun v hv => by
      have e : r * B v = C v := by rw [← hr]; rfl
      have := hker v hv
      nlinarith
    have hA : (0 : ℝ) < A (X x) := h.cut_left.pos x hx
    have hBA : (B (X x) / A (X x)) • A = B := ContinuousLinearMap.ext fun v => by
      have h0 := hBker (v - (A v / A (X x)) • X x) (by
        simp only [map_sub, map_smul, smul_eq_mul]
        field_simp
        ring)
      simp only [map_sub, map_smul, smul_eq_mul] at h0
      show B (X x) / A (X x) * A v = B v
      field_simp at h0 ⊢
      linarith
    exact (LinearIndependent.pair_iff' (x := A) fun e => by rw [e] at hA; exact lt_irrefl _ hA).1
      (h.indep_left_right x hx hy) _ hBA

end IsWallSystem

end HandleCalculus.Trisect

end
