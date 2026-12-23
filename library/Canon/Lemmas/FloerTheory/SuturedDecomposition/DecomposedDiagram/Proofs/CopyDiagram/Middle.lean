/-
The middle points of the pieces that are not too short.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.ModelCopy
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.EndPush
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.HeightPoint
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Frames

/-!
# The middle of the pieces

In a cut model every piece longer than the width has one point at level zero, smooth in the
piece.  After the push off the ends this embeds the decomposed surface onto the middle level,
with the field as positive normal.

## Main results

* `FarFloer.Sutured.CutData.exists_piece_of_level_eq_zero`
* `FarFloer.Sutured.CutData.exists_middle`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

namespace CutData

variable [CompactSpace M] [T2Space M] {γ : SuturedManifold o} {D : BalancedDiagram γ}
  {C : SurfaceCut D.Surface} {S : DecomposingSurface γ} (K : CutData D C S)

/-- A piece longer than the width is above the width. -/
theorem width_lt_radius {z : C.Decomposed} {t : ℝ} {x : M} (h : D.IsOnPiece C S z t x)
    (hz : K.width < K.rho z) : K.width < K.radius x := by
  rcases le_or_gt (K.rho z) (1 / 2) with h' | h'
  · rwa [K.isCutModel.eq_end z t x h h']
  · linarith [K.isCutModel.half_lt z t x h h', K.isCutModel.delta_mem.2]

/-- The level increases along such a piece. -/
theorem level_lt_level {z : C.Decomposed} {t t' : ℝ} {x x' : M} (h : D.IsOnPiece C S z t x)
    (h' : D.IsOnPiece C S z t' x') (hz : K.width < K.rho z) (hlt : t < t') :
    K.level x < K.level x' := by
  obtain ⟨c, hc, rfl, rfl, hon⟩ := h.exists_curve h'
  rw [uIcc_of_le hlt.le] at hc hon
  exact K.isCutModel.height_lt c t t' hlt hc
    (fun s hs => ⟨(hon s hs).2.1,
      by linarith [K.width_lt_radius (hon s hs) hz, K.isCutModel.delta_mem.1]⟩)
    (BalancedDiagram.field_ne_zero_of_reaches
      (BalancedDiagram.field_ne_zero_of_height_eq_zero (D.inclusion_mem_level _).2) h.1)

/-- The zeros are not at level zero. -/
theorem level_ne_zero_of_field_eq_zero {p : M} (hp : D.field p = 0) : K.level p ≠ 0 := by
  rcases ((D.isGradientLike.2.2.2.1) p).1 hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
  exacts [(K.isRegular.lowerZero_neg i).ne, (K.isRegular.upperZero_pos j).ne']

/-- The zeros are in the complement of the surface, in the domain of the level. -/
theorem mem_domain_of_field_eq_zero {p : M} (hp : D.field p = 0) : p ∈ K.domain :=
  ⟨⟨D.mem_interior_of_field_eq_zero hp, (K.adapted.isCrossingSide.of_zero p hp).2.2.2⟩, by
    rw [(K.isCutModel.apply_zero p hp).2]
    linarith [K.isCutModel.delta_mem.2]⟩

/-- Along a curve in the complement starting above the width the radius is constant. -/
theorem radius_eq_of_curve {c : ℝ → M} {s : Set ℝ} (hs : s.OrdConnected)
    (hc : IsMIntegralCurveOn c D.field s) (hU : ∀ r ∈ s, c r ∈ (𝓡∂ 3).interior M \ S.carrier)
    {r r' : ℝ} (hr : r ∈ s) (hr' : r' ∈ s) : K.radius (c r) = K.radius (c r') := by
  rcases le_total r r' with h | h
  · exact K.isCutModel.apply_eq c r r' h (hc.mono (hs.out hr hr'))
      fun v hv => hU v (hs.out hr hr' hv)
  · exact (K.isCutModel.apply_eq c r' r h (hc.mono (hs.out hr' hr))
      fun v hv => hU v (hs.out hr' hr hv)).symm

/-- A point reached from the surface is reached from the level zero of the diagram. -/
theorem exists_level_of_crossing (ha : D.IsAdaptedTo C S) {x y : M}
    (hx : x ∈ (𝓡∂ 3).interior M) {t : ℝ}
    (hy : y ∈ S.carrier) (h : CurveReaches D.field x t y) :
    ∃ p τ, CurveReaches D.field (D.inclusion p) τ x := by
  obtain ⟨q, hq, t', hq'⟩ := ha.exists_start_mem_closure hy
  have hq0 := BalancedDiagram.height_eq_zero_of_mem_closure hq
  have hr := hq'.trans D.isGradientLike.1 h.symm
  obtain ⟨p, rfl⟩ := D.range_inclusion.superset
    ⟨(BalancedDiagram.mem_interior_iff_of_reaches hr (by rw [hq0, abs_zero]; exact one_pos)
      (D.abs_height_lt_one_of_interior hx)).2 hx, hq0⟩
  exact ⟨p, _, hr⟩

/-- **A point at level zero above the width is on a piece longer than the width.** -/
theorem exists_piece_of_level_eq_zero {x : M} (hx : x ∈ (𝓡∂ 3).interior M \ S.carrier)
    (hR : K.width < K.radius x) (hH : K.level x = 0) :
    ∃ z t, D.IsOnPiece C S z t x ∧ K.width < K.rho z := by
  have hgl := D.isGradientLike
  have hne : D.field x ≠ 0 := fun h0 => K.level_ne_zero_of_field_eq_zero h0 hH
  have hdom : ∀ {c : ℝ → M} {s : Set ℝ}, s.OrdConnected → IsMIntegralCurveOn c D.field s →
      (∀ r ∈ s, c r ∈ (𝓡∂ 3).interior M \ S.carrier) → (0 : ℝ) ∈ s → c 0 = x →
      ∀ r ∈ s, c r ∈ K.domain := fun {c s} hs hc hU h0 hc0 r hr => ⟨hU r hr, by
    rw [← K.radius_eq_of_curve hs hc hU h0 hr, hc0]
    linarith [K.isCutModel.delta_mem.1]⟩
  suffices h : ∃ p t, CurveReaches D.field (D.inclusion p) t x by
    obtain ⟨p, t, ht⟩ := h
    obtain ⟨z, -, hz⟩ := K.adapted.exists_piece ht hx
    refine ⟨z, t, hz, lt_of_not_ge fun hle => ?_⟩
    rw [K.isCutModel.eq_end z t x hz (by linarith [K.isCutModel.delta_mem.2])] at hR
    linarith
  have hlevel : ∀ {c : ℝ → M} {s : Set ℝ}, s.OrdConnected → IsMIntegralCurveOn c D.field s →
      (∀ r ∈ s, c r ∈ (𝓡∂ 3).interior M \ S.carrier) → (0 : ℝ) ∈ s → c 0 = x →
      ∀ r ∈ s, D.height (c r) = 0 → ∃ p t, CurveReaches D.field (D.inclusion p) t x :=
    fun {c s} hs hc hU h0 hc0 r hr hz => by
      obtain ⟨p, hp⟩ := D.range_inclusion.superset ⟨(hU r hr).1, hz⟩
      exact ⟨p, -r, hp ▸ hc0 ▸ by simpa using CurveReaches.of_curve hc hs hr h0⟩
  rcases lt_trichotomy (D.height x) 0 with hlt | hh | hgt
  · rcases D.exists_forward S hx with ⟨c, p, hc, hc0, hcU, hp, hlim⟩ |
      ⟨c, τ, hτ, hc, hc0, hcU, hexit⟩
    · have hcU' : ∀ r ∈ Ici (0 : ℝ), c r ∈ (𝓡∂ 3).interior M \ S.carrier := fun r hr => hcU r hr
      have hd := hdom ordConnected_Ici hc hcU' self_mem_Ici hc0
      have hp0 : 0 ≤ K.level p :=
        ge_of_tendsto ((K.isCutModel.continuousOn_height.continuousAt
          (K.isOpen_domain.mem_nhds (K.mem_domain_of_field_eq_zero hp))).tendsto.comp hlim) <| by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          have := K.isCutModel.height_lt c 0 r hr (hc.mono Icc_subset_Ici_self)
            (fun v hv => hd v hv.1) (hc0.symm ▸ hne)
          rw [hc0, hH] at this
          exact this.le
      have hup : 0 < D.height p := by
        rcases (hgl.2.2.2.1 p).1 hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
        exacts [absurd hp0 (K.isRegular.lowerZero_neg i).not_ge, (hgl.2.2.2.2.2.1 j).2]
      obtain ⟨r, hr0, hr⟩ := ((eventually_ge_atTop (0 : ℝ)).and
        (((hgl.2.1.continuous.tendsto p).comp hlim).eventually (eventually_gt_nhds hup))).exists
      obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hr0
        (hgl.2.1.continuous.comp_continuousOn (hc.continuousOn.mono Icc_subset_Ici_self))
        (show (0 : ℝ) ∈ Icc (D.height (c 0)) (D.height (c r)) from ⟨hc0 ▸ hlt.le, hr.le⟩)
      exact hlevel ordConnected_Ici hc hcU' self_mem_Ici hc0 v hv.1 hv0
    · rcases hexit with hS | h1
      · exact exists_level_of_crossing K.adapted hx.1 hS (hc0 ▸ CurveReaches.of_curve hc
          ordConnected_Icc (left_mem_Icc.2 hτ.le) (right_mem_Icc.2 hτ.le))
      obtain ⟨v, hv, hv0⟩ := intermediate_value_Ico hτ.le
        (hgl.2.1.continuous.comp_continuousOn hc.continuousOn)
        (show (0 : ℝ) ∈ Ico (D.height (c 0)) (D.height (c τ)) by
          rw [hc0, h1]; exact ⟨hlt.le, one_pos⟩)
      exact hlevel ordConnected_Ico (hc.mono Ico_subset_Icc_self) hcU (left_mem_Ico.2 hτ) hc0 v hv
        hv0
  · obtain ⟨p, hp⟩ := D.range_inclusion.superset ⟨hx.1, hh⟩
    obtain ⟨c, hc0, hc⟩ := D.exists_curve_through hx.1
    refine ⟨p, 0, c, fun r hr => ?_, hc0.trans hp.symm, hc0⟩
    rw [uIcc_self, mem_singleton_iff] at hr
    exact (hr ▸ hc.hasMFDerivAt).hasMFDerivWithinAt
  · rcases D.exists_backward S hx with ⟨c, p, hc, hc0, hcU, hp, hlim⟩ |
      ⟨c, τ, hτ, hc, hc0, hcU, hexit⟩
    · have hcU' : ∀ r ∈ Iic (0 : ℝ), c r ∈ (𝓡∂ 3).interior M \ S.carrier := fun r hr => hcU r hr
      have hd := hdom ordConnected_Iic hc hcU' self_mem_Iic hc0
      have hp0 : K.level p ≤ 0 :=
        le_of_tendsto ((K.isCutModel.continuousOn_height.continuousAt
          (K.isOpen_domain.mem_nhds (K.mem_domain_of_field_eq_zero hp))).tendsto.comp hlim) <| by
          filter_upwards [eventually_lt_atBot (0 : ℝ)] with r hr
          have := K.isCutModel.height_lt c r 0 hr (hc.mono Icc_subset_Iic_self)
            (fun v hv => hd v hv.2) fun h0 => hne (by
              rw [← hc0, apply_eq_of_field_eq_zero hgl.1 ordConnected_Iic hc hr.le self_mem_Iic h0]
              exact h0)
          rw [hc0, hH] at this
          exact this.le
      have hlow : D.height p < 0 := by
        rcases (hgl.2.2.2.1 p).1 hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
        exacts [(hgl.2.2.2.2.1 i).2, absurd hp0 (K.isRegular.upperZero_pos j).not_ge]
      obtain ⟨r, hr0, hr⟩ := ((eventually_le_atBot (0 : ℝ)).and
        (((hgl.2.1.continuous.tendsto p).comp hlim).eventually (eventually_lt_nhds hlow))).exists
      obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hr0
        (hgl.2.1.continuous.comp_continuousOn (hc.continuousOn.mono Icc_subset_Iic_self))
        (show (0 : ℝ) ∈ Icc (D.height (c r)) (D.height (c 0)) from ⟨hr.le, hc0 ▸ hgt.le⟩)
      exact hlevel ordConnected_Iic hc hcU' self_mem_Iic hc0 v hv.2 hv0
    · rcases hexit with hS | h1
      · exact exists_level_of_crossing K.adapted hx.1 hS (hc0 ▸ CurveReaches.of_curve hc
          ordConnected_Icc (right_mem_Icc.2 hτ.le) (left_mem_Icc.2 hτ.le))
      obtain ⟨v, hv, hv0⟩ := intermediate_value_Ioc hτ.le
        (hgl.2.1.continuous.comp_continuousOn hc.continuousOn)
        (show (0 : ℝ) ∈ Ioc (D.height (c τ)) (D.height (c 0)) by
          rw [hc0, h1]; exact ⟨by norm_num, hgt.le⟩)
      exact hlevel ordConnected_Ioc (hc.mono Ioc_subset_Icc_self) hcU (right_mem_Ioc.2 hτ) hc0 v hv
        hv0

/-- The middle point of a piece longer than the width, with its time. -/
theorem exists_middlePoint : ∃ (τ : C.Decomposed → ℝ) (m : C.Decomposed → M),
    ∀ z, K.width < K.rho z → D.IsOnPiece C S z (τ z) (m z) ∧ K.level (m z) = 0 := by
  classical
  have h : ∀ z, ∃ (t : ℝ) (x : M),
      K.width < K.rho z → D.IsOnPiece C S z t x ∧ K.level x = 0 := fun z => by
    by_cases hz : K.width < K.rho z
    · obtain ⟨t, x, hx⟩ := K.isCutModel.exists_apply_eq_zero z hz.le
      exact ⟨t, x, fun _ => hx⟩
    · exact ⟨0, D.inclusion (C.proj z), fun h => absurd h hz⟩
  choose τ m hm using h
  exact ⟨τ, m, hm⟩

variable {τ : C.Decomposed → ℝ} {m : C.Decomposed → M}
  (hm : ∀ z, K.width < K.rho z → D.IsOnPiece C S z (τ z) (m z) ∧ K.level (m z) = 0)

include hm

/-- The middle is smooth with its time. -/
theorem contMDiffAt_middle {z₀ : C.Decomposed} (hz₀ : K.width < K.rho z₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ τ z₀ ∧ ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ m z₀ := by
  obtain ⟨h₀, hH₀⟩ := hm z₀ hz₀
  obtain ⟨ζ, hζ, hζ₀, hev⟩ := K.adapted.exists_piece_section h₀
  set t₀ := τ z₀
  have hρev : ∀ᶠ z in 𝓝 z₀, K.width < K.rho z :=
    (isOpen_lt continuous_const K.isEndFunction.contMDiff.continuous).mem_nhds hz₀
  obtain ⟨P, hP, Q, hQ, hPQ⟩ :
      ∃ (P : C.Decomposed → Prop) (_ : ∀ᶠ z in 𝓝 z₀, P z) (Q : ℝ → Prop)
        (_ : ∀ᶠ t in 𝓝 t₀, Q t), ∀ {z}, P z → ∀ {t}, Q t →
          D.IsOnPiece C S z t (ζ (z, t)) ∧ ContinuousAt ζ (z, t) := by
    have h := hev.and (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
      (hζ.of_le (m := 1) (by simp))).mono fun a ha => ha.continuousAt)
    rw [nhds_prod_eq] at h
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h
    exact ⟨P, hP, Q, hQ, fun hz _ ht => hPQ hz ht⟩
  obtain ⟨ε, hε, hεQ⟩ := Metric.eventually_nhds_iff.1 hQ
  have hball : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), Q t := fun t ht => hεQ (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  -- the time is continuous
  have hcont : ContinuousAt τ z₀ := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    set e := min η ε / 2
    have he : 0 < e := half_pos (lt_min hη hε)
    have he' : e < η ∧ e < ε := ⟨by linarith [min_le_left η ε, he, show 2 * e = min η ε by ring],
      by linarith [min_le_right η ε, he, show 2 * e = min η ε by ring]⟩
    have hIoo : ∀ s, |s| ≤ e → t₀ + s ∈ Ioo (t₀ - ε) (t₀ + ε) := fun s hs => by
      constructor <;> linarith [(abs_le.1 hs).1, (abs_le.1 hs).2, he'.2]
    have key : ∀ s, |s| ≤ e → s ≠ 0 → ∀ᶠ z in 𝓝 z₀, D.IsOnPiece C S z (t₀ + s) (ζ (z, t₀ + s)) ∧
        (0 < s → 0 < K.level (ζ (z, t₀ + s))) ∧ (s < 0 → K.level (ζ (z, t₀ + s)) < 0) := by
      intro s hs hs0
      obtain ⟨hp, hζc⟩ := hPQ hP.self_of_nhds (hball _ (hIoo s hs))
      have hζs : Tendsto (fun z => ζ (z, t₀ + s)) (𝓝 z₀) (𝓝 (ζ (z₀, t₀ + s))) :=
        hζc.comp (f := fun z => (z, t₀ + s)) (continuous_id.prodMk continuous_const).continuousAt
      have hH : Tendsto (fun z => K.level (ζ (z, t₀ + s))) (𝓝 z₀)
          (𝓝 (K.level (ζ (z₀, t₀ + s)))) :=
        (K.isCutModel.continuousOn_height.continuousAt (K.isOpen_domain.mem_nhds
          ⟨hp.2.1, by linarith [K.width_lt_radius hp hz₀, K.isCutModel.delta_mem.1]⟩)).tendsto.comp
            hζs
      rcases lt_or_gt_of_ne hs0 with hneg | hpos
      · have := K.level_lt_level hp h₀ hz₀ (by linarith)
        rw [hH₀] at this
        filter_upwards [hP, hH.eventually (eventually_lt_nhds this)] with z hz hzH
        exact ⟨(hPQ hz (hball _ (hIoo s hs))).1, fun h => absurd h hneg.not_gt, fun _ => hzH⟩
      · have := K.level_lt_level h₀ hp hz₀ (by linarith)
        rw [hH₀] at this
        filter_upwards [hP, hH.eventually (eventually_gt_nhds this)] with z hz hzH
        exact ⟨(hPQ hz (hball _ (hIoo s hs))).1, fun _ => hzH, fun h => absurd h hpos.not_gt⟩
    filter_upwards [hρev, key e (abs_of_pos he).le he.ne',
      key (-e) (by rw [abs_neg, abs_of_pos he]) (neg_ne_zero.2 he.ne')] with z hz hup hdn
    obtain ⟨hzp, hzH⟩ := hm z hz
    have h1 : τ z < t₀ + e := by
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with heq | hlt
      · rw [hzp.1.eq D.isGradientLike.1 (heq ▸ hup.1.1), ← heq] at hzH
        linarith [hup.2.1 he]
      · linarith [K.level_lt_level hup.1 hzp hz hlt, hup.2.1 he]
    have h2 : t₀ + -e < τ z := by
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with heq | hlt
      · rw [hzp.1.eq D.isGradientLike.1 (heq.symm ▸ hdn.1.1), heq] at hzH
        linarith [hdn.2.2 (neg_neg_of_pos he)]
      · linarith [K.level_lt_level hzp hdn.1 hz hlt, hdn.2.2 (neg_neg_of_pos he)]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [he'.1]
  have hpair : Tendsto (fun z => (z, τ z)) (𝓝 z₀) (𝓝 (z₀, t₀)) :=
    tendsto_id.prodMk_nhds hcont
  have hmζ : m =ᶠ[𝓝 z₀] fun z => ζ (z, τ z) := by
    filter_upwards [hρev, hpair.eventually hev] with z hz hzev
    exact (hm z hz).1.1.eq D.isGradientLike.1 hzev.1
  -- the time is a root
  have hdomain : ζ (z₀, t₀) ∈ K.domain := hζ₀.symm ▸
    ⟨h₀.2.1, by linarith [K.width_lt_radius h₀ hz₀, K.isCutModel.delta_mem.1]⟩
  have hHd : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ K.level (ζ (z₀, t₀)) :=
    K.isRegular.contMDiffOn_height.contMDiffAt (K.isOpen_domain.mem_nhds hdomain)
  have hτ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ τ z₀ := by
    refine Manifold.contMDiffAt_root (F := fun t z => K.level (ζ (z, t)))
      (d := (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) K.level (m z₀) (D.field (m z₀)))) ?_ ?_
      (ne_of_gt (K.isRegular.mfderiv_height_pos (m z₀) h₀.2.1
        (hζ₀ ▸ hdomain).2 (BalancedDiagram.field_ne_zero_of_reaches
          (BalancedDiagram.field_ne_zero_of_height_eq_zero (D.inclusion_mem_level _).2) h₀.1)))
      hcont ?_
    · exact ContMDiffAt.comp (g := fun a : C.Decomposed × ℝ => K.level (ζ a))
        (f := fun a : ℝ × C.Decomposed => (a.2, a.1)) (t₀, z₀) (hHd.comp (z₀, t₀) hζ)
        (contMDiffAt_snd.prodMk contMDiffAt_fst)
    · have hlo : t₀ - ε / 2 ∈ Ioo (t₀ - ε) (t₀ + ε) := by constructor <;> linarith
      have hhi : t₀ + ε / 2 ∈ Ioo (t₀ - ε) (t₀ + ε) := by constructor <;> linarith
      obtain ⟨c, hc, -, -, hon⟩ :=
        (hPQ hP.self_of_nhds (hball _ hlo)).1.exists_curve (hPQ hP.self_of_nhds (hball _ hhi)).1
      rw [uIcc_of_le (by linarith)] at hc hon
      have hI : Icc (t₀ - ε / 2) (t₀ + ε / 2) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
      have hsame : ∀ t ∈ Icc (t₀ - ε / 2) (t₀ + ε / 2), ζ (z₀, t) = c t := fun t ht =>
        (hPQ hP.self_of_nhds (hball t ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1.1.eq
          D.isGradientLike.1 (hon t ht).1
      have hc₀ : c t₀ = m z₀ := (hsame t₀ (mem_of_mem_nhds hI)).symm.trans hζ₀
      have hd := Manifold.hasDerivAt_comp_of_hasMFDerivAt
        ((hc₀.symm ▸ hζ₀ ▸ hHd : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ K.level (c t₀)).mdifferentiableAt
          (by simp)) (hc.isMIntegralCurveAt hI).hasMFDerivAt
      rw [← hc₀]
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hI] with t ht using congrArg K.level (hsame t ht)
    · filter_upwards [hρev, hmζ] with z hz he
      show K.level (ζ (z, τ z)) = 0
      rw [← he]
      exact (hm z hz).2
  exact ⟨hτ, (hζ.comp z₀ (contMDiffAt_id.prodMk hτ)).congr_of_eventuallyEq hmζ⟩

/-- The pushed middle with the field is a positive frame. -/
theorem isPositiveFrame_middle {f : C.Decomposed → C.Decomposed}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) {z₀ : C.Decomposed} (hz₀ : K.width < K.rho (f z₀))
    (hpos : IsPositiveFrame o (D.inclusion (C.proj (f z₀))) ![D.field (D.inclusion (C.proj (f z₀))),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun w => D.inclusion (C.proj (f w))) z₀ (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun w => D.inclusion (C.proj (f w))) z₀ Complex.I]) :
    IsPositiveFrame o (m (f z₀)) ![D.field (m (f z₀)),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (m ∘ f) z₀ (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (m ∘ f) z₀ Complex.I] := by
  obtain ⟨hτ, hms⟩ := K.contMDiffAt_middle hm hz₀
  obtain ⟨h₀, -⟩ := hm _ hz₀
  have hgl := D.isGradientLike
  set w₀ := f z₀
  obtain ⟨s, hs0, hs1⟩ := exists_between (D.abs_height_lt_one_of_interior h₀.2.1.1)
  obtain ⟨v, Θ, hΘ, hvw, -⟩ := hgl.exists_heightFlow D.tori_eq_empty
    ((abs_nonneg _).trans hs0.le) hs1 fun q => hgl.abs_lt_one_of_zero
  set q : C.Decomposed → M := fun z => D.inclusion (C.proj (f z))
  have hq0 : ∀ z, |D.height (q z)| ≤ s := fun z => by
    rw [(D.inclusion_mem_level _).2, abs_zero]
    exact (abs_nonneg _).trans hs0.le
  have hqs : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ q :=
    D.contMDiff.comp (C.contMDiff_proj_real.comp hf)
  set T : C.Decomposed → ℝ := τ ∘ f
  have hT : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) T z₀ :=
    (hτ.comp z₀ (hf z₀)).mdifferentiableAt (by simp)
  have hjΘ : m ∘ f =ᶠ[𝓝 z₀] fun z => Θ (T z) (q z) := by
    have hmc : ContinuousAt (m ∘ f) z₀ := hms.continuousAt.comp (hf z₀).continuousAt
    filter_upwards [(hf z₀).continuousAt.eventually
      ((isOpen_lt continuous_const K.isEndFunction.contMDiff.continuous).mem_nhds hz₀),
      hmc.eventually ((hgl.2.1.continuous.abs.tendsto _).eventually (eventually_lt_nhds hs0))]
      with z hz hzs
    exact (BalancedDiagram.flow_eq_of_reaches hΘ hvw (hq0 z) hzs.le (hm _ hz).1.1).symm
  have hqi : q z₀ ∈ (𝓡∂ 3).interior M := (D.inclusion_mem_level _).1
  have hx : Θ (T z₀) (q z₀) = m w₀ := hjΘ.self_of_nhds.symm
  have hΘd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) (fun p : ℝ × M => Θ p.1 p.2)
      (T z₀, q z₀) := (hΘ.contMDiffAt_flow hqi).mdifferentiableAt (by simp)
  have hd : ∀ u : ℂ, (show E3 from mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (m ∘ f) z₀ u) =
      (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) T z₀ u) • (show E3 from v (Θ (T z₀) (q z₀))) +
        (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (T z₀)) (q z₀)
          (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z₀ u)) := fun u => by
    rw [hjΘ.mfderiv_eq]
    have h1 := mfderiv_comp_apply (f := fun z => (T z, q z)) z₀ hΘd
      (hT.prodMk (hqs.mdifferentiableAt (by simp))) u
    rw [hT.mfderiv_prod (hqs.mdifferentiableAt (by simp))] at h1
    refine h1.trans ((mfderiv_prod_eq_add_apply hΘd).trans ?_)
    refine congrArg₂ (· + ·) ?_ rfl
    rw [(hΘ.isMIntegralCurve (q z₀) (T z₀)).mfderiv]
    rfl
  have hflow : IsPositiveFrame o (Θ (T z₀) (q z₀)) ![v (Θ (T z₀) (q z₀)),
      (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (T z₀)) (q z₀)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z₀ (1 : ℂ))),
      (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (T z₀)) (q z₀)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z₀ Complex.I))] := by
    refine (isPositiveFrame_congr rfl fun i => ?_).1
      (hΘ.isPositiveFrame_mfderiv_time hqi hpos (T z₀))
    fin_cases i
    · refine Eq.trans ?_ (hΘ.mfderiv_time_field hqi (T z₀))
      exact congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (T z₀)) (q z₀)) (hvw _ (hq0 z₀)).symm
    all_goals rfl
  have hxs : |D.height (Θ (T z₀) (q z₀))| ≤ s := hx.symm ▸ hs0.le
  have hshear := spaceDet_add_multiples (v (Θ (T z₀) (q z₀)))
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (T z₀)) (q z₀) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z₀ (1 : ℂ)))
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Θ (T z₀)) (q z₀) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q z₀ Complex.I))
    (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) T z₀ (1 : ℂ))
    (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) T z₀ Complex.I)
  rw [isPositiveFrame_iff_det] at hflow
  have hflow' : IsPositiveFrame o (Θ (T z₀) (q z₀)) ![v (Θ (T z₀) (q z₀)),
      (show E3 from mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (m ∘ f) z₀ (1 : ℂ)),
      (show E3 from mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (m ∘ f) z₀ Complex.I)] := by
    rw [isPositiveFrame_iff_det, hd, hd]
    refine hflow.trans_eq (congrArg _ ?_)
    exact hshear.symm
  refine (isPositiveFrame_congr hx fun i => ?_).1 hflow'
  fin_cases i
  · exact (congrArg (fun y => (show E3 from v y)) hx).trans (hvw _ (hx ▸ hxs))
  all_goals rfl

omit hm

/-- **The middle level is the decomposed surface.**  The middle points of the pieces, after the
push off the ends, embed the decomposed surface onto the middle level of the model, with the
field as positive normal. -/
theorem exists_middle : ∃ j : C.Decomposed → M,
    ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ j ∧ Topology.IsEmbedding j ∧
      range j = {x | x ∈ (𝓡∂ 3).interior M \ S.carrier ∧ K.width < K.radius x ∧ K.level x = 0} ∧
      (∀ z, IsPositiveFrame o (j z) ![D.field (j z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j z Complex.I]) ∧
      ∀ z, ∃ z' t, D.IsOnPiece C S z' t (j z) ∧ (1 / 2 ≤ K.rho z → z' = z) ∧
        (1 / 2 ≤ K.rho z' → z' = z) := by
  classical
  obtain ⟨τ, m, hm⟩ := K.exists_middlePoint
  obtain ⟨f, hfs, hfo, hfr, hfid, -, hfpos⟩ := K.isEndFunction.exists_push
    (δ := K.width) ⟨K.isCutModel.delta_mem.1, by linarith [K.isCutModel.delta_mem.2]⟩
  have hfρ : ∀ z, K.width < K.rho (f z) := fun z => hfr.subset (mem_range_self z)
  set j := m ∘ f
  have hjs : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ j := fun z =>
    (K.contMDiffAt_middle hm (hfρ z)).2.comp z (hfs z)
  have hrange : range j =
      {x | x ∈ (𝓡∂ 3).interior M \ S.carrier ∧ K.width < K.radius x ∧ K.level x = 0} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨h, hH⟩ := hm _ (hfρ z)
      exact ⟨h.2.1, K.width_lt_radius h (hfρ z), hH⟩
    · rintro x ⟨hx, hR, hH⟩
      obtain ⟨w, t, hw, hwρ⟩ := K.exists_piece_of_level_eq_zero hx hR hH
      obtain ⟨z, rfl⟩ := hfr.superset (show w ∈ {z | K.width < K.rho z} from hwρ)
      refine ⟨z, ?_⟩
      obtain ⟨h, hH'⟩ := hm _ hwρ
      rcases lt_trichotomy (τ (f z)) t with hlt | he | hlt
      · linarith [K.level_lt_level h hw hwρ hlt]
      · exact h.1.eq D.isGradientLike.1 (he ▸ hw.1)
      · linarith [K.level_lt_level hw h hwρ hlt]
  -- the piece undoes the middle
  have hback : ∃ g : range j → C.Decomposed, Continuous g ∧ g ∘ rangeFactorization j = f := by
    have hpc : ∀ x : range j, ∃ w t, D.IsOnPiece C S w t x.1 := fun ⟨x, z, hz⟩ =>
      ⟨f z, τ (f z), (show m (f z) = x from hz) ▸ (hm _ (hfρ z)).1⟩
    choose g t hg using hpc
    refine ⟨g, continuous_iff_continuousAt.2 fun x => ?_, funext fun z =>
      (K.adapted.piece_unique (hg _) (hm _ (hfρ z)).1).1⟩
    obtain ⟨π, τ', hπ, -, -, -, hev⟩ := K.adapted.exists_local_piece (hg x)
    refine (hπ.continuousAt.comp continuous_subtype_val.continuousAt).congr ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with y hy
    exact (K.adapted.piece_unique hy (hg y)).1
  obtain ⟨g, hgc, hgj⟩ := hback
  have hje : Topology.IsEmbedding j := Topology.IsEmbedding.subtypeVal.comp
    (Topology.IsEmbedding.of_comp (hjs.continuous.rangeFactorization) hgc
      (hgj ▸ hfo.isEmbedding))
  refine ⟨j, hjs, hje, hrange, fun z => K.isPositiveFrame_middle hm hfs (hfρ z) (hfpos z),
    fun z => ⟨f z, τ (f z), (hm _ (hfρ z)).1, hfid z, fun h => ?_⟩⟩
  exact hfo.injective (hfid _ h)

end CutData

end FarFloer.Sutured

end
