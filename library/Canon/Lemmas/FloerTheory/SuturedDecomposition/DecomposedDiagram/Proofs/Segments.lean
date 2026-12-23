/-
The segments of the pieces near the ends.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.ExitTime
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.ModelEnds
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.EndFunctionRho

/-!
# Segments

The trajectory of a piece near an end leaves the complement of the surface in both directions, at
times that depend continuously on the point of the decomposed surface.  Above the middle it does so
on the surface exactly for the first copy over the region, below it for the second.

## Main definitions and results

* `FarFloer.Sutured.IsSegment`: the two exits of a piece.
* `FarFloer.Sutured.CutData.exists_segment`: they exist near the ends.
* `FarFloer.Sutured.tendsto_segment`: continuity.
* `FarFloer.Sutured.exists_extreme_of_boundary`: the extremes of a trajectory in the boundary.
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

/-- **In the boundary a trajectory reaches both extreme heights.** -/
theorem exists_extreme_of_boundary (D : BalancedDiagram γ) {q : M}
    (hq : q ∈ (𝓡∂ 3).boundary M) (hq1 : |D.height q| < 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ t y, CurveReaches D.field q t y ∧ D.height y = σ := by
  have hgl := D.isGradientLike
  set U : Set M := {p | |D.height p| < 1}
  have hU : IsOpen U := isOpen_lt hgl.2.1.continuous.abs continuous_const
  have hstep : ∀ y ∈ U, ∃ ε > 0, (∃ z, CurveReaches D.field y ε z) ∧
      ∃ z, CurveReaches D.field y (-ε) z := by
    intro y hy
    obtain ⟨s, hs0, hs1⟩ := exists_between (show |D.height y| < 1 from hy)
    obtain ⟨v, Θ, hΘ, hvw, -⟩ := hgl.exists_heightFlow D.tori_eq_empty
      ((abs_nonneg _).trans hs0.le) hs1 fun p => hgl.abs_lt_one_of_zero
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), |D.height (Θ r y)| < s :=
      ((hgl.2.1.continuous.comp (hΘ.continuous_orbit y)).abs.tendsto 0).eventually
        (eventually_lt_nhds (by rwa [comp_apply, hΘ.map_zero]))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hle : ∀ {r}, |r| < η → |D.height (Θ r y)| ≤ s := fun hr =>
      (hball (by rwa [dist_zero_right, Real.norm_eq_abs])).le
    refine ⟨η / 2, half_pos hη,
      ⟨_, curveReaches_flow (t := η / 2) hΘ hvw hs0.le
        (hle (by rw [abs_of_pos (half_pos hη)]; linarith))⟩,
      _, curveReaches_flow (t := -(η / 2)) hΘ hvw hs0.le
        (hle (by rw [abs_neg, abs_of_pos (half_pos hη)]; linarith))⟩
  have hne := D.field_ne_zero_of_mem_boundary hq
  have hnot : q ∉ (𝓡∂ 3).interior M := fun h =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 h hq
  have hend : ∀ {l : Filter ℝ} [l.NeBot] {c : ℝ → M} {p : M}, D.field p = 0 → Tendsto c l (𝓝 p) →
      (∀ᶠ r in l, ∃ t, CurveReaches D.field q t (c r) ∧ c r ∈ U) → False := by
    intro l _ c p hp hlim hev
    obtain ⟨r, ⟨t, hrt, hrU⟩, hri⟩ := (hev.and (hlim.eventually
      (((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds
        (D.mem_interior_of_field_eq_zero hp)))).exists
    exact hnot ((mem_interior_iff_of_reaches hrt hq1 hrU).2 hri)
  have hb : ∀ p, D.height p ∈ Icc (-1 : ℝ) 1 := hgl.2.2.2.2.2.2.1.1
  have hext : ∀ {p}, p ∉ U → D.height p = 1 ∨ D.height p = -1 := fun {p} hp =>
    (abs_eq zero_le_one).1 (le_antisymm (abs_le.2 (hb p)) (not_lt.1 hp))
  rcases hσ with rfl | rfl
  · obtain ⟨c, hc, hc0, hcU⟩ | ⟨c, τ, hτ, hc, hc0, -, hout⟩ :=
      exists_endless_or_exit hgl.1 hU (fun y hy => (hstep y hy).imp fun ε hε => ⟨hε.1, hε.2.1⟩) hq1
    · obtain ⟨p, hp, -, hlim⟩ := hgl.exists_tendsto_atTop D.tori_eq_empty hc (hc0 ▸ hne)
      refine (hend hp hlim ?_).elim
      filter_upwards [eventually_ge_atTop 0] with r hr
      have := CurveReaches.of_curve hc ordConnected_Ici self_mem_Ici (mem_Ici.2 hr)
      rw [hc0, sub_zero] at this
      exact ⟨r, this, hcU r hr⟩
    · have hrτ : CurveReaches D.field q τ (c τ) :=
        ⟨c, by rwa [uIcc_of_le hτ.le], hc0, rfl⟩
      refine ⟨τ, c τ, hrτ, (hext hout).resolve_right fun h => ?_⟩
      linarith [height_lt_of_reaches hτ hne hrτ, (hb q).1]
  · have hneg : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        fun q => (⟨q, -D.field q⟩ : TangentBundle (𝓡∂ 3) M) := by
      simpa using hgl.1.const_smul_section (a := (-1 : ℝ))
    obtain ⟨c, hc, hc0, hcU⟩ | ⟨c, τ, hτ, hc, hc0, -, hout⟩ :=
      exists_endless_or_exit hneg hU (fun y hy => (hstep y hy).imp fun ε hε =>
        ⟨hε.1, hε.2.2.imp fun z hz => by simpa using hz.neg⟩) hq1
    · have hc' : IsMIntegralCurveOn (c ∘ fun r => r * (-1)) D.field (Iic 0) := by
        have h1 : IsMIntegralCurveOn (c ∘ fun r => r * (-1)) D.field {r | r * (-1) ∈ Ici 0} := by
          simpa [Pi.smul_def, Pi.neg_def] using hc.comp_mul (-1)
        exact h1.mono fun r (hr : r ≤ 0) => show 0 ≤ r * (-1) by linarith
      have h00 : (c ∘ fun r => r * (-1)) 0 = q := by simp [hc0]
      obtain ⟨p, hp, -, hlim⟩ := hgl.exists_tendsto_atBot D.tori_eq_empty hc' (h00.symm ▸ hne)
      refine (hend hp hlim ?_).elim
      filter_upwards [eventually_le_atBot 0] with r hr
      have := CurveReaches.of_curve hc' ordConnected_Iic self_mem_Iic (mem_Iic.2 hr)
      rw [h00, sub_zero] at this
      exact ⟨r, this, hcU _ (by linarith)⟩
    · have hrτ : CurveReaches D.field q (-τ) (c τ) := by
        have h1 : CurveReaches (fun p => -D.field p) q τ (c τ) :=
          ⟨c, by rwa [uIcc_of_le hτ.le], hc0, rfl⟩
        simpa using h1.neg
      refine ⟨-τ, c τ, hrτ, (hext hout).resolve_left fun h => ?_⟩
      linarith [height_lt_of_reaches (show 0 < -(-τ) by linarith)
        (field_ne_zero_of_reaches hne hrτ) hrτ.symm, (hb q).2]

/-- The trajectory of the piece of `z` has its two exits at the times `σ` and `τ`, at `y₀` and
`y₁`. -/
structure IsSegment (D : BalancedDiagram γ) (C : SurfaceCut D.Surface) (S : DecomposingSurface γ)
    (z : C.Decomposed) (σ τ : ℝ) (y₀ y₁ : M) : Prop where
  /-- The piece has a point. -/
  exists_point : ∃ t x, D.IsOnPiece C S z t x
  /-- Each point of the piece has these exits. -/
  exit : ∀ t x, D.IsOnPiece C S z t x →
    IsExit D S (-1) x (σ - t) y₀ ∧ IsExit D S 1 x (τ - t) y₁

namespace IsSegment

variable {z : C.Decomposed} {σ τ : ℝ} {y₀ y₁ : M} (h : IsSegment D C S z σ τ y₀ y₁)

include h

theorem mem_Ioo {t : ℝ} {x : M} (hx : D.IsOnPiece C S z t x) : t ∈ Ioo σ τ := by
  constructor
  · linarith [(h.exit t x hx).1.mul_pos]
  · linarith [(h.exit t x hx).2.mul_pos]

theorem lt : σ < τ := by
  obtain ⟨t, x, hx⟩ := h.exists_point
  exact (h.mem_Ioo hx).1.trans (h.mem_Ioo hx).2

theorem reaches_lower : CurveReaches D.field (D.inclusion (C.proj z)) σ y₀ := by
  obtain ⟨t, x, hx⟩ := h.exists_point
  simpa using hx.1.trans D.isGradientLike.1 (h.exit t x hx).1.reaches

theorem reaches_upper : CurveReaches D.field (D.inclusion (C.proj z)) τ y₁ := by
  obtain ⟨t, x, hx⟩ := h.exists_point
  simpa using hx.1.trans D.isGradientLike.1 (h.exit t x hx).2.reaches

theorem lower_out : y₀ ∈ S.carrier ∨ D.height y₀ = -1 := by
  obtain ⟨t, x, hx⟩ := h.exists_point
  exact (h.exit t x hx).1.out

theorem upper_out : y₁ ∈ S.carrier ∨ D.height y₁ = 1 := by
  obtain ⟨t, x, hx⟩ := h.exists_point
  exact (h.exit t x hx).2.out

/-- The points between the exits are on the piece. -/
theorem isOnPiece {r : ℝ} (hr : r ∈ Ioo σ τ) {p : M}
    (hp : CurveReaches D.field (D.inclusion (C.proj z)) r p) : D.IsOnPiece C S z r p := by
  have hw := D.isGradientLike.1
  obtain ⟨t, x, hx⟩ := h.exists_point
  have hxp : CurveReaches D.field x (r - t) p := by
    have := hx.1.symm.trans hw hp
    rwa [neg_add_eq_sub] at this
  obtain ⟨hl, hu⟩ := h.exit t x hx
  have hU : ∀ u ∈ uIcc 0 (r - t), ∀ q, CurveReaches D.field x u q →
      q ∈ (𝓡∂ 3).interior M \ S.carrier := fun u hu' q hq => by
    rcases mem_uIcc.1 hu' with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hu.inside u (mem_uIcc.2 (Or.inl ⟨h0, by linarith [hr.2]⟩))
        (fun he => by linarith [hr.2]) q hq
    · exact hl.inside u (mem_uIcc.2 (Or.inr ⟨by linarith [hr.1], h1⟩))
        (fun he => by linarith [hr.1]) q hq
  obtain ⟨c, hc, hc0, hcp⟩ := hxp
  have := IsOnPiece.of_curve ordConnected_uIcc hc (fun u hu => hU u hu _
    ⟨c, hc.mono (uIcc_subset_uIcc_left hu), hc0, rfl⟩) left_mem_uIcc right_mem_uIcc
    (show D.IsOnPiece C S z t (c 0) by rwa [hc0])
  simpa [hcp] using this

theorem unique {σ' τ' : ℝ} {y₀' y₁' : M} (h' : IsSegment D C S z σ' τ' y₀' y₁') :
    σ = σ' ∧ τ = τ' ∧ y₀ = y₀' ∧ y₁ = y₁' := by
  obtain ⟨t, x, hx⟩ := h.exists_point
  obtain ⟨hl, hu⟩ := h.exit t x hx
  obtain ⟨hl', hu'⟩ := h'.exit t x hx
  obtain ⟨h1, h2⟩ := hl.unique (Or.inr rfl) hl'
  obtain ⟨h3, h4⟩ := hu.unique (Or.inl rfl) hu'
  exact ⟨by linarith, by linarith, h2, h4⟩

theorem height_lt : D.height y₀ < D.height y₁ :=
  height_lt_of_reaches_of_lt (field_ne_zero_of_height_eq_zero (D.inclusion_mem_level _).2) h.lt
    h.reaches_lower h.reaches_upper

/-- The upper exit is on the surface exactly for the first copy over the region. -/
theorem upper_mem_iff (ha : D.IsAdaptedTo C S) : y₁ ∈ S.carrier ↔ z ∉ range C.liftB := by
  obtain ⟨t, x, hx⟩ := h.exists_point
  have ht := h.mem_Ioo hx
  constructor
  · intro hy hB
    linarith [(hx.2.2 τ y₁ hy h.reaches_upper).2 hB, ht.2]
  · intro hB
    obtain ⟨hA, hreg⟩ := C.mem_range_liftA_of_notMem_range_liftB hB
    obtain ⟨T, y, hy, hT⟩ := ha.exists_crossing_of_mem_region hreg
    have htT := (hx.2.2 T y hy hT).1 hA
    rcases lt_trichotomy T τ with hlt | heq | hgt
    · exact absurd hy (h.isOnPiece ⟨ht.1.trans htT, hlt⟩ hT).2.1.2
    · subst heq
      exact hT.eq D.isGradientLike.1 h.reaches_upper ▸ hy
    · refine h.upper_out.resolve_right fun h1 => ?_
      linarith [height_lt_of_reaches_of_lt (field_ne_zero_of_height_eq_zero
        (D.inclusion_mem_level _).2) hgt h.reaches_upper hT,
        (D.isGradientLike.2.2.2.2.2.2.1.1 y).2]

/-- The lower exit is on the surface exactly for the second copy over the region. -/
theorem lower_mem_iff (ha : D.IsAdaptedTo C S) : y₀ ∈ S.carrier ↔ z ∉ range C.liftA := by
  obtain ⟨t, x, hx⟩ := h.exists_point
  have ht := h.mem_Ioo hx
  constructor
  · intro hy hA
    linarith [(hx.2.2 σ y₀ hy h.reaches_lower).1 hA, ht.1]
  · intro hA
    obtain ⟨hB, hreg⟩ := C.mem_range_liftB_of_notMem_range_liftA hA
    obtain ⟨T, y, hy, hT⟩ := ha.exists_crossing_of_mem_region hreg
    have htT := (hx.2.2 T y hy hT).2 hB
    rcases lt_trichotomy σ T with hlt | heq | hgt
    · exact absurd hy (h.isOnPiece ⟨hlt, htT.trans ht.2⟩ hT).2.1.2
    · exact (heq ▸ h.reaches_lower).eq D.isGradientLike.1 hT ▸ hy
    · refine h.lower_out.resolve_right fun h1 => ?_
      linarith [height_lt_of_reaches_of_lt (field_ne_zero_of_height_eq_zero
        (D.inclusion_mem_level _).2) hgt hT h.reaches_lower,
        (D.isGradientLike.2.2.2.2.2.2.1.1 y).1]

end IsSegment

/-- An exit of a point of a piece is that of the points of the piece beyond it in that
direction. -/
theorem IsExit.shift_piece {σ u t t' : ℝ} {x x' y : M} {z : C.Decomposed}
    (h : IsExit D S σ x u y) (hσ : σ = 1 ∨ σ = -1) (hx : D.IsOnPiece C S z t x)
    (hx' : D.IsOnPiece C S z t' x') (hle : 0 ≤ σ * (t' - t)) :
    IsExit D S σ x' (u - (t' - t)) y := by
  have hw := D.isGradientLike.1
  have hreach : CurveReaches D.field x (t' - t) x' := by
    have := hx.1.symm.trans hw hx'.1
    rwa [neg_add_eq_sub] at this
  have hlt : σ * (t' - t) < σ * u := by
    by_contra hcon
    obtain ⟨c, hc, hct, -, hcP⟩ := hx.exists_curve hx'
    obtain ⟨h1, h2⟩ : 0 ≤ σ * u ∧ σ * u ≤ σ * (t' - t) := ⟨h.mul_pos.le, not_lt.1 hcon⟩
    have hmem : t + u ∈ uIcc t t' := by
      rcases hσ with rfl | rfl
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
    have hy := CurveReaches.of_curve hc ordConnected_uIcc left_mem_uIcc hmem
    rw [hct, add_sub_cancel_left] at hy
    exact h.notMem hσ (h.reaches.eq hw hy ▸ (hcP _ hmem).2.1)
  exact h.shift hσ ((mem_uIcc_zero_iff hσ h.mul_pos.le).2 ⟨hle, hlt.le⟩)
    (fun he => by rw [he] at hlt; exact lt_irrefl _ hlt) hreach

/-- **The exits depend continuously on the piece.** -/
theorem tendsto_segment (ha : D.IsAdaptedTo C S) {ι : Type*} {l : Filter ι}
    {zs : ι → C.Decomposed} {σs τs : ι → ℝ} {y₀s y₁s : ι → M} {z : C.Decomposed} {σ τ : ℝ}
    {y₀ y₁ : M} (hs : ∀ᶠ i in l, IsSegment D C S (zs i) (σs i) (τs i) (y₀s i) (y₁s i))
    (hz : Tendsto zs l (𝓝 z)) (h : IsSegment D C S z σ τ y₀ y₁) :
    (Tendsto σs l (𝓝 σ) ∧ Tendsto y₀s l (𝓝 y₀)) ∧
      (Tendsto τs l (𝓝 τ) ∧ Tendsto y₁s l (𝓝 y₁)) := by
  obtain ⟨t, x, hx⟩ := h.exists_point
  obtain ⟨ζ, hζc, hζx, hζ⟩ := ha.exists_piece_section hx
  have hl : Tendsto (fun i => (zs i, t)) l (𝓝 (z, t)) := hz.prodMk_nhds tendsto_const_nhds
  have hlim : Tendsto (fun i => ζ (zs i, t)) l (𝓝 x) := hζx ▸ hζc.continuousAt.tendsto.comp hl
  have hev : ∀ᶠ i in l, IsExit D S (-1) (ζ (zs i, t)) (σs i - t) (y₀s i) ∧
      IsExit D S 1 (ζ (zs i, t)) (τs i - t) (y₁s i) := by
    filter_upwards [hs, hl.eventually hζ] with i hi hpi
    exact hi.exit t _ hpi
  obtain ⟨h1, h2⟩ := tendsto_exit ha (Or.inr rfl) (hev.mono fun i hi => hi.1) hlim (h.exit t x hx).1
  obtain ⟨h3, h4⟩ := tendsto_exit ha (Or.inl rfl) (hev.mono fun i hi => hi.2) hlim (h.exit t x hx).2
  exact ⟨⟨by simpa using h1.add_const t, h2⟩, by simpa using h3.add_const t, h4⟩

/-- **Between the points of a connected set on and off the second piece there is a first
edge.** -/
theorem exists_edgeA_of_isPreconnected (ha : D.IsAdaptedTo C S) {P : Set C.Decomposed}
    (hP : IsPreconnected P) {z z' : C.Decomposed} (hz : z ∈ P) (hzB : z ∉ range C.liftB)
    (hz' : z' ∈ P) (hz'B : z' ∈ range C.liftB) : ∃ w ∈ P, C.proj w ∈ C.edgeA := by
  by_contra hcon
  push Not at hcon
  have hcov : ∀ w ∈ P, w ∉ range C.liftB → w ∈ D.firstSheet C := fun w hw hwB => by
    obtain ⟨⟨x, rfl⟩, hreg⟩ := C.mem_range_liftA_of_notMem_range_liftB hwB
    refine ⟨x, ?_, rfl⟩
    by_contra hi
    rcases ha.frontier_eq.subset ⟨subset_closure hreg, by simpa using hi⟩ with h | h
    · exact hcon _ hw h
    · exact x.2 (by simpa using h)
  obtain ⟨w, -, hw1, hw2⟩ := hP (D.firstSheet C) (range C.liftB)
    (IsAdaptedTo.isOpen_sheets (D := D) (C := C)).1 C.gluing.isOpenEmbedding_inr.isOpen_range
    (fun w hw => (em (w ∈ range C.liftB)).elim Or.inr fun h => Or.inl (hcov w hw h))
    ⟨z, hz, hcov z hz hzB⟩ ⟨z', hz', hz'B⟩
  obtain ⟨x, hx, rfl⟩ := hw1
  obtain ⟨y, hy⟩ := hw2
  exact (C.liftA_eq_liftB_iff.1 hy.symm).2 (interior_subset hx)

/-- **Between the points of a connected set on and off the first piece there is a second
edge.** -/
theorem exists_edgeB_of_isPreconnected (ha : D.IsAdaptedTo C S) {P : Set C.Decomposed}
    (hP : IsPreconnected P) {z z' : C.Decomposed} (hz : z ∈ P) (hzA : z ∉ range C.liftA)
    (hz' : z' ∈ P) (hz'A : z' ∈ range C.liftA) : ∃ w ∈ P, C.proj w ∈ C.edgeB := by
  by_contra hcon
  push Not at hcon
  have hcov : ∀ w ∈ P, w ∉ range C.liftA → w ∈ D.secondSheet C := fun w hw hwA => by
    obtain ⟨⟨x, rfl⟩, hreg⟩ := C.mem_range_liftB_of_notMem_range_liftA hwA
    refine ⟨x, ?_, rfl⟩
    by_contra hi
    rcases ha.frontier_eq.subset ⟨subset_closure hreg, by simpa using hi⟩ with h | h
    · exact x.2 (by simpa using h)
    · exact hcon _ hw h
  obtain ⟨w, -, hw1, hw2⟩ := hP (D.secondSheet C) (range C.liftA)
    (IsAdaptedTo.isOpen_sheets (D := D) (C := C)).2.1 C.gluing.isOpenEmbedding_inl.isOpen_range
    (fun w hw => (em (w ∈ range C.liftA)).elim Or.inr fun h => Or.inl (hcov w hw h))
    ⟨z, hz, hcov z hz hzA⟩ ⟨z', hz', hz'A⟩
  obtain ⟨x, hx, rfl⟩ := hw1
  obtain ⟨y, hy⟩ := hw2
  exact (C.liftA_eq_liftB_iff.1 hy).2 ((C.liftA_eq_liftB_iff.1 hy).1 ▸ interior_subset hx)

namespace CutData

variable (K : CutData D C S)

include K

/-- **Near the ends every piece has its segment.** -/
theorem exists_segment {z : C.Decomposed} (hz : K.rho z ≤ 1 / 2) :
    ∃ σ τ y₀ y₁, IsSegment D C S z σ τ y₀ y₁ := by
  have hlt : ∀ {t : ℝ} {x : M}, D.IsOnPiece C S z t x → K.radius x < 1 := fun {t x} hx => by
    rw [K.isCutModel.eq_end z t x hx hz]
    linarith
  obtain ⟨t, x, hx⟩ := K.adapted.exists_point_on_piece z
  obtain ⟨u₀, y₀, h₀⟩ := K.exists_exit (Or.inr rfl) hx.2.1 (Or.inl (hlt hx))
  obtain ⟨u₁, y₁, h₁⟩ := K.exists_exit (Or.inl rfl) hx.2.1 (Or.inl (hlt hx))
  refine ⟨t + u₀, t + u₁, y₀, y₁, ⟨t, x, hx⟩, fun t' x' hx' => ?_⟩
  have key : ∀ {σ u : ℝ} {y : M}, σ = 1 ∨ σ = -1 → IsExit D S σ x u y →
      IsExit D S σ x' (t + u - t') y := fun {σ u y} hσ h => by
    rcases le_total 0 (σ * (t' - t)) with hle | hle
    · convert h.shift_piece hσ hx hx' hle using 1
      ring
    · obtain ⟨u', y', h'⟩ := K.exists_exit hσ hx'.2.1 (Or.inl (hlt hx'))
      have hle' : 0 ≤ σ * (t - t') := by rw [mul_sub] at hle ⊢; linarith
      obtain ⟨he, rfl⟩ := h.unique hσ (h'.shift_piece hσ hx' hx hle')
      convert h' using 1
      linarith
  exact ⟨key (Or.inr rfl) h₀, key (Or.inl rfl) h₁⟩

end CutData

end FarFloer.Sutured

end
