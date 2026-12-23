/-
Charts which belong to a bifold.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.GermAtlas
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso

/-!
# Charts of a bifold

A chart belongs to a bifold if the identity lifts to local diffeomorphisms to the charts of its
atlas.  Charts which belong to a bifold and cover it are an atlas of it.

## Main definitions

* `FoamBifolds.IsChangeAt`: changes of charts near a point.
* `FoamBifolds.IsChartOf`: charts which belong to a bifold.
* `FoamBifolds.IsChartOf.atlas`: the atlas of such charts.

## Main results

* `FoamBifolds.IsChartOf.isIsoAt`: it is an atlas of the same bifold.
* `FoamBifolds.isChartOf_of_isIsoAt`: charts of an isomorphic bifold.
* `FoamBifolds.eventually_isChartOf_ball`: small balls.
* `FoamBifolds.IsChartOf.comp_signAct`: charts after a reflection.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.BifoldAtlas FurtherProofs.FoamMaps

noncomputable section

namespace FoamBifolds

variable {n : ℕ} {M : Type*} {D D' D'' : Set (Coord n)} {c c' c'' : Coord n → M} {x y : Coord n}
  {φ ψ : Coord n → Coord n}

/-- Near the point `x` the map `ψ` is a diffeomorphism from the chart `c` to the chart `c'` on the
set `D'`. -/
structure IsChangeAt (D' : Set (Coord n)) (c c' : Coord n → M) (ψ : Coord n → Coord n)
    (x : Coord n) : Prop where
  mem : ψ x ∈ D'
  isLocalDiffeomorphAt : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ x
  chart_eq : ∀ᶠ y in 𝓝 x, c' (ψ y) = c y

namespace IsChangeAt

theorem contDiffAt (h : IsChangeAt D' c c' ψ x) : ContDiffAt ℝ ∞ ψ x :=
  h.isLocalDiffeomorphAt.contMDiffAt.contDiffAt

theorem continuousAt (h : IsChangeAt D' c c' ψ x) : ContinuousAt ψ x :=
  h.contDiffAt.continuousAt

protected theorem trans (h : IsChangeAt D' c c' ψ x) (h' : IsChangeAt D'' c' c'' φ (ψ x)) :
    IsChangeAt D'' c c'' (φ ∘ ψ) x where
  mem := h'.mem
  isLocalDiffeomorphAt := h.isLocalDiffeomorphAt.comp (g := φ) _ _ h'.isLocalDiffeomorphAt
  chart_eq := by
    filter_upwards [h.chart_eq, h.continuousAt.eventually h'.chart_eq] with y h1 h2
      using h2.trans h1

theorem exists_symm (h : IsChangeAt D' c c' ψ x) (hx : x ∈ D) :
    ∃ φ, IsChangeAt D c' c φ (ψ x) ∧ ∀ᶠ y in 𝓝 x, φ (ψ y) = y := by
  have h1 := h.isLocalDiffeomorphAt
  have h2 : h1.localInverse (ψ x) = x := h1.localInverse_left_inv h1.localInverse_mem_target
  have h3 : Tendsto h1.localInverse (𝓝 (ψ x)) (𝓝 x) := by
    simpa only [ContinuousAt, h2] using h1.localInverse_contMDiffAt.continuousAt
  refine ⟨h1.localInverse, ⟨by rwa [h2], h1.localInverse_isLocalDiffeomorphAt, ?_⟩,
    h1.localInverse_eventuallyEq_left⟩
  filter_upwards [h3.eventually h.chart_eq, h1.localInverse_eventuallyEq_right] with y h4 h5
  rw [← h4]
  exact congrArg c' h5

theorem eventually (h : IsChangeAt D' c c' ψ x) (hD : IsOpen D') :
    ∀ᶠ y in 𝓝 x, IsChangeAt D' c c' ψ y := by
  obtain ⟨Φ, hΦ, e⟩ := h.isLocalDiffeomorphAt
  filter_upwards [h.continuousAt.eventually (hD.mem_nhds h.mem), Φ.open_source.mem_nhds hΦ,
    h.chart_eq.eventually_nhds] with y h1 h2 h3 using ⟨h1, ⟨Φ, h2, e⟩, h3⟩

/-- A change near a point is one on a neighbourhood. -/
theorem exists_isOpen (h : IsChangeAt D' c c' ψ x) (hD : IsOpen D) (hD' : IsOpen D') (hx : x ∈ D) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ MapsTo ψ U D' ∧ ContDiffOn ℝ ∞ ψ U ∧
      ∀ r ∈ U, c' (ψ r) = c r := by
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (inter_mem (hD.mem_nhds hx) (h.eventually hD'))
  exact ⟨U, hUo, hxU, fun r hr => (hU hr).1, fun r hr => (hU hr).2.mem,
    fun r hr => (hU hr).2.isLocalDiffeomorphAt.contMDiffAt.contDiffAt.contDiffWithinAt,
    fun r hr => (hU hr).2.chart_eq.self_of_nhds⟩

end IsChangeAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {S S' : Set M}
  {A : BifoldAtlas n I M S} {B : BifoldAtlas n I M S'} {T T' : Finset (Fin n)}

/-- Changes of charts keep the free points. -/
theorem IsChangeAt.isFree (h : IsBifoldChart I S T D c) (h' : IsBifoldChart I S' T' D' c')
    (hψ : IsChangeAt D' c c' ψ x) (hx : x ∈ D) (hf : IsFree T x) : IsFree T' (ψ x) := by
  intro s hs hsx
  by_contra h1
  obtain ⟨φ, h2, h3⟩ := hψ.exists_symm hx
  have h4 : Tendsto (signAct s) (𝓝 (ψ x)) (𝓝 (ψ x)) := by
    simpa only [ContinuousAt, hsx] using (GaugeAnalysis.continuous_signAct s).continuousAt (x := ψ x)
  have h5 : Tendsto φ (𝓝 (ψ x)) (𝓝 x) := by
    simpa only [ContinuousAt, h3.self_of_nhds] using h2.continuousAt
  have h6 : ∀ᶠ r in 𝓝 (ψ x), ∀ t : Fin n → ℤˣ, t ∈ signGroup T → t ≠ 1 →
      φ (signAct s r) ≠ signAct t (φ r) := by
    refine eventually_all.2 fun t => ?_
    by_cases ht : t ∈ signGroup T ∧ t ≠ 1
    · have h7 : ∀ᶠ p in 𝓝 (ψ x), (φ (signAct s p), signAct t (φ p)) ∈ (diagonal (Coord n))ᶜ :=
        ((h5.comp h4).prodMk_nhds ((GaugeAnalysis.continuous_signAct t).continuousAt.tendsto.comp
          h5)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds fun h => ht.2 (hf t ht.1 h.symm))
      exact h7.mono fun p hp _ _ => hp
    · exact .of_forall fun p h7 h8 => (ht ⟨h7, h8⟩).elim
  have h7 : ∀ᶠ r in 𝓝 (ψ x), signAct s r = r := by
    obtain ⟨α, h8, h9⟩ := h2.exists_symm hψ.mem
    filter_upwards [h6, h4.eventually h9, h9, h4.eventually h2.chart_eq, h2.chart_eq,
      h'.isOpen_domain.mem_nhds hψ.mem, (h5.comp h4).eventually (h.isOpen_domain.mem_nhds hx),
      h5.eventually (h.isOpen_domain.mem_nhds hx)] with r e1 e2 e3 e4 e5 e6 e7 e8
    have e9 : c (φ r) = c (φ (signAct s r)) := by
      rw [e4, e5, (h'.eq_iff r e6 _ (h'.stable_domain s hs e6)).2 ⟨s, hs, rfl⟩]
    obtain ⟨t, ht, e⟩ := (h.eq_iff _ e8 _ e7).1 e9
    obtain rfl : t = 1 := by_contra fun h => e1 t ht h e
    have e' : φ (signAct s r) = φ r := e.trans (by ext; simp [signAct])
    exact e2.symm.trans ((congrArg α e').trans e3)
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 h7
  obtain ⟨r, hr, hr'⟩ := closure_nonempty_iff.1 ⟨_, GaugeAnalysis.mem_closure_isFree (T := T') hUo hxU⟩
  exact h1 (hr' s hs (hU hr))

/-- Lifts are changes of charts near their points. -/
theorem isChangeAt_of_isLift {i j : A.Index} {U : Set (Coord n)} (h : A.IsLift i j U ψ)
    (hx : x ∈ U) : IsChangeAt (A.domain j) (A.chart i) (A.chart j) ψ x := by
  refine ⟨h.2.2.1 hx, Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_, eventually_of_mem (h.1.mem_nhds hx) h.2.2.2.2⟩
  · filter_upwards [h.1.mem_nhds hx] with r hr
    exact (h.2.2.2.1.contDiffAt (h.1.mem_nhds hr)).contMDiffAt
  · rw [mfderiv_eq_fderiv]
    exact ((fderiv ℝ ψ x).toContinuousLinearEquivOfDetNeZero
      (GaugeAnalysis.det_fderiv_lift_ne_zero h hx)).bijective

theorem exists_isChangeAt {i j : A.Index} (hx : x ∈ A.domain i) (hy : y ∈ A.domain j)
    (e : A.chart i x = A.chart j y) :
    ∃ ψ, ψ x = y ∧ IsChangeAt (A.domain j) (A.chart i) (A.chart j) ψ x := by
  obtain ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, hc⟩ := A.exists_lift i j x hx y hy e
  exact ⟨ψ, hψx, isChangeAt_of_isLift ⟨hU, hUd, hm, hψ, hc⟩ hxU⟩

/-- The chart `c` on the set `D`, with the even sign changes of the axes in `T` as its group,
belongs to the bifold `A`. -/
structure IsChartOf (A : BifoldAtlas n I M S) (T : Finset (Fin n)) (D : Set (Coord n))
    (c : Coord n → M) : Prop extends IsBifoldChart I S T D c where
  exists_change {x : Coord n} : x ∈ D → ∃ (j : A.Index) (ψ : Coord n → Coord n),
    IsChangeAt (A.domain j) c (A.chart j) ψ x

/-- Charts which belong to a bifold differ by diffeomorphisms. -/
theorem IsChartOf.exists_isChangeAt (h : IsChartOf A T D c) (h' : IsChartOf A T' D' c')
    (hx : x ∈ D) (hy : y ∈ D') (e : c x = c' y) : ∃ ψ, ψ x = y ∧ IsChangeAt D' c c' ψ x := by
  obtain ⟨j, α, hα⟩ := h.exists_change hx
  obtain ⟨k, β, hβ⟩ := h'.exists_change hy
  obtain ⟨θ, hθ, h1⟩ := FoamBifolds.exists_isChangeAt hα.mem hβ.mem
    (hα.chart_eq.self_of_nhds.trans (e.trans hβ.chart_eq.self_of_nhds.symm))
  obtain ⟨γ, h2, h3⟩ := hβ.exists_symm hy
  rw [← hθ] at h2
  refine ⟨γ ∘ θ ∘ α, ?_, (hα.trans h1).trans h2⟩
  rw [Function.comp_apply, Function.comp_apply, hθ, h3.self_of_nhds]

namespace IsChartOf

section Atlas

variable {ι : Type} {T : ι → Finset (Fin n)} {D : ι → Set (Coord n)} {c : ι → Coord n → M}
  (h : ∀ i, IsChartOf A (T i) (D i) (c i)) (hc : ∀ p, ∃ i, ∃ x ∈ D i, c i x = p)

/-- **Charts which belong to a bifold and cover it** are an atlas. -/
def atlas : BifoldAtlas n I M S where
  Index := ι
  axes := T
  card_axes i := (h i).card_axes
  domain := D
  isOpen_domain i := (h i).isOpen_domain
  stable_domain i := (h i).stable_domain
  chart := c
  continuousOn_chart i := (h i).continuousOn
  isOpen_image i := (h i).isOpen_image
  chart_eq_iff i := (h i).eq_iff
  chart_mem_iff i := (h i).mem_iff
  exists_chart := hc
  contMDiffAt_chart i := (h i).contMDiffAt
  bijective_mfderiv i := (h i).bijective_mfderiv
  exists_lift i j x hx y hy e := by
    obtain ⟨ψ, hψ, h1⟩ := (h i).exists_isChangeAt (h j) hx hy e
    obtain ⟨U, hU, hxU, hUD, hm, hs, he⟩ := h1.exists_isOpen (h i).isOpen_domain
      (h j).isOpen_domain hx
    exact ⟨U, ψ, hU, hxU, hUD, hψ, hm, hs, he⟩

/-- It is an atlas of the same bifold. -/
theorem isIsoAt (p : M) : A.IsIsoAt (atlas h hc) id p := by
  obtain ⟨i, x, hx, rfl⟩ := hc p
  obtain ⟨j, ψ, hψ⟩ := (h i).exists_change hx
  obtain ⟨φ, h1, h2⟩ := hψ.exists_symm hx
  exact ⟨j, i, φ, ψ x, hψ.mem, hψ.chart_eq.self_of_nhds, h1.mem, h1.isLocalDiffeomorphAt,
    h1.chart_eq⟩

end Atlas

end IsChartOf

variable (B) in
theorem isBifoldChart_chart (i : B.Index) :
    IsBifoldChart I S' (B.axes i) (B.domain i) (B.chart i) :=
  ⟨B.card_axes i, B.isOpen_domain i, B.stable_domain i, B.continuousOn_chart i, B.isOpen_image i,
    B.chart_eq_iff i, B.chart_mem_iff i, B.contMDiffAt_chart i, B.bijective_mfderiv i⟩

/-- Charts of a bifold which is the same at their points. -/
theorem isChartOf_of_isIsoAt (i : B.Index) (hD : IsOpen D) (hDB : D ⊆ B.domain i)
    (hs : ∀ s ∈ signGroup (B.axes i), MapsTo (signAct s) D D)
    (h : ∀ x ∈ D, B.IsIsoAt A id (B.chart i x)) : IsChartOf A (B.axes i) D (B.chart i) := by
  have h1 {x} (hx : x ∈ D) : ∃ (j : A.Index) (ψ : Coord n → Coord n),
      IsChangeAt (A.domain j) (B.chart i) (A.chart j) ψ x := by
    obtain ⟨j, y, hy, e⟩ := A.exists_chart (B.chart i x)
    obtain ⟨ψ, rfl, h2, h3⟩ := (h x hx).exists_lift (hDB hx) rfl hy e
    exact ⟨j, ψ, hy, h2, h3⟩
  have h2 := (isBifoldChart_chart B i).mono hD hs hDB
  refine ⟨⟨h2.card_axes, hD, hs, h2.continuousOn, h2.isOpen_image, h2.eq_iff, fun x hx => ?_,
    h2.contMDiffAt, h2.bijective_mfderiv⟩, h1⟩
  obtain ⟨j, ψ, hψ⟩ := h1 hx
  obtain ⟨φ, h3, h4⟩ := hψ.exists_symm hx
  rw [← hψ.chart_eq.self_of_nhds, A.chart_mem_iff j _ hψ.mem, not_iff_not]
  refine ⟨fun h => ?_, hψ.isFree h2 (isBifoldChart_chart A j) hx⟩
  have h5 := h3.isFree (isBifoldChart_chart A j) h2 hψ.mem h
  rwa [h4.self_of_nhds] at h5

/-- Small balls in the charts belong to the bifold. -/
theorem eventually_isChartOf_ball {i : A.Index} (hx : x ∈ A.domain i) : ∀ᶠ r in 𝓝[>] 0,
    IsChartOf A {k ∈ A.axes i | x k = 0} (Metric.ball x r) (A.chart i) := by
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, x k ≠ 0 → r < |x k| := eventually_all.2 fun k => by
    by_cases hk : x k = 0
    · simp [hk]
    · exact Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.2 hk)))
        fun r hr _ => hr
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ((A.isOpen_domain i).mem_nhds hx)
  filter_upwards [h1, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r h2 h3
  have hD : Metric.ball x r ⊆ A.domain i := (Metric.ball_subset_ball h3.le).trans hb
  have h4 : signGroup {k ∈ A.axes i | x k = 0} ⊆ signGroup (A.axes i) := fun s hs =>
    ⟨fun k hk => hs.1 k fun h => hk (Finset.mem_filter.1 h).1, hs.2⟩
  have h5 {s y} (hs : s ∈ signGroup (A.axes i)) (hy : y ∈ Metric.ball x r)
      (hy' : signAct s y ∈ Metric.ball x r) : s ∈ signGroup {k ∈ A.axes i | x k = 0} := by
    refine ⟨fun k hk => (Int.units_eq_one_or (s k)).resolve_right fun h => ?_, hs.2⟩
    have h6 : x k ≠ 0 := fun h0 => by
      have := hs.1 k fun h' => hk (Finset.mem_filter.2 ⟨h', h0⟩)
      simp [this] at h
    have e1 := (PiLp.norm_apply_le (y - x) k).trans_lt (mem_ball_iff_norm.1 hy)
    have e2 := (PiLp.norm_apply_le (signAct s y - x) k).trans_lt (mem_ball_iff_norm.1 hy')
    have e3 := h2 k h6
    simp only [PiLp.sub_apply, Real.norm_eq_abs, signAct, h] at e1 e2
    push_cast at e2
    rw [abs_lt] at e1 e2
    rcases abs_cases (x k) with ⟨e4, -⟩ | ⟨e4, -⟩ <;> linarith
  have h6 {y} (hy : y ∈ Metric.ball x r) :
      IsFree {k ∈ A.axes i | x k = 0} y ↔ IsFree (A.axes i) y :=
    ⟨fun h s hs e => h s (h5 hs hy (e.symm ▸ hy)) e, fun h s hs e => h s (h4 hs) e⟩
  exact ⟨⟨(Finset.card_filter_le _ _).trans (A.card_axes i), Metric.isOpen_ball,
    fun s hs => mapsTo_signAct_ball (fun k hk => (Finset.mem_filter.1 hk).2) hs r,
    (A.continuousOn_chart i).mono hD, fun U hU hUD => A.isOpen_image i U hU (hUD.trans hD),
    fun y hy z hz => (A.chart_eq_iff i y (hD hy) z (hD hz)).trans
      ⟨fun ⟨s, hs, e⟩ => ⟨s, h5 hs hy (e ▸ hz), e⟩, fun ⟨s, hs, e⟩ => ⟨s, h4 hs, e⟩⟩,
    fun y hy => (A.chart_mem_iff i y (hD hy)).trans (not_congr (h6 hy)).symm,
    fun y hy h => A.contMDiffAt_chart i y (hD hy) ((h6 hy).1 h),
    fun y hy h => A.bijective_mfderiv i y (hD hy) ((h6 hy).1 h)⟩,
    fun {y} hy => ⟨i, id, hD hy, (Diffeomorph.refl _ _ _).isLocalDiffeomorph y,
      .of_forall fun _ => rfl⟩⟩

/-- Sign changes are diffeomorphisms. -/
private def turn (s : Fin n → ℤˣ) : Coord n ≃ₘ^∞⟮𝓘(ℝ, Coord n), 𝓘(ℝ, Coord n)⟯ Coord n :=
  have h (x : Coord n) : signAct s (signAct s x) = x := by
    ext k
    rcases Int.units_eq_one_or (s k) with h | h <;> simp [signAct, h]
  ⟨⟨signAct s, signAct s, h, h⟩, (GaugeAnalysis.contDiff_signAct s).contMDiff,
    (GaugeAnalysis.contDiff_signAct s).contMDiff⟩

/-- Charts after a sign change. -/
theorem IsChartOf.comp_signAct (h : IsChartOf A T D c) (s : Fin n → ℤˣ) :
    IsChartOf A T (signAct s ⁻¹' D) (c ∘ signAct s) := by
  have h1 (t : Fin n → ℤˣ) (x : Coord n) : signAct s (signAct t x) = signAct t (signAct s x) := by
    ext k
    simp only [signAct]
    ring
  have h2 (x : Coord n) : signAct s (signAct s x) = x := (turn s).left_inv x
  have h3 {x : Coord n} : IsFree T x ↔ IsFree T (signAct s x) :=
    forall₂_congr fun t _ => by
      rw [← h1]
      exact ⟨fun h e => h ((turn s).injective e), fun h e => h (congrArg _ e)⟩
  have hc := GaugeAnalysis.continuous_signAct s
  have hd (x : Coord n) : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (signAct s) x :=
    (turn s).isLocalDiffeomorph x
  refine ⟨⟨h.card_axes, h.isOpen_domain.preimage hc, fun t ht x hx => ?_,
    h.continuousOn.comp hc.continuousOn fun x hx => hx, fun U hU hUD => ?_, fun x hx y hy => ?_,
    fun x hx => (h.mem_iff _ hx).trans (not_congr h3).symm,
    fun x hx hf => (h.contMDiffAt _ hx (h3.1 hf)).comp x (hd x).contMDiffAt, fun x hx hf => ?_⟩,
    fun {x} hx => ?_⟩
  · rw [mem_preimage, h1]
    exact h.stable_domain t ht hx
  · rw [image_comp]
    exact h.isOpen_image _ ((turn s).toHomeomorph.isOpenMap U hU) (image_subset_iff.2 hUD)
  · refine (h.eq_iff _ hx _ hy).trans (exists_congr fun t => and_congr_right fun _ => ?_)
    rw [← h1]
    exact (turn s).injective.eq_iff
  · rw [mfderiv_comp x ((h.contMDiffAt _ hx (h3.1 hf)).mdifferentiableAt (by simp))
      ((hd x).mdifferentiableAt (by simp)), ← (hd x).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (h.bijective_mfderiv _ hx (h3.1 hf)).comp
      ((hd x).mfderivToContinuousLinearEquiv (by simp)).bijective
  · obtain ⟨j, ψ, hψ⟩ := h.exists_change hx
    exact ⟨j, ψ ∘ signAct s, IsChangeAt.trans ⟨hx, hd x, .of_forall fun _ => rfl⟩ hψ⟩

end FoamBifolds
