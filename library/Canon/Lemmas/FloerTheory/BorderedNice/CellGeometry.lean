/-
The closed disc of a cell and its edges.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.CrossingCharts
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.BorderedFloer.EmbeddedDomain
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Equicontinuity
import Canon.Lemmas.FloerTheory.BorderedNice.Cell
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.Surface.PlaneChartsDomain

/-!
# The edges of a cell

The closed disc of a cell is the closure of the open one, which is its interior, and its circle
is made of the edges on the lower curves and those on the upper circles.  Where the lower curves
are in the closed disc near a point of a lower edge other than the puncture they are on that edge:
inside an edge the curve is a line, and at a corner the disc is one quarter.  So the same holds of
the upper circles.

## Main definitions

* `FloerTheory.BorderedNice.Cell.alphaEdges`, `FloerTheory.BorderedNice.Cell.betaEdges`: the edges.

## Main results

* `FloerTheory.BorderedNice.eventually_mem_image_of_injOn`: an injective path in a circle.
* `FloerTheory.BorderedNice.Cell.interior_closedDisc`: the interior.
* `FloerTheory.BorderedNice.Cell.mem_edges_or_mem_disc`: the closed disc.
* `FloerTheory.BorderedNice.Cell.eventually_mem_alphaEdges`,
  `FloerTheory.BorderedNice.Cell.eventually_mem_betaEdges`: the curves near the edges.
-/

open Set Filter Metric HeegaardFloer BorderedFloer
open scoped Real Topology Manifold

noncomputable section

namespace FloerTheory.BorderedNice

/-- An injective path in an embedded circle covers the circle near each of its inner points. -/
theorem eventually_mem_image_of_injOn {S : Type*} [TopologicalSpace S] {γ : Circle → S}
    (hγ : Topology.IsEmbedding γ) {g : ℝ → S} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hg : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b))
    (hsub : MapsTo g (Icc a b) (range γ)) :
    ∀ᶠ p in 𝓝 (g t), p ∈ range γ → p ∈ g '' Icc a b := by
  set h : ℝ → Circle := fun r => Function.invFun γ (g r)
  have hh : ∀ r ∈ Icc a b, γ (h r) = g r := fun r hr => Function.invFun_eq (hsub hr)
  have hhc : ContinuousOn h (Icc a b) := hγ.isInducing.continuousOn_iff.2 (hg.congr hh)
  set φ := chartAt (EuclideanSpace ℝ (Fin 1)) (h t)
  have hev : ∀ᶠ r in 𝓝 t, r ∈ Ioo a b ∧ h r ∈ φ.source :=
    (eventually_mem_set.2 (Ioo_mem_nhds ht.1 ht.2)).and
      ((hhc.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually
        (eventually_mem_set.2 (φ.open_source.mem_nhds (mem_chart_source _ _))))
  obtain ⟨δ, hδ, hδs⟩ := nhds_basis_Ioo_pos t |>.eventually_iff.1 hev
  set c := t - δ / 2 with hc
  set d := t + δ / 2 with hd
  have hcd : Icc c d ⊆ Ioo (t - δ) (t + δ) := Icc_subset_Ioo (by linarith) (by linarith)
  set k : ℝ → ℝ := fun r => φ (h r) 0
  have hkc : ContinuousOn k (Icc c d) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp_continuousOn
      (φ.continuousOn.comp (hhc.mono fun r hr => Ioo_subset_Icc_self (hδs (hcd hr)).1)
        fun r hr => (hδs (hcd hr)).2)
  have hki : InjOn k (Icc c d) := fun r hr r' hr' e => by
    have e' : φ (h r) = φ (h r') := by
      ext i
      rw [Subsingleton.elim i 0]
      exact e
    have hr1 := Ioo_subset_Icc_self (hδs (hcd hr)).1
    have hr2 := Ioo_subset_Icc_self (hδs (hcd hr')).1
    exact hi hr1 hr2
      (by rw [← hh r hr1, ← hh r' hr2, φ.injOn (hδs (hcd hr)).2 (hδs (hcd hr')).2 e'])
  have htmem : t ∈ Icc c d := ⟨by linarith, by linarith⟩
  have hcmem : c ∈ Icc c d := left_mem_Icc.2 (by linarith)
  have hdmem : d ∈ Icc c d := right_mem_Icc.2 (by linarith)
  have hI : uIcc (k c) (k d) ∈ 𝓝 (k t) := by
    rcases hkc.strictMonoOn_of_injOn_Icc' (by linarith) hki with hm | hm
    · exact mem_of_superset (Ioo_mem_nhds (hm hcmem htmem (by linarith))
        (hm htmem hdmem (by linarith))) (Ioo_subset_Icc_self.trans Icc_subset_uIcc)
    · exact mem_of_superset (Ioo_mem_nhds (hm htmem hdmem (by linarith))
        (hm hcmem htmem (by linarith))) (Ioo_subset_Icc_self.trans Icc_subset_uIcc')
  have hcov : ∀ᶠ s in 𝓝 (h t), s ∈ φ.source ∧ φ s 0 ∈ uIcc (k c) (k d) :=
    (eventually_mem_set.2 (φ.open_source.mem_nhds (mem_chart_source _ _))).and
      (((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).continuousAt.comp
        (φ.continuousAt (mem_chart_source _ _))).eventually (eventually_mem_set.2 hI))
  rw [hγ.isInducing.nhds_eq_comap, hh t (Ioo_subset_Icc_self ht), eventually_comap] at hcov
  filter_upwards [hcov] with p hp hpγ
  obtain ⟨s, hs⟩ := hpγ
  obtain ⟨hsφ, hsI⟩ := hp s hs
  obtain ⟨r, hr, hkr⟩ := intermediate_value_uIcc (hkc.mono (uIcc_of_le (by linarith)).le) hsI
  rw [uIcc_of_le (by linarith)] at hr
  have e : φ (h r) = φ s := by
    ext i
    rw [Subsingleton.elim i 0]
    exact hkr
  exact ⟨r, Ioo_subset_Icc_self (hδs (hcd hr)).1,
    by rw [← hh r (Ioo_subset_Icc_self (hδs (hcd hr)).1), φ.injOn (hδs (hcd hr)).2 hsφ e, hs]⟩

/-- A point of the circle is the point at an angle in any given turn. -/
theorem exists_circlePoint_eq {z : ℂ} (hz : ‖z‖ = 1) (a : ℝ) :
    ∃ t ∈ Ico a (a + 2 * π), circlePoint t = z := by
  refine ⟨toIcoMod Real.two_pi_pos a z.arg, toIcoMod_mem_Ico _ _ _, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, toIcoMod Real.two_pi_pos a z.arg = z.arg - m * (2 * π) :=
    ⟨toIcoDiv Real.two_pi_pos a z.arg, by rw [toIcoMod, zsmul_eq_mul]⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h1
  rw [circlePoint, hm]
  refine Eq.trans ?_ h1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-m, by push_cast; ring⟩

/-- Different angles less than a turn apart give different points of the circle. -/
theorem circlePoint_injOn {a b : ℝ} (h : b < a + 2 * π) : InjOn circlePoint (Icc a b) := by
  intro s hs t ht e
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have hm' : s = t + m * (2 * π) := by simpa using congrArg Complex.im hm
  have hm0 : m = 0 := by
    by_contra h0
    have hp := Real.two_pi_pos
    rcases Int.lt_or_gt_of_ne h0 with h1 | h1
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h1
      nlinarith [hs.1, ht.2]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h1
      nlinarith [hs.2, ht.1]
  simp [hm', hm0]

namespace Cell

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} (C : Cell H x y ρs n)

/-- The edges on the lower curves. -/
def alphaEdges : Set H.Surface :=
  ⋃ i ∈ Iio C.sides,
    (fun t => C.param (circlePoint t)) '' Icc (C.corner (2 * i)) (C.corner (2 * i + 1))

/-- The edges on the upper circles. -/
def betaEdges : Set H.Surface :=
  ⋃ i ∈ Iio C.sides,
    (fun t => C.param (circlePoint t)) '' Icc (C.corner (2 * i + 1)) (C.corner (2 * i + 2))

include C

/-- The angles of the corners increase. -/
theorem corner_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * C.sides) :
    C.corner i ≤ C.corner j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (ih (by omega)).trans (C.corner_lt m (by omega)).le

/-- Consecutive corners are less than a turn apart. -/
theorem corner_succ_lt {i : ℕ} (hi : i < 2 * C.sides) :
    C.corner (i + 1) < C.corner i + 2 * π := by
  have h1 := C.corner_lt i hi
  have hl := C.corner_last
  have h0 := C.corner_mono (Nat.zero_le i) hi.le
  have h2 := C.corner_mono (i := i + 1) (j := 2 * C.sides) (by omega) le_rfl
  have hs := C.sides_pos
  by_contra hcon
  rcases Nat.eq_zero_or_pos i with hz | hz
  · subst hz
    linarith [C.corner_lt 1 (by omega), C.corner_mono (i := 2) (j := 2 * C.sides) (by omega) le_rfl]
  · linarith [C.corner_lt 0 (by omega), C.corner_mono (i := 1) (j := i) hz hi.le]

/-- The point at an angle is continuous. -/
theorem continuous_edge : Continuous fun t => C.param (circlePoint t) :=
  C.continuousOn.comp_continuous (by unfold circlePoint; fun_prop) circlePoint_mem

/-- An edge is a simple path. -/
theorem injOn_edge {i : ℕ} (hi : i < 2 * C.sides) :
    InjOn (fun t => C.param (circlePoint t)) (Icc (C.corner i) (C.corner (i + 1))) :=
  fun _ hs _ ht e => circlePoint_injOn (C.corner_succ_lt hi) hs ht
    (C.injOn (circlePoint_mem _) (circlePoint_mem _) e)

/-- The edges on the lower curves are closed and lie on them. -/
theorem alphaEdges_spec : IsClosed C.alphaEdges ∧ C.alphaEdges ⊆ H.alphaSet := by
  refine ⟨(finite_Iio C.sides).isClosed_biUnion fun i _ =>
    (isCompact_Icc.image C.continuous_edge).isClosed, ?_⟩
  simp only [alphaEdges, iUnion_subset_iff, image_subset_iff]
  exact fun i hi t ht => C.alpha_arc i hi t ht

/-- The edges on the upper circles are closed and lie on them. -/
theorem betaEdges_spec : IsClosed C.betaEdges ∧ C.betaEdges ⊆ H.betaSet := by
  refine ⟨(finite_Iio C.sides).isClosed_biUnion fun i _ =>
    (isCompact_Icc.image C.continuous_edge).isClosed, ?_⟩
  simp only [betaEdges, iUnion_subset_iff, image_subset_iff]
  exact fun i hi t ht => C.beta_arc i hi t ht

/-- The edges avoid the open disc. -/
theorem notMem_disc_of_mem_edges {a : H.Surface} (ha : a ∈ C.alphaEdges ∪ C.betaEdges) :
    a ∉ C.param '' ball 0 1 := by
  rintro ⟨z, hz, rfl⟩
  have key : ∀ t, C.param (circlePoint t) ≠ C.param z := fun t e => by
    have h1 : circlePoint t = z := C.injOn (circlePoint_mem _) (ball_subset_closedBall hz) e
    rw [mem_ball_zero_iff, ← h1, norm_circlePoint] at hz
    exact lt_irrefl _ hz
  simp only [alphaEdges, betaEdges, mem_union, mem_iUnion, mem_image] at ha
  rcases ha with ⟨i, -, t, -, e⟩ | ⟨i, -, t, -, e⟩ <;> exact key t e

/-- A point of the closed disc is in the open one or on an edge. -/
theorem mem_edges_or_mem_disc {a : H.Surface} (ha : a ∈ C.param '' closedBall 0 1) :
    a ∈ C.param '' ball 0 1 ∨ a ∈ C.alphaEdges ∪ C.betaEdges := by
  obtain ⟨z, hz, rfl⟩ := ha
  rw [mem_closedBall_zero_iff] at hz
  rcases hz.lt_or_eq with hz | hz
  · exact .inl (mem_image_of_mem _ (mem_ball_zero_iff.2 hz))
  obtain ⟨t, ht, rfl⟩ := exists_circlePoint_eq hz (C.corner 0)
  refine .inr ?_
  rw [← C.corner_last] at ht
  obtain ⟨i, hi, hti⟩ : ∃ i < 2 * C.sides, t ∈ Icc (C.corner i) (C.corner (i + 1)) := by
    by_contra! hcon
    have : ∀ i ≤ 2 * C.sides, C.corner i ≤ t := fun i hi => by
      induction i with
      | zero => exact ht.1
      | succ m ih => exact le_of_not_ge fun h => hcon m (by omega) ⟨ih (by omega), h⟩
    exact ht.2.not_ge (this _ le_rfl)
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · exact .inl (mem_biUnion (show j ∈ Iio C.sides from mem_Iio.2 (by omega)) ⟨t, hti, rfl⟩)
  · exact .inr (mem_biUnion (show j ∈ Iio C.sides from mem_Iio.2 (by omega)) ⟨t, hti, rfl⟩)

/-- The closed disc is closed. -/
theorem isClosed_closedDisc : IsClosed (C.param '' closedBall 0 1) :=
  ((isCompact_closedBall 0 1).image_of_continuousOn C.continuousOn).isClosed

/-- The closed disc is the closure of the open one. -/
theorem closure_disc : closure (C.param '' ball 0 1) = C.param '' closedBall 0 1 := by
  refine subset_antisymm
    (closure_minimal (image_mono ball_subset_closedBall) C.isClosed_closedDisc) ?_
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact C.continuousOn.mono (closure_ball_subset_closedBall) |>.image_closure

/-- **The open disc is the interior of the closed one.** -/
theorem interior_closedDisc : interior (C.param '' closedBall 0 1) = C.param '' ball 0 1 := by
  refine subset_antisymm (fun a ha => ?_)
    (interior_maximal (image_mono ball_subset_closedBall) C.isOpen_image)
  set O := interior (C.param '' closedBall 0 1)
  set g := Function.invFunOn C.param (closedBall 0 1)
  have hgl : LeftInvOn g C.param (closedBall 0 1) := C.injOn.leftInvOn_invFunOn
  have hgc : ContinuousOn g (C.param '' closedBall 0 1) := by
    refine continuousOn_iff_isClosed.2 fun F hF => ⟨C.param '' (F ∩ closedBall 0 1),
      (((isCompact_closedBall 0 1).inter_left hF).image_of_continuousOn
        (C.continuousOn.mono inter_subset_right)).isClosed, ?_⟩
    ext b
    constructor
    · rintro ⟨hb, z, hz, rfl⟩
      exact ⟨⟨z, ⟨by rwa [mem_preimage, hgl hz] at hb, hz⟩, rfl⟩, mem_image_of_mem _ hz⟩
    · rintro ⟨⟨z, ⟨hzF, hz⟩, rfl⟩, hb⟩
      exact ⟨by rwa [mem_preimage, hgl hz], hb⟩
  have hgi : InjOn g O := fun b hb b' hb' e => by
    obtain ⟨z, hz, rfl⟩ := interior_subset hb
    obtain ⟨z', hz', rfl⟩ := interior_subset hb'
    rw [hgl hz, hgl hz'] at e
    rw [e]
  have hopen : IsOpen (g '' O) :=
    Brouwer.isOpen_image_of_injOn_of_charts rfl (fun p => ⟨chartAt ℂ p, mem_chart_source ℂ p⟩)
      (fun p => ⟨chartAt ℂ p, mem_chart_source ℂ p⟩) isOpen_interior
      (hgc.mono interior_subset) hgi
  have hsub : g '' O ⊆ ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    refine interior_maximal ?_ hopen
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨z, hz, rfl⟩ := interior_subset hb
    rwa [hgl hz]
  obtain ⟨z, hz, rfl⟩ := interior_subset ha
  exact mem_image_of_mem _ (by simpa [hgl hz] using hsub (mem_image_of_mem g ha))

/-- The open disc is connected. -/
theorem isPreconnected_disc : IsPreconnected (C.param '' ball 0 1) :=
  (convex_ball _ _).isPreconnected.image _ (C.continuousOn.mono ball_subset_closedBall)

/-- **At a corner the disc is one quarter.**  In a crossing chart at a corner, the points of the
closed disc near it lie in the closure of one quarter. -/
theorem exists_quarter (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {a : H.Surface} (ha : a ∈ x.1 \ y.1 ∪ y.1 \ x.1)
    {c : OpenPartialHomeomorph (univ : Set H.Surface) ℂ}
    (hc : Manifold3.IsCrossingChart univ H.alphaSet H.betaSet a c) :
    ∃ j : ZMod 4, ∀ z ∈ ball (0 : ℂ) 1, (c.symm z : H.Surface) ∈ C.param '' closedBall 0 1 →
      0 ≤ (-1 : ℝ) ^ ((j.val + 1) / 2) * z.re ∧ 0 ≤ (-1 : ℝ) ^ (j.val / 2) * z.im := by
  classical
  set q : ZMod 4 → H.Surface := fun j => (c.symm ((1 + Complex.I) / 2 * Complex.I ^ j.val) : _)
  have hq : ∀ j, q j ∈ cornerSet c j := fun j =>
    ⟨_, FloerAnalysis.CornerChart.middle_mem_sector j, rfl⟩
  have hoff : ∀ j, q j ∉ H.alphaSet ∪ H.betaSet := fun j => (hc.cornerSet_subset j (hq j)).2
  have hsum : ∑ j, n (q j) = 1 := by
    have h := EmbeddedDomain.pointMeasureAt_eq H hn hc hq
    rw [C.convex a ha] at h
    have h' : ((∑ j, n (q j) : ℤ) : ℚ) = 1 := by linarith
    exact_mod_cast h'
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hj1 : n (q j₀) = 1 :=
    le_antisymm (C.le_one (hoff _)) (lt_of_le_of_ne (C.nonneg (hoff _)) hj₀.symm)
  have honly : ∀ j, n (q j) = 1 → j = j₀ := fun j hj => by
    by_contra hne
    have := Finset.add_le_sum (fun i _ => C.nonneg (hoff i)) (Finset.mem_univ j)
      (Finset.mem_univ j₀) hne
    omega
  refine ⟨j₀, fun z hz hzD => ?_⟩
  have hW : ∀ w ∈ ball (0 : ℂ) 1, (c.symm w : H.Surface) ∈ C.param '' ball 0 1 →
      w.im ≠ 0 → w.re ≠ 0 → w ∈ HeegaardFloer.sector j₀ := fun w hw hwW hi hr => by
    obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hw) hr hi
    have hwoff : (c.symm w : H.Surface) ∉ H.alphaSet ∪ H.betaSet :=
      (hc.cornerSet_subset j ⟨w, hj, rfl⟩).2
    have hmem : (c.symm w : H.Surface) ∈
        connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (q j) := by
      have := (hc.cornerSet_subset_iff j (q j)).2 ⟨_, hq j,
        mem_connectedComponentIn (by rw [← compl_eq_univ_sdiff]; exact hoff j)⟩ ⟨w, hj, rfl⟩
      rwa [← compl_eq_univ_sdiff] at this
    rwa [← honly j (by rw [← hn _ (hoff j) _ hmem]; exact (C.eq_one_iff hwoff).2 hwW)]
  -- the point is a limit of points of the open disc off the curves
  have hclz : z ∈ closure (HeegaardFloer.sector j₀) := by
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨O, hON, hOo, hzO⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (isOpen_ball.mem_nhds hz))
    have himg : IsOpen ((fun w => (c.symm w : H.Surface)) '' O) := by
      have h1 : IsOpen (c.symm '' O) := c.symm.isOpen_image_of_subset_source hOo
        (by rw [OpenPartialHomeomorph.symm_source, hc.1]; exact hON.trans inter_subset_right)
      rw [← image_image Subtype.val c.symm O]
      exact isOpen_univ.isOpenMap_subtype_val _ h1
    obtain ⟨p, hpO, hpW⟩ := mem_closure_iff.1 (C.closure_disc ▸ hzD) _ himg ⟨z, hzO, rfl⟩
    obtain ⟨p', ⟨hp'O, hp'W⟩, hp'off⟩ :
        ∃ p', (p' ∈ (fun w => (c.symm w : H.Surface)) '' O ∧ p' ∈ C.param '' ball 0 1) ∧
          p' ∉ H.alphaSet ∪ H.betaSet := by
      by_contra! he
      have := interior_maximal (fun q hq => he q hq) (himg.inter C.isOpen_image) ⟨hpO, hpW⟩
      rwa [Strips.interior_curves_eq_empty] at this
    obtain ⟨w, hw, rfl⟩ := hp'O
    obtain ⟨hwN, hwb⟩ := hON hw
    refine ⟨w, hwN, hW w hwb hp'W (fun h0 => hp'off (.inl ?_)) fun h0 => hp'off (.inr ?_)⟩
    exacts [((hc.2.2 w hwb).1).2 h0, ((hc.2.2 w hwb).2).2 h0]
  have hsub : HeegaardFloer.sector j₀ ⊆ {w : ℂ | 0 ≤ (-1 : ℝ) ^ ((j₀.val + 1) / 2) * w.re ∧
      0 ≤ (-1 : ℝ) ^ (j₀.val / 2) * w.im} := fun w hw =>
    ⟨((Manifold3.mem_sector_iff j₀ w).1 hw).2.1.le, ((Manifold3.mem_sector_iff j₀ w).1 hw).2.2.le⟩
  exact closure_minimal hsub
    ((isClosed_le continuous_const (continuous_const.mul Complex.continuous_re)).inter
      (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))) hclz

/-- The curves of one family near a point of one of its edges: the family is locally one
embedded circle, it is an axis in every crossing chart, and near a corner the edge is a half of
that axis. -/
theorem eventually_mem_of_edge {A : Set H.Surface} {π' : ℂ →L[ℝ] ℝ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hloc : ∀ p ∈ A, p ≠ H.puncture → ∃ γ : Circle → H.Surface, Topology.IsEmbedding γ ∧
      p ∈ range γ ∧ ∀ᶠ q in 𝓝 p, q ∈ A → q ∈ range γ)
    {σ : ZMod 4 → ℝ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hquad : ∀ (j : ZMod 4) (z : ℂ), 0 ≤ (-1 : ℝ) ^ ((j.val + 1) / 2) * z.re →
      0 ≤ (-1 : ℝ) ^ (j.val / 2) * z.im → 0 ≤ σ j * π' z)
    (haxis : ∀ (p : H.Surface) (c : OpenPartialHomeomorph (univ : Set H.Surface) ℂ),
      Manifold3.IsCrossingChart univ H.alphaSet H.betaSet p c → ∀ z ∈ ball (0 : ℂ) 1,
        ∀ w ∈ ball (0 : ℂ) 1, (c.symm z : H.Surface) ∈ A → (c.symm w : H.Surface) ∈ A →
          π' z = π' w → z = w)
    {i : ℕ} (hi : i < 2 * C.sides)
    (harc : ∀ t ∈ Icc (C.corner i) (C.corner (i + 1)), C.param (circlePoint t) ∈ A)
    {t : ℝ} (ht : t ∈ Icc (C.corner i) (C.corner (i + 1)))
    (hne : C.param (circlePoint t) ≠ H.puncture)
    (hcorner : ∀ t, t = C.corner i ∨ t = C.corner (i + 1) →
      C.param (circlePoint t) ∈ x.1 \ y.1 ∪ y.1 \ x.1) :
    ∀ᶠ b in 𝓝 (C.param (circlePoint t)), b ∈ A → b ∈ C.param '' closedBall 0 1 →
      b ∈ (fun t => C.param (circlePoint t)) '' Icc (C.corner i) (C.corner (i + 1)) := by
  set g : ℝ → H.Surface := fun t => C.param (circlePoint t) with hg
  set a := g t
  by_cases htI : t ∈ Ioo (C.corner i) (C.corner (i + 1))
  · obtain ⟨γ, hγ, haγ, hev⟩ := hloc a (harc t ht) hne
    have hev' : ∀ᶠ r in 𝓝 t, r ∈ Ioo (C.corner i) (C.corner (i + 1)) ∧ g r ∈ range γ :=
      (eventually_mem_set.2 (isOpen_Ioo.mem_nhds htI)).and <| by
        filter_upwards [C.continuous_edge.continuousAt.eventually hev,
          isOpen_Ioo.mem_nhds htI] with r hr hrI
        exact hr (harc r (Ioo_subset_Icc_self hrI))
    obtain ⟨δ, hδ, hδs⟩ := nhds_basis_Ioo_pos t |>.eventually_iff.1 hev'
    have hsub : Icc (t - δ / 2) (t + δ / 2) ⊆ Icc (C.corner i) (C.corner (i + 1)) :=
      fun r hr => Ioo_subset_Icc_self (hδs ⟨by linarith [hr.1], by linarith [hr.2]⟩).1
    filter_upwards [hev, eventually_mem_image_of_injOn hγ (t := t) (a := t - δ / 2)
      (b := t + δ / 2) ⟨by linarith, by linarith⟩ C.continuous_edge.continuousOn
      ((C.injOn_edge hi).mono hsub)
      fun r hr => (hδs ⟨by linarith [hr.1], by linarith [hr.2]⟩).2] with b hb hb' hbA _
    exact image_mono hsub (hb' (hb hbA))
  -- at a corner the closed disc is in one quarter
  have hend : t = C.corner i ∨ t = C.corner (i + 1) := by
    simp only [mem_Ioo, not_and_or, not_lt] at htI
    rcases htI with h | h
    exacts [.inl (le_antisymm h ht.1), .inr (le_antisymm ht.2 h)]
  have hax : a ∈ H.alphaSet ∩ H.betaSet := by
    rcases hcorner t hend with h | h
    exacts [⟨(x.2.1 h.1).1.1, (x.2.1 h.1).2⟩, ⟨(y.2.1 h.1).1.1, (y.2.1 h.1).2⟩]
  obtain ⟨c, hc⟩ := AnalyticBorderedDiagram.exists_isCrossingChart H hax
  obtain ⟨j, hj⟩ := C.exists_quarter hn (hcorner t hend) hc
  -- the chart, read on the surface
  set O : Set H.Surface := Subtype.val '' c.source
  have hO : IsOpen O := isOpen_univ.isOpenMap_subtype_val _ c.open_source
  have hz0 : (0 : ℂ) ∈ c.target := by rw [hc.1]; exact mem_ball_self one_pos
  have haO : a ∈ O := ⟨c.symm 0, c.map_target hz0, hc.2.1⟩
  set rd : H.Surface → ℂ := fun b => c ⟨b, mem_univ b⟩
  have hrd : ∀ b ∈ O, rd b ∈ ball (0 : ℂ) 1 ∧ (c.symm (rd b) : H.Surface) = b := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hc.1 ▸ c.map_source hp, by rw [show rd p = c p from rfl, c.left_inv hp]⟩
  have hrdc : ContinuousOn rd O := by
    rintro _ ⟨p, hp, rfl⟩
    exact ((c.continuousAt hp).comp_of_eq
      (continuous_id.subtype_mk _).continuousAt rfl).continuousWithinAt
  have hrd0 : rd a = 0 := by
    show c ⟨a, mem_univ a⟩ = 0
    rw [show (⟨a, mem_univ a⟩ : (univ : Set H.Surface)) = c.symm 0 from Subtype.ext hc.2.1.symm,
      c.right_inv hz0]
  have hD : ∀ r, g r ∈ C.param '' closedBall 0 1 := fun r =>
    mem_image_of_mem _ (circlePoint_mem r)
  -- a short piece of the edge at the corner
  have hev : ∀ᶠ r in 𝓝 t, g r ∈ O := C.continuous_edge.continuousAt.eventually
    (eventually_mem_set.2 (hO.mem_nhds haO))
  obtain ⟨δ, hδ, hδs⟩ := nhds_basis_Ioo_pos t |>.eventually_iff.1 hev
  have hlt := C.corner_lt i hi
  obtain ⟨r₁, hr₁I, hr₁t, hr₁δ⟩ : ∃ r ∈ Icc (C.corner i) (C.corner (i + 1)),
      r ≠ t ∧ uIcc t r ⊆ Ioo (t - δ) (t + δ) := by
    rcases hend with h | h
    · refine ⟨min (t + δ / 2) (C.corner (i + 1)), ⟨le_min (by linarith) hlt.le, min_le_right _ _⟩,
        ne_of_gt (lt_min (by linarith) (by linarith)), ?_⟩
      rw [uIcc_of_le (le_min (by linarith) (by linarith))]
      exact Icc_subset_Ioo (by linarith) ((min_le_left _ _).trans_lt (by linarith))
    · refine ⟨max (t - δ / 2) (C.corner i), ⟨le_max_right _ _, max_le (by linarith) hlt.le⟩,
        ne_of_lt (max_lt (by linarith) (by linarith)), ?_⟩
      rw [uIcc_of_ge (max_le (by linarith) (by linarith))]
      exact Icc_subset_Ioo (lt_of_lt_of_le (by linarith) (le_max_left _ _)) (by linarith)
  have hr₁O : g r₁ ∈ O := hδs (hr₁δ right_mem_uIcc)
  have hrI : uIcc t r₁ ⊆ Icc (C.corner i) (C.corner (i + 1)) := uIcc_subset_Icc ht hr₁I
  obtain ⟨hz₁b, hz₁e⟩ := hrd _ hr₁O
  set z₁ := rd (g r₁)
  have hz₁A : (c.symm z₁ : H.Surface) ∈ A := by rw [hz₁e]; exact harc r₁ hr₁I
  have hz₁Q := hj z₁ hz₁b (by rw [hz₁e]; exact hD r₁)
  have hσ₁ := hquad j z₁ hz₁Q.1 hz₁Q.2
  have hπ₁ : 0 < σ j * π' z₁ := by
    refine lt_of_le_of_ne hσ₁ fun h0 => hr₁t ?_
    have h1 : π' z₁ = π' 0 := by
      rw [map_zero]
      rcases hσ j with h | h <;> rw [h] at h0 <;> linarith
    refine C.injOn_edge hi hr₁I ht ?_
    show g r₁ = a
    rw [← hz₁e, haxis a c hc z₁ hz₁b 0 (mem_ball_self one_pos) hz₁A
      (by rw [hc.2.1]; exact harc t ht) h1, hc.2.1]
  -- the axis in the quarter, near the corner, is on the piece
  have hnear : ∀ᶠ b in 𝓝 a, b ∈ O ∧ |π' (rd b)| < |π' z₁| := by
    refine (eventually_mem_set.2 (hO.mem_nhds haO)).and
      (((π'.continuous.abs).continuousAt.comp
        (hrdc.continuousAt (hO.mem_nhds haO))).eventually_lt continuousAt_const ?_)
    simp only [Function.comp_apply, hrd0, map_zero, abs_zero]
    exact abs_pos.2 fun h => by simp [h] at hπ₁
  filter_upwards [hnear] with b ⟨hbO, hb⟩ hbA hbD
  obtain ⟨hzb, hze⟩ := hrd b hbO
  set z := rd b
  have hzA : (c.symm z : H.Surface) ∈ A := by rwa [hze]
  have hzQ := hj z hzb (by rwa [hze])
  have hσz := hquad j z hzQ.1 hzQ.2
  have hk : ContinuousOn (fun r => π' (rd (g r))) (uIcc t r₁) :=
    π'.continuous.comp_continuousOn (hrdc.comp C.continuous_edge.continuousOn
      fun r hr => hδs (hr₁δ hr))
  have hzI : π' z ∈ uIcc (π' (rd (g t))) (π' (rd (g r₁))) := by
    rw [show rd (g t) = 0 from hrd0, map_zero]
    show π' z ∈ uIcc 0 (π' z₁)
    rw [mem_uIcc]
    rcases hσ j with h | h <;> rw [h] at hσz hπ₁
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hb
      exact .inl ⟨by linarith, hb.le⟩
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hb
      exact .inr ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hrz⟩ := intermediate_value_uIcc hk hzI
  refine ⟨r, hrI hr, ?_⟩
  obtain ⟨hrb, hre⟩ := hrd (g r) (hδs (hr₁δ hr))
  have heq := haxis a c hc (rd (g r)) hrb z hzb (by rw [hre]; exact harc r (hrI hr)) hzA
  show g r = b
  rw [← hre, heq hrz, hze]

/-- The corners are the points of one generator off the other. -/
theorem corner_mem {j : ℕ} (hj : j ≤ 2 * C.sides) :
    C.param (circlePoint (C.corner j)) ∈ x.1 \ y.1 ∪ y.1 \ x.1 := by
  rcases hj.lt_or_eq with hj | rfl
  · obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · exact .inl (C.bot_eq ▸ mem_image_of_mem _ (mem_Iio.2 (by omega)))
    · exact .inr (C.top_eq ▸ mem_image_of_mem _ (mem_Iio.2 (by omega)))
  · rw [C.corner_last, show circlePoint (C.corner 0 + 2 * π) = circlePoint (C.corner 0) by
      unfold circlePoint
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]]
    exact .inl (C.bot_eq ▸ mem_image_of_mem _ (mem_Iio.2 C.sides_pos))

/-- **The lower curves near a lower edge.**  Near a point of a lower edge other than the puncture
the lower curves in the closed disc are on the lower edges. -/
theorem eventually_mem_alphaEdges (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {a : H.Surface} (ha : a ∈ C.alphaEdges) (hne : a ≠ H.puncture) :
    ∀ᶠ b in 𝓝 a, b ∈ H.alphaSet → b ∈ C.param '' closedBall 0 1 → b ∈ C.alphaEdges := by
  obtain ⟨i, hi, t, ht, rfl⟩ : ∃ i < C.sides, ∃ t ∈ Icc (C.corner (2 * i)) (C.corner (2 * i + 1)),
      C.param (circlePoint t) = a := by
    simpa only [alphaEdges, mem_iUnion, mem_image, mem_Iio, exists_prop] using ha
  refine (C.eventually_mem_of_edge (π' := Complex.reCLM)
    (σ := fun j => (-1 : ℝ) ^ ((j.val + 1) / 2)) hn (fun p hp hpne => ?_)
    (fun j => neg_one_pow_eq_or ℝ _) (fun j z h _ => h) (fun p c hc z hz w hw hzA hwA e => ?_)
    (i := 2 * i) (by omega) (C.alpha_arc i hi) ht hne fun r hr => ?_).mono
      fun b hb hbA hbD => mem_biUnion (mem_Iio.2 hi) (hb hbA hbD)
  · obtain ⟨l, s, rfl⟩ := DomainFiniteness.exists_alphaCurve H hp hpne
    exact ⟨_, (DomainFiniteness.alphaCurve_spec H l).1, mem_range_self s,
      DomainFiniteness.eventually_mem_range_alphaCurve H hpne (mem_range_self s)⟩
  · exact Complex.ext e (((hc.2.2 z hz).1.1 hzA).trans ((hc.2.2 w hw).1.1 hwA).symm)
  · rcases hr with rfl | rfl <;> exact C.corner_mem (by omega)

/-- **The upper circles near an upper edge.**  Near a point of an upper edge the upper circles in
the closed disc are on the upper edges. -/
theorem eventually_mem_betaEdges (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {a : H.Surface} (ha : a ∈ C.betaEdges) :
    ∀ᶠ b in 𝓝 a, b ∈ H.betaSet → b ∈ C.param '' closedBall 0 1 → b ∈ C.betaEdges := by
  obtain ⟨i, hi, t, ht, rfl⟩ : ∃ i < C.sides,
      ∃ t ∈ Icc (C.corner (2 * i + 1)) (C.corner (2 * i + 2)), C.param (circlePoint t) = a := by
    simpa only [betaEdges, mem_iUnion, mem_image, mem_Iio, exists_prop] using ha
  refine (C.eventually_mem_of_edge (π' := Complex.imCLM)
    (σ := fun j => (-1 : ℝ) ^ (j.val / 2)) hn (fun p hp _ => ?_)
    (fun j => neg_one_pow_eq_or ℝ _) (fun j z _ h => h) (fun p c hc z hz w hw hzA hwA e => ?_)
    (i := 2 * i + 1) (by omega) (C.beta_arc i hi) ht (fun e => ?_) fun r hr => ?_).mono
      fun b hb hbA hbD => mem_biUnion (mem_Iio.2 hi) (hb hbA hbD)
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hp
    exact ⟨_, (H.circle_spec.1 l).1.isEmbedding, hl,
      DomainFiniteness.eventually_mem_range_beta H hl⟩
  · exact Complex.ext (((hc.2.2 z hz).2.1 hzA).trans ((hc.2.2 w hw).2.1 hwA).symm) e
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (C.beta_arc i hi t ht)
    exact disjoint_left.1 (H.circle_spec.1 l).2 (e ▸ hl) H.endChart_spec.1
  · rcases hr with rfl | rfl <;> exact C.corner_mem (by omega)

end Cell

end FloerTheory.BorderedNice
