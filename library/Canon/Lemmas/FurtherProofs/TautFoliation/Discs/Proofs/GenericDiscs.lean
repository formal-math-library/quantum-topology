/-
Small discs in general position across a flow.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Discs.Proofs.SmallDiscs
import Canon.Lemmas.FurtherProofs.TautFoliation.Discs.Proofs.SteepHits
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.TurningExists

/-!
# Small discs in general position

Every orbit of a flow soon meets small discs across it whose radii are such that the orbits over the
roots of unity on the rims do not soon come back to a rim.  If the model that is put in the place of
the discs turns many times, then all the guided flows with these discs settle.

## Main definitions

* `RimField.FlowDiscs.HasHits`: every orbit comes to the inside of a disc, in both directions.

## Main results

* `FurtherProofs.TautFoliation.exists_genericDiscs`: the discs;
* `FurtherProofs.TautFoliation.IsSmallDiscs.exists_balls`: balls about small discs;
* `FurtherProofs.TautFoliation.exists_forall_eventually_settles`: the flows settle.
-/

noncomputable section

open Set Filter Topology
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

open RimField

theorem norm_eq_one_of_pow_eq {w : ℂ} {m : ℕ} (hm : m ≠ 0) (h : w ^ m = 1 ∨ w ^ m = -1) :
    ‖w‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 ?_
  rw [← norm_pow]
  rcases h with h | h <;> simp [h]

section Discs

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {D : FlowDiscs M N} {i : Fin N}

/-- The points near the centre of a disc are inside it for all radii. -/
theorem RimField.FlowDiscs.mem_openDisc_withRadii {s : Fin N → ℝ}
    (hs : ∀ i, s i ∈ Ioo (1 / 2) 1) {x : M} (hx : x ∈ (D.chart i).source)
    (h : D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2 ≤ (1 / 4) ^ 2) (h2 : D.chart i x 2 = 0) :
    x ∈ (D.withRadii s hs).openDisc i := by
  refine ⟨hx, ?_, h2⟩
  have h1 : (s i)⁻¹ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (by linarith [(hs i).1])) (by
    rw [inv_le_comm₀ (by linarith [(hs i).1]) two_pos]
    linarith [(hs i).1]) 2
  calc ((s i)⁻¹ * D.chart i x 0) ^ 2 + ((s i)⁻¹ * D.chart i x 1) ^ 2
      = (s i)⁻¹ ^ 2 * (D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2) := by ring
    _ ≤ 2 ^ 2 * (1 / 4) ^ 2 := mul_le_mul h1 h (by positivity) (by positivity)
    _ < 1 := by norm_num

/-- Balls about small discs: each contains all points near one chart. -/
theorem IsSmallDiscs.exists_balls {o : Manifold.Orientation (𝓡 3) M} {e : M → E} {L τ r C C' : ℝ}
    (h : IsSmallDiscs o e L τ r D) (he : Continuous e) (hC : 0 < C * r)
    (hfar : ∀ i j, i ≠ j → ∀ x ∈ (D.chart i).source, ∀ y ∈ (D.chart j).source,
      (C' + 2 * (C + L)) * r ≤ dist (e x) (e y)) :
    ∃ S : Fin N → Set M, (∀ i, IsClosed (S i)) ∧
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, dist (e x) (e y) ≤ 2 * (C + L) * r) ∧
      (∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, C' * r ≤ dist (e x) (e y)) ∧
      (∀ i, ∀ x ∈ (D.chart i).source, ∀ y, dist (e y) (e x) < C * r → y ∈ S i) ∧
      ∀ i, (D.chart i).source ⊆ S i := by
  have hcenter : ∀ i, (D.chart i).symm 0 ∈ (D.chart i).source := fun i =>
    (D.chart i).map_target (D.disc_subset i ⟨by simp, by simp [D.halfHeight_pos.le]⟩)
  have hnear : ∀ i, ∀ x ∈ (D.chart i).source, ∀ y, dist (e y) (e x) < C * r →
      dist (e y) (e ((D.chart i).symm 0)) ≤ (C + L) * r := fun i x hx y hy => by
    have h1 := h.dist_le i x hx _ (hcenter i)
    linarith [dist_triangle (e y) (e x) (e ((D.chart i).symm 0))]
  refine ⟨fun i => {x | dist (e x) (e ((D.chart i).symm 0)) ≤ (C + L) * r}, fun i =>
    isClosed_le (he.dist continuous_const) continuous_const, fun i x hx y hy => ?_,
    fun i j hij x hx y hy => ?_, hnear, fun i x hx => hnear i x hx x (by rwa [dist_self])⟩
  · rw [mem_ofPred_eq] at hx hy
    linarith [dist_triangle_right (e x) (e y) (e ((D.chart i).symm 0))]
  · rw [mem_ofPred_eq] at hx hy
    have h1 := hfar i j hij _ (hcenter i) _ (hcenter j)
    have h2 := dist_triangle4_right (e ((D.chart i).symm 0)) (e ((D.chart j).symm 0)) (e x) (e y)
    rw [dist_comm _ (e x), dist_comm _ (e y)] at h2
    linarith

end Discs

section Hits

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  {D : FlowDiscs M N}

/-- Every orbit comes to the inside of a disc, in both directions of time. -/
def RimField.FlowDiscs.HasHits (D : FlowDiscs M N) : Prop := ∀ x,
  (∃ t ≥ 0, ∃ i, D.flow t x ∈ D.openDisc i) ∧ ∃ t ≤ 0, ∃ i, D.flow t x ∈ D.openDisc i

variable [T2Space M]

/-- A point of the lenses is above or below the inside of a disc, in the same lens. -/
theorem RimField.FlowDiscs.exists_flow_mem_of_mem_lens {x : M} (hx : x ∈ D.lens) :
    ∃ u, (∃ i, D.flow u x ∈ D.openDisc i) ∧ (∀ s ∈ uIcc 0 u, D.flow s x ∈ D.lens) ∧
      ∃ v ≥ 0, D.flow v x ∉ D.lens := by
  have hδ := D.halfHeight_pos
  obtain ⟨i, hi, h⟩ := mem_iUnion.1 hx
  set q := D.chart i x
  have h0 : 0 ≤ (2 / D.halfHeight * q 2) ^ 2 := sq_nonneg _
  have h2 : |q 2| ≤ D.halfHeight / 2 := by
    have h1 : |2 / D.halfHeight * q 2| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_one hδ] at h1
    linarith
  have hq := abs_le.1 h2
  have hflow {s : ℝ} (hs : |q 2 + s| ≤ D.halfHeight) := FlowDiscs.chart_flow hi
    (by nlinarith : q 0 ^ 2 + q 1 ^ 2 ≤ 4) (by linarith) hs
  refine ⟨-q 2, ⟨i, ?_⟩, fun s hs => ?_, D.halfHeight / 2 - q 2, by linarith, fun hl => ?_⟩
  · obtain ⟨h3, h4⟩ := hflow (s := -q 2) (by simpa using hδ.le)
    refine ⟨h3, ?_, ?_⟩
    · rw [h4]
      simpa using by linarith
    · rw [h4]
      simp [q]
  · have hs1 : |q 2 + s| ≤ |q 2| := by
      rcases le_total 0 (q 2) with h5 | h5
      · rw [uIcc_of_ge (by linarith)] at hs
        rw [abs_of_nonneg h5, abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.2]
      · rw [uIcc_of_le (by linarith)] at hs
        rw [abs_of_nonpos h5, abs_of_nonpos (by linarith [hs.2])]
        linarith [hs.1]
    obtain ⟨h3, h4⟩ := hflow (s := s) (by linarith)
    refine mem_iUnion.2 ⟨i, h3, ?_⟩
    have h5 : (2 / D.halfHeight * (q 2 + s)) ^ 2 ≤ (2 / D.halfHeight * q 2) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.2 hs1) (sq_nonneg _)
    rw [h4]
    simpa using by linarith
  · obtain ⟨h3, h4⟩ := hflow (s := D.halfHeight / 2 - q 2)
      (by rw [add_sub_cancel, abs_of_pos (by linarith)]; linarith)
    obtain ⟨j, hj, h5⟩ := mem_iUnion.1 hl
    obtain rfl : j = i := by_contra fun hne => disjoint_left.1 (D.disjoint hne) hj h3
    rw [h4] at h5
    have h6 : 2 / D.halfHeight * (D.halfHeight / 2) = 1 := by field_simp
    simp [q, h6] at h5
    nlinarith [sq_nonneg (D.chart j x 0), sq_nonneg (D.chart j x 1)]

/-- **Every orbit comes to the inside of a disc** if there is a clock. -/
theorem RimField.FlowDiscs.IsClock.exists_flow_mem_openDisc [CompactSpace M] {G : M → ℝ}
    (h : D.IsClock G) (x : M) : ∃ t ≥ 0, ∃ i, D.flow t x ∈ D.openDisc i := by
  obtain ⟨v, hv, hx⟩ : ∃ v ≥ 0, D.flow v x ∉ D.lens := by
    by_cases hx : x ∈ D.lens
    · exact (FlowDiscs.exists_flow_mem_of_mem_lens hx).choose_spec.2.2
    · exact ⟨0, le_rfl, by rwa [D.isFlow.map_zero]⟩
  obtain ⟨t, ht, htx⟩ := h.exists_hit (D.flow v x)
  obtain ⟨u, ⟨i, hi⟩, hu, -⟩ := FlowDiscs.exists_flow_mem_of_mem_lens htx
  have htu : 0 ≤ t + u := by
    by_contra! hlt
    refine hx ?_
    have h1 := hu (-t) (by rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith, by linarith⟩)
    rwa [← D.isFlow.map_add, neg_add_cancel, D.isFlow.map_zero] at h1
  refine ⟨u + (t + v), by linarith, i, ?_⟩
  rwa [D.isFlow.map_add, D.isFlow.map_add]

/-- If there is a clock, then this holds in both directions. -/
theorem RimField.FlowDiscs.IsClock.hasHits [CompactSpace M] {G : M → ℝ} (h : D.IsClock G) :
    D.HasHits := fun x => by
  refine ⟨h.exists_flow_mem_openDisc x, ?_⟩
  obtain ⟨t, ht, i, hi⟩ := h.reverse.exists_flow_mem_openDisc x
  exact ⟨-t, neg_nonpos.2 ht, i, D.openDisc_reverse ▸ hi⟩

end Hits

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Small discs that every orbit soon meets, such that the orbits over the roots of unity on the
rims do not soon meet a rim. -/
theorem exists_genericDiscs (o : Manifold.Orientation (𝓡 3) M) {X : M → Space} {φ : ℝ → M → M}
    (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hX0 : ∀ x, X x ≠ 0) {e : M → E} (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hei : Function.Injective e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) :
    ∃ L > 0, ∃ τ₀ > 0, ∀ C > 0, ∀ τ > 0, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      ∃ (N : ℕ) (D : FlowDiscs M N), D.field = X ∧ D.flow = φ ∧ IsSmallDiscs o e L τ₀ r D ∧
        (∀ i j, i ≠ j → ∀ x ∈ (D.chart i).source, ∀ y ∈ (D.chart j).source,
          C * r ≤ dist (e x) (e y)) ∧
        (∀ x, ∃ t ∈ Icc 0 τ, ∃ i, D.flow t x ∈ D.openDisc i) ∧
        ∀ m : ℕ, m ≠ 0 → ∀ i, ∀ w : ℂ, w ^ m = 1 ∨ w ^ m = -1 → ∀ t, |t| ≤ τ₀ → ∀ j,
          D.flow t (D.planePoint i w) ∈ D.disc j →
            t = 0 ∨ D.flow t (D.planePoint i w) ∈ D.openDisc j := by
  obtain ⟨L, hL, τ₀, hτ₀, h⟩ := exists_smallDiscs o hφ hX hX0 he hei hed
  refine ⟨L, hL, τ₀, hτ₀, fun C hC τ hτ => ?_⟩
  obtain ⟨r₀, hr₀, h⟩ := h C hC τ hτ (1 / 4) (by norm_num)
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨N, D, hfield, hflow, hsmall, hfar, hit⟩ := h r hr
  obtain ⟨s, hs, hgen⟩ := D.exists_radii (τ := τ₀) (fun i x hx t ht hxt => by
    rw [hsmall.chart_flow i x hx t ht hxt]
    simp) (W := ⋃ m : {m : ℕ // m ≠ 0}, {w | w ^ (m : ℕ) = 1 ∨ w ^ (m : ℕ) = -1})
    (countable_iUnion fun m =>
      ((finite_setOf_pow_eq m.2 1).union (finite_setOf_pow_eq m.2 (-1))).countable) fun w hw => by
        obtain ⟨m, hm⟩ := mem_iUnion.1 hw
        exact norm_eq_one_of_pow_eq m.2 hm
  refine ⟨N, D.withRadii s hs, hfield, hflow, hsmall.withRadii hL.le hr.1.le hs, hfar, fun x => ?_,
    fun m hm i w hw => hgen i w (mem_iUnion.2 ⟨⟨m, hm⟩, hw⟩)⟩
  obtain ⟨t, ht, i, hi, h2, h1⟩ := hit x
  exact ⟨t, ht, i, hflow ▸ FlowDiscs.mem_openDisc_withRadii hs hi h1 h2⟩

variable {X : M → Space} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {e : M → E} {c : ℝ}
  {n : ℕ} {χ : Fin n → OpenPartialHomeomorph M Space} {a b : Fin n → ℝ}

/-- If every orbit of `X` soon meets the discs, then so do the orbits of the guided flows with these
discs, and they settle when they are changed near the discs, if the model turns many times. -/
theorem exists_forall_eventually_settles {φ : ℝ → M → M} (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hχ : ∀ i, IsSteepChart X α e c (χ i)) (hcov : ∀ x, ∃ i, x ∈ (χ i).source ∧ ∀ j, |χ i x j| < 1)
    (hab : ∀ i, 2 < a i ∧ a i < b i ∧ b i < 3) :
    ∃ τ₁ > 0, ∀ τ ≤ τ₁, ∀ (N : ℕ) (D : FlowDiscs M N),
      (∀ x, ∃ t ∈ Icc 0 τ, ∃ i, φ t x ∈ D.openDisc i) →
        (∀ F : FlowDiscs M N, F.chart = D.chart → F.halfHeight = D.halfHeight →
          IsGuided X α e c χ a b F.field → F.HasHits) ∧
        ∀ᶠ m : ℕ in atTop, ∀ B : FlowBoxes M N, B.chart = D.chart → B.halfHeight = D.halfHeight →
          IsGuided X α e c χ a b B.field → (∀ i, B.turning i = turningFunction m 1) →
            B.Settles ∧ B.reverse.Settles := by
  choose τ hτ h using fun i =>
    exists_forall_mem_lenses hφ hX (hχ i) (hab i).1 (hab i).2.1 (hab i).2.2
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t ≤ τ i := eventually_all.2 fun i => by
    filter_upwards [Ioo_mem_nhdsGT (hτ i)] with t ht using ht.2.le
  obtain ⟨τ₁, hτ₁, h0⟩ := (h3.and self_mem_nhdsWithin).exists
  refine ⟨τ₁, h0, fun t ht N D hit => ?_⟩
  replace h i := h i N D fun x => by
    obtain ⟨s, hs, hs1⟩ := hit x
    exact ⟨s, ⟨hs.1, hs.2.trans (ht.trans (hτ₁ i))⟩, hs1⟩
  obtain ⟨G, hG, hclock⟩ := exists_clock hχ hcov (fun i => (hab i).1) (fun i => (hab i).2.1)
    (fun i => (hab i).2.2) (isOpen_lenses D.chart D.halfHeight) h
  obtain ⟨ρ, hρ, hset⟩ := exists_settles hχ hcov (fun i => (hab i).1) (fun i => (hab i).2.1)
    (fun i => (hab i).2.2) h
  have hlim : Tendsto (fun m : ℕ => 2 * Real.pi / m) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine ⟨fun F hFc hFh hF => FlowDiscs.IsClock.hasHits (G := G) ⟨hG, ?_⟩, ?_⟩
  · rw [FlowDiscs.lens, hFc, hFh]
    exact hclock F.field F.flow F.isFlow hF
  filter_upwards [hlim.eventually_lt_const hρ, eventually_ne_atTop 0] with m hm hm0 B hBc hBh hB hBt
  refine hset B hBc hBh hB fun i w hw => ?_
  rw [hBt]
  exact (arc_turningFunction_subset hm0 norm_one hw).trans (Metric.closedBall_subset_ball hm)

end FurtherProofs.TautFoliation

end
