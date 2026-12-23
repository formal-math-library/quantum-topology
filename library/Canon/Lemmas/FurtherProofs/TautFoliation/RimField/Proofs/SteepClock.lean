/-
A clock for all the flows that are steep in given charts and vertical in slabs.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.SteepChart
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Clock
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Settles

/-!
# A clock from steep charts

A three-manifold is covered by the inner parts of charts in which the vectors of a field of cones
are steep.  Each chart has a slab such that all vertical segments through it meet a given open set.
Then one function falls along the orbits of every flow in the cones that is vertical in the slabs,
as long as they do not meet the open set.

## Main definitions

* `RimField.IsGuided`: the fields in the cones that are vertical in the slabs.

## Main results

* `RimField.exists_clock`: the function;
* `RimField.exists_settles`: all the flows in the cones that are vertical in the slabs and have the
  same discs settle when they are changed near the discs.
-/

noncomputable section

open Set Filter Topology
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]

/-- In a chart an orbit is a curve whose velocity is the reading of the field. -/
theorem hasDerivAt_chart {φ : OpenPartialHomeomorph M Space}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {Y : M → Space} {ψ : ℝ → M → M}
    (hψ : IsFlowOf ψ Y) {x : M} {τ : ℝ} (hx : ψ τ x ∈ φ.source) :
    HasDerivAt (fun t => φ (ψ t x)) (differential (𝓡 3) (𝓡 3) φ (ψ τ x) (Y (ψ τ x))) τ := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => φ (ψ t x)) τ
      ((differential (𝓡 3) (𝓡 3) φ (ψ τ x)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (Y (ψ τ x)))) :=
    (((contMDiffAt_of_mem_maximalAtlas hφ hx).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp τ (hψ.isIntegralCurve x τ)).congr_mfderiv
        (ContinuousLinearMap.ext fun _ => rfl)
  have h' : HasFDerivAt (fun t => φ (ψ t x)) ((differential (𝓡 3) (𝓡 3) φ (ψ τ x)).comp
      (ContinuousLinearMap.toSpanSingleton ℝ (Y (ψ τ x)))) τ := hasMFDerivAt_iff_hasFDerivAt.1 h
  exact h'.hasDerivAt.congr_deriv (by simp)

/-- A function of the coordinates of a chart, cut off at five and continued by five outside a
box. -/
def chartWall (φ : OpenPartialHomeomorph M Space) (f : Space → ℝ) (x : M) : ℝ :=
  open Classical in
  if x ∈ φ.source ∧ |φ x 0| ≤ 3 ∧ |φ x 1| ≤ 3 ∧ |φ x 2| ≤ 4 then min 5 (f (φ x)) else 5

variable {φ : OpenPartialHomeomorph M Space} {f : Space → ℝ}

omit [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] in
theorem chartWall_le (x : M) : chartWall φ f x ≤ 5 := by
  unfold chartWall
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

omit [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] in
theorem continuous_chartWall [T2Space M] (hf : Continuous f)
    (hsub : {y | |y 0| ≤ 3 ∧ |y 1| ≤ 3 ∧ |y 2| ≤ 4} ⊆ φ.target)
    (h : ∀ y : Space, |y 0| ≤ 3 → |y 1| ≤ 3 → |y 2| ≤ 4 → f y < 5 →
      |y 0| < 3 / 2 ∧ |y 1| < 3 / 2 ∧ y 2 ∈ Ioo (-2) 3) : Continuous (chartWall φ f) := by
  have hc : ∀ l, Continuous fun y : Space => |y l| := fun l => by fun_prop
  set K : Set Space := {y | |y 0| ≤ 2 ∧ |y 1| ≤ 2 ∧ |y 2| ≤ 3}
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : Space) 5).of_isClosed_subset
      ((isClosed_le (hc 0) continuous_const).inter ((isClosed_le (hc 1) continuous_const).inter
        (isClosed_le (hc 2) continuous_const))) fun y hy => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2), hy.1, hy.2.1, hy.2.2]
  have hKt : K ⊆ φ.target := fun y hy => hsub ⟨hy.1.trans (by norm_num), hy.2.1.trans (by norm_num),
    hy.2.2.trans (by norm_num)⟩
  have hKc : IsClosed (φ.symm '' K) :=
    (hK.image_of_continuousOn (φ.continuousOn_symm.mono hKt)).isClosed
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ φ.symm '' K
  · obtain ⟨y, hy, rfl⟩ := hx
    have hs := φ.map_target (hKt hy)
    have hcφ : ∀ l, ContinuousAt (fun z => |φ z l|) (φ.symm y) := fun l =>
      (hc l).continuousAt.comp (φ.continuousAt hs)
    have h1 : ∀ (l : Fin 3) (r : ℝ), |y l| < r → ∀ᶠ z in 𝓝 (φ.symm y), |φ z l| ≤ r := fun l r hr =>
      ((hcφ l).eventually_lt continuousAt_const (by rwa [φ.right_inv (hKt hy)])).mono
        fun z hz => hz.le
    have h2 : ContinuousAt (fun z => min 5 (f (φ z))) (φ.symm y) :=
      continuousAt_const.min (hf.continuousAt.comp (φ.continuousAt hs))
    refine h2.congr ?_
    filter_upwards [φ.open_source.mem_nhds hs, h1 0 3 (hy.1.trans_lt (by norm_num)),
      h1 1 3 (hy.2.1.trans_lt (by norm_num)), h1 2 4 (hy.2.2.trans_lt (by norm_num))]
      with z hz h0 h1 h2
    rw [chartWall, if_pos ⟨hz, h0, h1, h2⟩]
  · refine (continuousAt_const (y := (5 : ℝ))).congr ?_
    filter_upwards [hKc.isOpen_compl.mem_nhds hx] with z hz
    rw [chartWall]
    split_ifs with h1
    · refine (min_eq_left ?_).symm
      by_contra! h2
      have h3 := h _ h1.2.1 h1.2.2.1 h1.2.2.2 h2
      exact hz ⟨φ z, ⟨by linarith, by linarith, abs_le.2 ⟨by linarith [h3.2.2.1], h3.2.2.2.le⟩⟩,
        φ.left_inv h1.1⟩
    · rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : M → Space}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {e : M → E} {c : ℝ}

/-- A field of nonzero vectors in the cones that is parallel to `X` in the slabs of given charts. -/
structure IsGuided (X : M → Space) (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (e : M → E) (c : ℝ) {n : ℕ} (φ : Fin n → OpenPartialHomeomorph M Space) (a b : Fin n → ℝ)
    (Y : M → Space) : Prop where
  ne_zero : ∀ x, Y x ≠ 0
  mem_coneAt : ∀ x, Y x ∈ coneAt α e c x
  exists_smul : ∀ i, ∀ x ∈ (φ i).source, |φ i x 0| < 3 / 2 → |φ i x 1| < 3 / 2 →
    φ i x 2 ∈ Ioo (a i) (b i) → ∃ k : ℝ, Y x = k • X x

/-- The wall over a steep chart falls along the orbits that are off an open set. -/
theorem IsGuided.eventually_lt {n : ℕ} {φ : Fin n → OpenPartialHomeomorph M Space}
    {a b : Fin n → ℝ} {Y : M → Space} (hY : IsGuided X α e c φ a b Y) {i : Fin n}
    (hφ : IsSteepChart X α e c (φ i)) {L : ℝ} {ρ : Space → ℝ} (hρ : Continuous ρ) (hL : 0 ≤ L)
    {U : Set M} (hρU : ∀ x ∈ (φ i).source, x ∉ U → ρ (φ i x) = 0)
    (hw : ∀ y : Space, |y 0| ≤ 3 → |y 1| ≤ 3 → |y 2| ≤ 4 → wall L (a i) (b i) ρ y < 5 →
      |y 0| < 3 / 2 ∧ |y 1| < 3 / 2 ∧ y 2 ∈ Ioo (-2) (b i)) (hb : b i < 3) {ψ : ℝ → M → M}
    (hψ : IsFlowOf ψ Y) {x : M} (hx : ∀ᶠ τ in 𝓝[≥] 0, ψ τ x ∉ U)
    (h5 : chartWall (φ i) (wall L (a i) (b i) ρ) x < 5) : ∀ᶠ τ in 𝓝[>] 0,
      chartWall (φ i) (wall L (a i) (b i) ρ) (ψ τ x) <
        chartWall (φ i) (wall L (a i) (b i) ρ) x := by
  have hbox : x ∈ (φ i).source ∧ |φ i x 0| ≤ 3 ∧ |φ i x 1| ≤ 3 ∧ |φ i x 2| ≤ 4 := by
    by_contra h
    rw [chartWall, if_neg h] at h5
    exact lt_irrefl _ h5
  have hval : chartWall (φ i) (wall L (a i) (b i) ρ) x = wall L (a i) (b i) ρ (φ i x) := by
    rw [chartWall, if_pos hbox] at h5 ⊢
    exact min_eq_right ((min_lt_iff.1 h5).resolve_left (lt_irrefl _)).le
  obtain ⟨h0, h1, h2⟩ := hw _ hbox.2.1 hbox.2.2.1 hbox.2.2.2 (hval ▸ h5)
  set c : ℝ → Space := fun τ => φ i (ψ τ x)
  have hc0 : c 0 = φ i x := congrArg (φ i) (hψ.map_zero x)
  have hcont : Continuous fun τ => ψ τ x :=
    hψ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hsrc : ∀ᶠ τ in 𝓝 0, ψ τ x ∈ (φ i).source :=
    hcont.continuousAt.eventually_mem ((φ i).open_source.mem_nhds (by
      rw [hψ.map_zero]
      exact hbox.1))
  have hlt : ∀ (j : Fin 3) (r : ℝ), |φ i x j| < r → ∀ᶠ τ in 𝓝 0, |c τ j| < r := fun j r hr => by
    have h3 : ContinuousAt (fun τ => |c τ j|) 0 :=
      (by fun_prop : Continuous fun y : Space => |y j|).continuousAt.comp
        (((φ i).continuousAt (by rw [hψ.map_zero]; exact hbox.1)).comp hcont.continuousAt)
    exact h3.eventually_lt continuousAt_const (by rwa [hc0])
  have h4 : ∀ᶠ τ in 𝓝[>] 0, wall L (a i) (b i) ρ (c τ) < wall L (a i) (b i) ρ (c 0) := by
    refine eventually_wall_lt hL hρ (u := fun τ =>
      differential (𝓡 3) (𝓡 3) (φ i) (ψ τ x) (Y (ψ τ x))) ?_ ?_ ?_ ?_ (hc0 ▸ h2.2)
    · filter_upwards [hsrc] with τ hτ using hasDerivAt_chart hφ.mem_maximalAtlas hψ hτ
    · filter_upwards [hsrc] with τ hτ
      obtain ⟨u, hu⟩ : ∃ u : Space, u = differential (𝓡 3) (𝓡 3) (φ i) (ψ τ x) (Y (ψ τ x)) :=
        ⟨_, rfl⟩
      obtain ⟨h3, h4⟩ := hφ.steep _ hτ _ (hY.mem_coneAt _) u hu
      rw [← hu]
      refine ⟨?_, h3, h4⟩
      by_contra! h5
      have h6 : u = 0 := by
        have g0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg (u 0)))
        have g1 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg (u 1)))
        ext l
        fin_cases l
        · exact g0
        · exact g1
        · exact le_antisymm h5 ((mul_nonneg (by norm_num) (abs_nonneg _)).trans h3)
      exact hY.ne_zero (ψ τ x) (by
        rw [← mfderiv_symm_differential hφ.mem_maximalAtlas hτ (Y (ψ τ x)), ← hu, h6, map_zero])
    · filter_upwards [hsrc, hlt 0 _ h0, hlt 1 _ h1] with τ hτ h3 h4 h5
      obtain ⟨k, hk⟩ := hY.exists_smul i _ hτ h3 h4 h5
      obtain ⟨l, -, hl⟩ := hφ.exists_vertical
      have h6 : differential (𝓡 3) (𝓡 3) (φ i) (ψ τ x) (X (ψ τ x)) = EuclideanSpace.single 2 l :=
        hl _ hτ
      rw [hk, map_smul, h6]
      simp
    · filter_upwards [hx, mem_nhdsWithin_of_mem_nhds hsrc] with τ hτ hs using hρU _ hs hτ
  filter_upwards [h4, mem_nhdsWithin_of_mem_nhds hsrc,
    mem_nhdsWithin_of_mem_nhds (hlt 0 3 (h0.trans (by norm_num))),
    mem_nhdsWithin_of_mem_nhds (hlt 1 3 (h1.trans (by norm_num))),
    mem_nhdsWithin_of_mem_nhds (hlt 2 4 (abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩))]
    with τ h3 hs g0 g1 g2
  rw [hval, ← hc0]
  rw [chartWall, if_pos ⟨hs, g0.le, g1.le, g2.le⟩]
  exact (min_le_right _ _).trans_lt h3

variable {n : ℕ} {φ : Fin n → OpenPartialHomeomorph M Space} {a b : Fin n → ℝ} [T2Space M]

/-- **One function falls along the orbits of every guided flow** as long as they do not meet an open
set that all vertical segments through the slabs meet. -/
theorem exists_clock (hφ : ∀ i, IsSteepChart X α e c (φ i))
    (hcov : ∀ x, ∃ i, x ∈ (φ i).source ∧ ∀ j, |φ i x j| < 1) (ha : ∀ i, 2 < a i)
    (hab : ∀ i, a i < b i) (hb : ∀ i, b i < 3) {U : Set M} (hU : IsOpen U)
    (hit : ∀ i, ∀ p q : ℝ, |p| < 2 → |q| < 2 → ∃ s ∈ Ioo (a i) (b i), (φ i).symm !₂[p, q, s] ∈ U) :
    ∃ G : M → ℝ, Continuous G ∧ ∀ (Y : M → Space) (ψ : ℝ → M → M), IsFlowOf ψ Y →
      IsGuided X α e c φ a b Y → ∀ x t, 0 < t → (∀ s ∈ Icc 0 t, ψ s x ∉ U) → G (ψ t x) < G x := by
  have hbump : ∀ i, ∃ ρ : Space → ℝ, Continuous ρ ∧ (∀ y, 0 ≤ ρ y) ∧
      Function.support ρ = (φ i).target ∩ (φ i).symm ⁻¹' U := fun i => by
    obtain ⟨ρ, hρ, hρc, hρ0⟩ := ((φ i).isOpen_inter_preimage_symm hU).exists_contDiff_support_eq
      (n := 0)
    exact ⟨ρ, hρc.continuous, fun y => (hρ0 (mem_range_self y)).1, hρ⟩
  choose ρ hρ hρ0 hρU using hbump
  have hwall : ∀ i, ∃ L, 0 ≤ L ∧ ∀ y : Space, |y 0| ≤ 3 → |y 1| ≤ 3 → |y 2| ≤ 4 →
      wall L (a i) (b i) (ρ i) y < 5 → |y 0| < 3 / 2 ∧ |y 1| < 3 / 2 ∧ y 2 ∈ Ioo (-2) (b i) :=
    fun i => exists_forall_wall (hρ i) (hρ0 i) (ha i) (hab i) (hb i) fun p q hp hq => by
      obtain ⟨s, hs, hsU⟩ := hit i p q hp hq
      refine ⟨s, hs, (hρ0 i _).lt_of_ne' ?_⟩
      have h1 : (!₂[p, q, s] : Space) ∈ Function.support (ρ i) := by
        rw [hρU]
        refine ⟨(hφ i).subset_target ⟨?_, ?_, ?_⟩, hsU⟩
        · exact hp.le.trans (by norm_num)
        · exact hq.le.trans (by norm_num)
        · show |s| ≤ 4
          exact abs_le.2 ⟨by linarith [ha i, hs.1], by linarith [hb i, hs.2]⟩
      exact h1
  choose L hL hw using hwall
  set g : Fin n → M → ℝ := fun i => chartWall (φ i) (wall (L i) (a i) (b i) (ρ i))
  have hg : ∀ i, Continuous (g i) := fun i => continuous_chartWall
    (continuous_wall _ _ _ (hρ i)) (hφ i).subset_target fun y h0 h1 h2 hy => by
      obtain ⟨h3, h4, h5⟩ := hw i y h0 h1 h2 hy
      exact ⟨h3, h4, h5.1, h5.2.trans (hb i)⟩
  have hG : Continuous fun x => ∑ i, g i x := continuous_finsetSum _ fun i _ => hg i
  refine ⟨fun x => ∑ i, g i x, hG, fun Y ψ hψ hY x t ht hx => ?_⟩
  have hcont : Continuous fun s => ∑ i, g i (ψ s x) :=
    hG.comp (hψ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
  -- the function falls after each time
  have hloc : ∀ s ∈ Ico 0 t, ∀ᶠ τ in 𝓝[>] 0, ∑ i, g i (ψ (s + τ) x) < ∑ i, g i (ψ s x) :=
    fun s hs => by
    have hU' : ∀ᶠ τ in 𝓝[≥] 0, ψ τ (ψ s x) ∉ U := by
      filter_upwards [Ico_mem_nhdsGE (sub_pos.2 hs.2)] with τ hτ
      rw [← hψ.map_add]
      exact hx _ ⟨add_nonneg hτ.1 hs.1, by linarith [hτ.2]⟩
    have h1 : ∀ i, ∀ᶠ τ in 𝓝[>] 0, g i (ψ τ (ψ s x)) ≤ g i (ψ s x) ∧
        (g i (ψ s x) < 5 → g i (ψ τ (ψ s x)) < g i (ψ s x)) := fun i => by
      rcases (chartWall_le (φ := φ i) (f := wall (L i) (a i) (b i) (ρ i)) (ψ s x)).eq_or_lt
        with h | h
      · refine .of_forall fun τ => ⟨(chartWall_le _).trans_eq h.symm, fun h' => absurd h h'.ne⟩
      · filter_upwards [hY.eventually_lt (hφ i) (hρ i) (hL i) (U := U) (fun y hy hyU => by
          by_contra hne
          have h2 : φ i y ∈ Function.support (ρ i) := hne
          rw [hρU] at h2
          exact hyU ((φ i).left_inv hy ▸ h2.2)) (hw i) (hb i) hψ hU' h] with τ hτ using
            ⟨hτ.le, fun _ => hτ⟩
    obtain ⟨i, hi, hi1⟩ := hcov (ψ s x)
    filter_upwards [eventually_all.2 h1] with τ hτ
    rw [add_comm, hψ.map_add]
    refine Finset.sum_lt_sum (fun j _ => (hτ j).1) ⟨i, Finset.mem_univ i, (hτ i).2 ?_⟩
    have h2 : g i (ψ s x) = min 5 (wall (L i) (a i) (b i) (ρ i) (φ i (ψ s x))) := if_pos
      ⟨hi, (hi1 0).le.trans (by norm_num), (hi1 1).le.trans (by norm_num),
        (hi1 2).le.trans (by norm_num)⟩
    rw [h2]
    exact (min_le_right _ _).trans_lt ((wall_lt (ha i) (hb i) hi1).trans (by norm_num))
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht.le) hcont.continuousOn
  have hst : s = t := by
    by_contra hne
    have h1 := hs.2.lt_of_ne hne
    obtain ⟨τ, hτ, hτt⟩ := ((hloc s ⟨hs.1, h1⟩).and (Ioo_mem_nhdsGT (sub_pos.2 h1))).exists
    exact hτ.not_ge (hmin ⟨add_nonneg hs.1 hτt.1.le, by linarith [hτt.2]⟩)
  obtain ⟨τ, hτ, hτt⟩ := ((hloc 0 ⟨le_rfl, ht⟩).and (Ioo_mem_nhdsGT ht)).exists
  rw [zero_add, hψ.map_zero] at hτ
  exact (hst ▸ hmin ⟨hτt.1.le, hτt.2.le⟩).trans_lt hτ

/-- **All the guided flows with the same discs settle** when they are changed near the discs, if the
arcs between the zeros on the rims are short; how short does not depend on the flow. -/
theorem exists_settles [CompactSpace M] (hφ : ∀ i, IsSteepChart X α e c (φ i))
    (hcov : ∀ x, ∃ i, x ∈ (φ i).source ∧ ∀ j, |φ i x j| < 1) (ha : ∀ i, 2 < a i)
    (hab : ∀ i, a i < b i) (hb : ∀ i, b i < 3) {N : ℕ} {χ : Fin N → OpenPartialHomeomorph M Space}
    {δ : ℝ} (hit : ∀ i, ∀ p q : ℝ, |p| < 2 → |q| < 2 →
      ∃ s ∈ Ioo (a i) (b i), (φ i).symm !₂[p, q, s] ∈ lenses χ δ) :
    ∃ r > 0, ∀ B : FlowBoxes M N, B.chart = χ → B.halfHeight = δ →
      IsGuided X α e c φ a b B.field →
        (∀ i w, ‖w‖ = 1 → arc (B.turning i) w ⊆ Metric.ball w r) →
          B.Settles ∧ B.reverse.Settles := by
  obtain ⟨G, hG, h⟩ := exists_clock hφ hcov ha hab hb (isOpen_lenses χ δ) hit
  have hclock : ∀ D : FlowDiscs M N, D.chart = χ → D.halfHeight = δ →
      IsGuided X α e c φ a b D.field → D.IsClock G := by
    rintro D rfl rfl hD
    exact ⟨hG, h D.field D.flow D.isFlow hD⟩
  by_cases hD : ∃ D : FlowDiscs M N, D.chart = χ ∧ D.halfHeight = δ ∧
      IsGuided X α e c φ a b D.field
  · obtain ⟨D, hχ, hδ, hD⟩ := hD
    obtain ⟨r, hr, h1⟩ := (hclock D hχ hδ hD).exists_settles
    exact ⟨r, hr, fun B hBχ hBδ hB => h1 B (hBχ.trans hχ.symm) (hBδ.trans hδ.symm)
      (hclock B.toFlowDiscs hBχ hBδ hB)⟩
  · exact ⟨1, one_pos, fun B hBχ hBδ hB => absurd ⟨B.toFlowDiscs, hBχ, hBδ, hB⟩ hD⟩

end FurtherProofs.TautFoliation.RimField

end
