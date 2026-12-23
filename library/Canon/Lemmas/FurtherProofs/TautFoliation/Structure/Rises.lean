/-
Closed chains of rises over the leaves of a taut foliation that is the kernel of a Lipschitz form.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.TautFoliation.ClosedChains
import Canon.Lemmas.FurtherProofs.TautFoliation.ExactForm
import Canon.Lemmas.FurtherProofs.TautFoliation.LipschitzFoliation

/-!
# Closed chains of rises

Let a taut foliation be the kernel of a Lipschitz one-form `α`.  Near each point the points of the
higher leaves are reached by chains of rises: one goes along the leaf and slightly upwards, and then
along the line through the end point.  A closed transversal therefore gives a closed chain of rises
through every point.

## Main results

* `FurtherProofs.TautFoliation.transGen_isRise_self`
-/

open Set Filter Function Manifold Topology.Pseudogroup
open scoped ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

/-- A transitive relation between the times of an interval that holds between near times holds
between its end points. -/
theorem rel_of_near_Icc {R : ℝ → ℝ → Prop} (htr : ∀ a b c, R a b → R b c → R a c) {a b : ℝ}
    (hab : a < b) (hR : ∀ t ∈ Icc a b, ∃ δ > 0, ∀ x ∈ Icc a b ∩ Ioo (t - δ) (t + δ),
      ∀ y ∈ Icc a b ∩ Ioo (t - δ) (t + δ), x < y → R x y) : R a b := by
  refine (rel_of_near (R := fun x y => x < y ∧ (a ≤ x → y ≤ b → R x y))
    (fun x y z h1 h2 => ⟨h1.1.trans h2.1, fun hx hz => htr _ _ _ (h1.2 hx (h2.1.le.trans hz))
      (h2.2 (hx.trans h1.1.le) hz)⟩) (fun t => ?_) hab).2 le_rfl le_rfl
  by_cases ht : t ∈ Icc a b
  · obtain ⟨δ, hδ, h⟩ := hR t ht
    exact ⟨δ, hδ, fun x hx y hy hxy => ⟨hxy, fun h1 h2 => h x ⟨⟨h1, hxy.le.trans h2⟩, hx⟩ y
      ⟨⟨h1.trans hxy.le, h2⟩, hy⟩ hxy⟩⟩
  · obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 isClosed_Icc.isOpen_compl t ht
    refine ⟨δ, hδ, fun x hx y hy hxy => ⟨hxy, fun h1 h2 => (h ?_ ⟨h1, hxy.le.trans h2⟩).elim⟩⟩
    rwa [Real.ball_eq_Ioo]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {F : CodimensionFoliation 3 1 M} {S : Set (OpenPartialHomeomorph M (Plane × Line))}
  {Z : (x : M) → TangentSpace (𝓡 3) x} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The points from which a given point is reached by a chain of rises form an open set. -/
theorem eventually_transGen_isRise (hα : Manifold.ContinuousInCharts (𝓡 3) α) {x y : M}
    (h : Relation.TransGen (IsRise α) x y) :
    ∀ᶠ x' in 𝓝 x, Relation.TransGen (IsRise α) x' y := by
  obtain ⟨z, ⟨c, hx, hz, h⟩, hzy⟩ := Relation.TransGen.head'_iff.1 h
  obtain ⟨δ, hδ, C, -, hC, hCt, hp, hq, hpos⟩ := exists_thickening hα h
  filter_upwards [(isOpen_extChartAt_source c).mem_nhds hx,
    (continuousAt_extChartAt' hx).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)] with x' hx' hx''
  refine .head' ⟨c, hx', hz, fun w hw => ?_⟩ hzy
  have hw' : w ∈ C := hC.segment_subset (hp hx'') (hq (Metric.mem_ball_self hδ)) hw
  exact ⟨hCt hw', hpos w hw' _ hx'' _ (Metric.mem_ball_self hδ)⟩

/-- The reading of a one-form in a chart, on the velocity of a curve. -/
theorem formInChartB_deriv (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (c : M)
    {u : ℝ → Space3} {t : ℝ} (h1 : u t ∈ (extChartAt (𝓡 3) c).target)
    (h2 : DifferentiableAt ℝ u t) :
    (formInChartB (𝓡 3) c α (u t) fun _ => deriv u t) = α ((extChartAt (𝓡 3) c).symm (u t))
      fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => (extChartAt (𝓡 3) c).symm (u t)) t (1 : ℝ) := by
  have h4 : (extChartAt (𝓡 3) c).symm (u t) ∈ (chartAt Space3 c).source := by
    rw [← extChartAt_source (𝓡 3)]
    exact (extChartAt (𝓡 3) c).map_target h1
  have h5 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) h4
  rw [(extChartAt (𝓡 3) c).right_inv h1, ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h5
  have h6 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space3) u t
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv u t)) :=
    h2.hasDerivAt.hasFDerivAt.hasMFDerivAt
  have h7 := DFunLike.congr_fun (((((contMDiffOn_extChartAt_symm (n := 1) c).contMDiffAt
    ((isOpen_extChartAt_target c).mem_nhds h1)).mdifferentiableAt
      one_ne_zero).hasMFDerivAt.comp t h6).mfderiv) (1 : ℝ)
  refine congrArg (α _) (funext fun _ => ?_)
  refine Eq.trans ?_ h7.symm
  rw [← h5]
  exact (congrArg (mfderiv 𝓘(ℝ, Space3) (𝓡 3) (extChartAt (𝓡 3) c).symm (u t))
    (one_smul ℝ (deriv u t))).symm

/-- A curve in a chart on which the form is positive is a chain of rises. -/
theorem transGen_isRise_chart (hα : Manifold.ContinuousInCharts (𝓡 3) α) (c : M)
    {u : ℝ → Space3} {a b : ℝ} (hab : a < b)
    (hu : ∀ t ∈ Icc a b, u t ∈ (extChartAt (𝓡 3) c).target ∧ ContDiffAt ℝ 1 u t ∧
      0 < formInChartB (𝓡 3) c α (u t) fun _ => deriv u t) :
    Relation.TransGen (IsRise α) ((extChartAt (𝓡 3) c).symm (u a))
      ((extChartAt (𝓡 3) c).symm (u b)) :=
  transGen_isRise hα (γ := fun t => (extChartAt (𝓡 3) c).symm (u t)) hab
    (fun t ht => ((contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds (hu t ht).1)).comp t (hu t ht).2.1.contMDiffAt)
    fun t ht => (hu t ht).2.2.trans_eq
      (formInChartB_deriv α c (hu t ht).1 ((hu t ht).2.1.differentiableAt one_ne_zero))

/-- The form of a Lipschitz foliation is continuous. -/
theorem IsLipschitzFoliation.continuousInCharts (h : IsLipschitzFoliation S Z α) :
    Manifold.ContinuousInCharts (𝓡 3) α :=
  continuousInCharts_of_continuousAt fun x => by
    obtain ⟨K, U, hU, hL⟩ := h.isLipschitzAt x
    exact hL.continuousOn.continuousAt hU

/-- The distance of two points of the line. -/
theorem dist_line (c c' : Line) : dist c c' = |c 0 - c' 0| := by
  simp [EuclideanSpace.dist_eq, Real.sqrt_sq_eq_abs, Real.dist_eq]

/-- Along the lines of the atlas one rises. -/
theorem transGen_isRise_of_fst_eq [T2Space M] [CompactSpace M] (hS : IsFlowAtlas F S)
    (h : IsLipschitzFoliation S Z α) {φ : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S)
    {x y : M} (hx : x ∈ φ.source) (hy : y ∈ φ.source) (hxy : (φ x).1 = (φ y).1)
    (hlt : (φ x).2 0 < (φ y).2 0) : Relation.TransGen (IsRise α) x y := by
  obtain ⟨a, b, r, hr, hT⟩ := hS.target_eq φ hφ
  obtain ⟨Θ, hΘ, h0, hint, -⟩ := Manifold.exists_contMDiff_flow h.contMDiff isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => (hx (mem_univ x)).elim
  have e : ∀ c : Line, (!₂[c 0] : Line) = c := fun c => by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  have hmem : ∀ t ∈ Icc ((φ x).2 0) ((φ y).2 0), ((φ x).1, (!₂[t] : Line)) ∈ φ.target := by
    intro t ht
    have h1 := hT ▸ φ.map_source hx
    have h2 := hT ▸ φ.map_source hy
    rw [hT]
    refine ⟨h1.1, ?_⟩
    have h3 := Metric.mem_ball.1 h1.2
    have h4 := Metric.mem_ball.1 h2.2
    rw [dist_line, abs_lt] at h3 h4
    rw [Metric.mem_ball, dist_line, abs_lt]
    have : (!₂[t] : Line) 0 = t := rfl
    rw [this]
    constructor <;> linarith [ht.1, ht.2]
  have key : Relation.TransGen (IsRise α) (φ.symm ((φ x).1, !₂[(φ x).2 0]))
      (φ.symm ((φ x).1, !₂[(φ y).2 0])) := by
    refine rel_of_near_Icc (R := fun a b => Relation.TransGen (IsRise α)
      (φ.symm ((φ x).1, !₂[a])) (φ.symm ((φ x).1, !₂[b]))) (fun _ _ _ => .trans) hlt
      fun t ht => ?_
    set z := φ.symm ((φ x).1, !₂[t])
    have hz : z ∈ φ.source := φ.map_target (hmem t ht)
    have hφz : φ z = ((φ x).1, !₂[t]) := φ.right_inv (hmem t ht)
    -- the orbit through the point
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s => Θ s z :=
      hΘ.comp (contMDiff_id.prodMk contMDiff_const)
    have hd : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ s z) s (1 : ℝ) = Z (Θ s z) := fun s =>
      (DFunLike.congr_fun (hint z s).mfderiv (1 : ℝ)).trans (one_smul ℝ (Z (Θ s z)))
    obtain ⟨δ₁, hδ₁, hrise⟩ := exists_ball_isRise h.continuousInCharts (γ := fun s => Θ s z)
      (t := 0) ((hc 0).of_le (by simp)) (by
        rw [hd, h.apply_eq_one]
        exact one_pos)
    obtain ⟨δ₂, hδ₂, hmono⟩ := h.strictMonoOn_snd φ hφ (fun s => Θ s z) 0
      ((hint z).isMIntegralCurveAt 0) (by
        rw [h0]
        exact hz)
    obtain ⟨δ₃, hδ₃, hsrc⟩ := Metric.mem_nhds_iff.1 (hc.continuous.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds (show Θ 0 z ∈ φ.source by
        rw [h0]
        exact hz)))
    have hconst : ∀ s ∈ Metric.ball (0 : ℝ) δ₃, (φ (Θ s z)).1 = (φ x).1 := fun s hs => by
      have h1 : ∀ s ∈ Metric.ball (0 : ℝ) δ₃, HasDerivAt (fun s => (φ (Θ s z)).1) 0 s :=
        fun s hs => by
          have h2 := (((h.contMDiffOn_fst φ hφ).contMDiffAt
            (φ.open_source.mem_nhds (hsrc hs))).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
              ((hc s).mdifferentiableAt (by simp)).hasMFDerivAt
          have h3 : HasFDerivAt (fun s => (φ (Θ s z)).1) (show ℝ →L[ℝ] Plane from
              (mfderiv (𝓡 3) 𝓘(ℝ, Plane) (fun x => (φ x).1) (Θ s z)).comp
                (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ s z) s)) s := h2.hasFDerivAt
          exact h3.hasDerivAt.congr_deriv ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, Plane)
            (fun x => (φ x).1) (Θ s z)) (hd s)).trans (h.mfderiv_fst φ hφ _ (hsrc hs)))
      have h2 := Metric.isOpen_ball.is_const_of_deriv_eq_zero
        (convex_ball (0 : ℝ) δ₃).isPreconnected
        (fun s hs => (h1 s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (h1 s hs).deriv) hs (Metric.mem_ball_self hδ₃)
      beta_reduce at h2
      rw [h2, h0, hφz]
    -- nearby points of the line lie on the orbit
    obtain ⟨δ, hδ, hI⟩ : ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, s ∈ Metric.ball (0 : ℝ) δ₁ ∧
        s ∈ Ioo (0 - δ₂) (0 + δ₂) ∧ s ∈ Metric.ball (0 : ℝ) δ₃ := by
      have h1 := min_le_left δ₁ (min δ₂ δ₃)
      have h2 := (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃)
      have h3 := (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃)
      have h4 : 0 < min δ₁ (min δ₂ δ₃) := lt_min hδ₁ (lt_min hδ₂ hδ₃)
      refine ⟨min δ₁ (min δ₂ δ₃) / 2, by linarith, fun s hs => ?_⟩
      rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo]
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        by linarith [hs.1], by linarith [hs.2]⟩
    have hl : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
    have hm : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
    have hr' : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
    have hg0 : (φ (Θ 0 z)).2 0 = t := by
      rw [h0, hφz]
      rfl
    have hlo := hmono (hI _ hl).2.1 (hI _ hm).2.1 (neg_neg_of_pos hδ)
    have hhi := hmono (hI _ hm).2.1 (hI _ hr').2.1 hδ
    beta_reduce at hlo hhi
    rw [hg0] at hlo hhi
    have hex : ∀ w, (φ (Θ (-δ) z)).2 0 ≤ w → w ≤ (φ (Θ δ z)).2 0 → ∃ s ∈ Icc (-δ) δ,
        (φ (Θ s z)).2 0 = w ∧ φ.symm ((φ x).1, !₂[w]) = Θ s z := fun w h1 h2 => by
      have h3 : Continuous fun p : Plane × Line => p.2 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd
      obtain ⟨s, hs, hsw⟩ := intermediate_value_Icc (f := fun s => (φ (Θ s z)).2 0) hl.2
        (fun s hs => (h3.continuousAt.comp (ContinuousAt.comp (f := fun s => Θ s z)
          (φ.continuousAt (hsrc (hI s hs).2.2)) hc.continuous.continuousAt)).continuousWithinAt)
        ⟨h1, h2⟩
      refine ⟨s, hs, hsw, ?_⟩
      have h4 : φ (Θ s z) = ((φ x).1, !₂[w]) := Prod.ext (hconst s (hI s hs).2.2) (by
        rw [← e (φ (Θ s z)).2, ← hsw])
      rw [← h4, φ.left_inv (hsrc (hI s hs).2.2)]
    refine ⟨min (t - (φ (Θ (-δ) z)).2 0) ((φ (Θ δ z)).2 0 - t), lt_min (sub_pos.2 hlo)
      (sub_pos.2 hhi), fun v hv w hw hvw => ?_⟩
    have hIoo : ∀ w ∈ Ioo (t - min (t - (φ (Θ (-δ) z)).2 0) ((φ (Θ δ z)).2 0 - t))
        (t + min (t - (φ (Θ (-δ) z)).2 0) ((φ (Θ δ z)).2 0 - t)),
        (φ (Θ (-δ) z)).2 0 ≤ w ∧ w ≤ (φ (Θ δ z)).2 0 := fun w hw => by
      have h1 := min_le_left (t - (φ (Θ (-δ) z)).2 0) ((φ (Θ δ z)).2 0 - t)
      have h2 := min_le_right (t - (φ (Θ (-δ) z)).2 0) ((φ (Θ δ z)).2 0 - t)
      constructor <;> linarith [hw.1, hw.2]
    obtain ⟨s, hs, hsv, hsv'⟩ := hex v (hIoo v hv.2).1 (hIoo v hv.2).2
    obtain ⟨s', hs', hsw, hsw'⟩ := hex w (hIoo w hw.2).1 (hIoo w hw.2).2
    rw [hsv', hsw']
    refine .single (hrise s (hI s hs).1 s' (hI s' hs').1
      ((hmono.lt_iff_lt (hI s hs).2.1 (hI s' hs').2.1).1 ?_))
    beta_reduce
    rwa [hsv, hsw]
  rw [e, e, φ.left_inv hx, hxy, φ.left_inv hy] at key
  exact key

/-- Near a point one reaches, along a leaf and slightly upwards, each neighbourhood of the other
points of the leaf. -/
theorem exists_transGen_isRise_near (h : IsLipschitzFoliation S Z α)
    {φ : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S) {p : M} (hp : p ∈ φ.source) :
    ∃ ε > 0, ∀ u₀ ∈ Metric.ball (φ p).1 ε, ∀ u₁ ∈ Metric.ball (φ p).1 ε,
      ∀ c ∈ Metric.ball (φ p).2 ε, ∀ V ∈ 𝓝 (φ.symm (u₁, c)),
        ∃ y ∈ V, Relation.TransGen (IsRise α) (φ.symm (u₀, c)) y := by
  set e := extChartAt (𝓡 3) p
  set A : Space3 → Space3 →L[ℝ] ℝ := fun z =>
    (ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1)).symm (formInChartB (𝓡 3) p α z)
  obtain ⟨K, U, hU, hL⟩ := h.isLipschitzAt p
  set n : Space3 := Z p
  have hn : A (e p) n = 1 := (Manifold.formInChart_self p α fun _ => n).trans (h.apply_eq_one p)
  have hA : ∀ᶠ z in 𝓝 (e p), 1 / 2 < A z n := by
    have h1 : ContinuousAt A (e p) :=
      (continuousOn_covector h.continuousInCharts p).continuousAt
        ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
    exact (h1.clm_apply continuousAt_const).eventually (lt_mem_nhds (by
      beta_reduce
      rw [hn]
      norm_num))
  obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hU hA)
    ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)))
  have h1 : ∀ᶠ w in 𝓝 (φ p), w ∈ φ.target ∧ φ.symm w ∈ e.source ∧ e (φ.symm w) ∈ W := by
    have h2 : ContinuousAt φ.symm (φ p) := φ.continuousAt_symm (φ.map_source hp)
    have h3 : φ.symm (φ p) = p := φ.left_inv hp
    have h4 : e.source ∩ e ⁻¹' W ∈ 𝓝 (φ.symm (φ p)) := by
      rw [h3]
      exact inter_mem (extChartAt_source_mem_nhds p)
        ((continuousAt_extChartAt p).preimage_mem_nhds (hWo.mem_nhds hpW))
    exact inter_mem (φ.open_target.mem_nhds (φ.map_source hp)) (h2.preimage_mem_nhds h4)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨ε, hε, fun u₀ hu₀ u₁ hu₁ c hc V hV => ?_⟩
  -- the path in the leaf, and its reading in the chart
  set σ : ℝ → M := fun s => φ.symm (u₀ + s • (u₁ - u₀), c)
  set ζ : ℝ → Space3 := fun s => e (σ s)
  have hσ : ∀ s ∈ Icc (0 : ℝ) 1, (u₀ + s • (u₁ - u₀), c) ∈ φ.target ∧ σ s ∈ e.source ∧ ζ s ∈ W :=
    fun s hs => hball _ (by
      rw [← ball_prod_same]
      exact ⟨(convex_ball _ _).add_smul_sub_mem hu₀ hu₁ hs, hc⟩)
  have hσd : ∀ s ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ σ s := fun s hs => by
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ (fun s : ℝ => u₀ + s • (u₁ - u₀)) s :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt
    exact ContMDiffAt.comp (g := fun u => φ.symm (u, c)) s
      (h.contMDiffAt_plaque φ hφ _ (hσ s hs).1) h2
  have hζd : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ ζ s := fun s hs =>
    ((contMDiffAt_extChartAt' (by
      rw [← extChartAt_source (𝓡 3)]
      exact (hσ s hs).2.1)).comp s (hσd s hs)).contDiffAt
  have hζ0 : ∀ s ∈ Icc (0 : ℝ) 1, A (ζ s) (deriv ζ s) = 0 := fun s hs => by
    have h2 : (fun t => e.symm (ζ t)) =ᶠ[𝓝 s] σ := by
      filter_upwards [(hσd s hs).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source p).mem_nhds (hσ s hs).2.1)] with t ht
      exact e.left_inv ht
    have h3 : HasDerivAt (fun s : ℝ => u₀ + s • (u₁ - u₀)) (u₁ - u₀) s := by
      simpa using ((hasDerivAt_id s).smul_const (u₁ - u₀)).const_add u₀
    have h4 := DFunLike.congr_fun (((h.contMDiffAt_plaque φ hφ _ (hσ s hs).1).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp s h3.hasFDerivAt.hasMFDerivAt).mfderiv (1 : ℝ)
    refine (formInChartB_deriv α p (hW (hσ s hs).2.2).2
      ((hζd s hs).differentiableAt (by simp))).trans ?_
    rw [h2.mfderiv_eq]
    have h5 : ∀ x : M, x = σ s →
        (α x fun _ => (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) σ s (1 : ℝ))) = 0 := by
      rintro _ rfl
      refine Eq.trans (congrArg (α (σ s)) (funext fun _ => h4.trans ?_))
        (h.apply_plaque φ hφ _ (hσ s hs).1 (u₁ - u₀))
      exact congrArg (mfderiv 𝓘(ℝ, Plane) (𝓡 3) (fun u => φ.symm (u, c)) (u₀ + s • (u₁ - u₀)))
        (one_smul ℝ (u₁ - u₀))
    exact h5 _ h2.self_of_nhds
  obtain ⟨B, hB⟩ : ∃ B, ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv ζ s‖ ≤ B :=
    isCompact_Icc.exists_bound_of_continuousOn fun s hs =>
      ((((hζd s hs).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        (continuousAt_const (y := (1 : ℝ))))).continuousWithinAt
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  -- the path is pushed upwards, faster and faster
  set Λ : ℝ := 2 * (K * ‖n‖ * B) + 1
  have hΛ : 0 < Λ := by positivity
  set γ : ℝ → ℝ → Space3 := fun η s => ζ s + (η * (Real.exp (Λ * s) - 1)) • n
  have hγ0 : ∀ s, γ 0 s = ζ s := fun s => by simp [γ]
  have hγc : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt (fun q : ℝ × ℝ => γ q.1 q.2) (0, s) := fun s hs =>
    (ContinuousAt.comp (f := Prod.snd) (x := ((0 : ℝ), s)) (hζd s hs).continuousAt
      continuousAt_snd).add (by fun_prop)
  have hγ : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, γ η s ∈ W :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (hγc s hs).preimage_mem_nhds (hWo.mem_nhds (by
        rw [hγ0]
        exact (hσ s hs).2.2))
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hγ1 : ∀ᶠ η in 𝓝 (0 : ℝ), e.symm (γ η 1) ∈ V := by
    have h2 : ContinuousAt (fun η => e.symm (γ η 1)) 0 := by
      refine ContinuousAt.comp (g := e.symm) ?_ ((hγc 1 h01).comp
        (f := fun η : ℝ => (η, (1 : ℝ))) (by fun_prop))
      exact (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds (by
        rw [hγ0]
        exact (hW (hσ 1 h01).2.2).2))
    refine h2.preimage_mem_nhds ?_
    rw [hγ0, e.left_inv (hσ 1 h01).2.1]
    simpa [σ] using hV
  obtain ⟨η, ⟨hη, hηV⟩, hη0⟩ := (((hγ.and hγ1).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hr := transGen_isRise_chart h.continuousInCharts p (u := γ η) zero_lt_one fun s hs => ?_
  · refine ⟨_, hηV, ?_⟩
    have h2 : γ η 0 = ζ 0 := by simp [γ]
    have h3 : σ 0 = φ.symm (u₀, c) := by simp [σ]
    rwa [h2, e.left_inv (hσ 0 h00).2.1, h3] at hr
  · refine ⟨(hW (hη s hs)).2, ?_, ?_⟩
    · exact ((hζd s hs).of_le (by simp)).add (by fun_prop)
    · have h2 : HasDerivAt (γ η) (deriv ζ s + (η * (Real.exp (Λ * s) * Λ)) • n) s := by
        refine ((hζd s hs).differentiableAt (by simp)).hasDerivAt.add (HasDerivAt.smul_const ?_ n)
        refine HasDerivAt.const_mul η (HasDerivAt.sub_const 1 ?_)
        simpa using ((hasDerivAt_id s).const_mul Λ).exp
      rw [h2.deriv]
      set E := Real.exp (Λ * s)
      have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hΛ.le hs.1)
      have h3 : |A (γ η s) (deriv ζ s) - A (ζ s) (deriv ζ s)| ≤ K * (η * (E - 1) * ‖n‖) * B := by
        have h4 := (formInChartB (𝓡 3) p α (γ η s) - formInChartB (𝓡 3) p α (ζ s)).le_opNorm
          fun _ => deriv ζ s
        have h5 := hL.dist_le_mul _ (hW (hη s hs)).1.1 _ (hW (hσ s hs).2.2).1.1
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
          (mul_nonneg hη0.le (sub_nonneg.2 hE))] at h5
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h4
        exact h4.trans (mul_le_mul h5 (hB s hs) (norm_nonneg _) ((norm_nonneg _).trans h5))
      have h4 : 0 < A (γ η s) (deriv ζ s + (η * (E * Λ)) • n) := by
        rw [map_add, map_smul, smul_eq_mul]
        rw [hζ0 s hs, sub_zero] at h3
        have h5 := (hW (hη s hs)).1.2
        have h6 := (abs_le.1 h3).1
        have hη0' : 0 < η := hη0
        have h7 : η * (E * Λ) * (1 / 2) < η * (E * Λ) * A (γ η s) n :=
          mul_lt_mul_of_pos_left h5 (by positivity)
        have h8 : 0 < η * (K * ‖n‖ * B + E / 2) := by positivity
        have h9 : η * (E * Λ) * (1 / 2) - K * (η * (E - 1) * ‖n‖) * B =
          η * (K * ‖n‖ * B + E / 2) := by ring
        linarith
      exact h4

omit [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The charts of a flow atlas keep the transverse direction. -/
theorem IsFlowAtlas.preservesTransverseDirection (hS : IsFlowAtlas F S)
    {φ ψ : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S) (hψ : ψ ∈ S) :
    PreservesTransverseDirection φ ψ := fun z hz => by
  obtain ⟨τ, g, -, -, ⟨U, hU, hg⟩, h⟩ := hS.eventually_eq φ hφ ψ hψ z hz
  obtain ⟨V, hV, hVe⟩ := h.exists_mem
  refine ⟨V ∩ Prod.snd ⁻¹' U, inter_mem hV (continuousAt_snd.preimage_mem_nhds hU),
    fun p hp q hq hpq => ?_⟩
  rw [hVe p hp.1, hVe q hq.1]
  exact hg _ hp.2 _ hq.2 hpq

/-- **Closed chains of rises.**  When a taut foliation is the kernel of a Lipschitz form, each point
is joined to itself by a chain of rises. -/
theorem transGen_isRise_self [T2Space M] [CompactSpace M] (hS : IsFlowAtlas F S)
    (h : IsLipschitzFoliation S Z α) (ht : IsTopologicallyTaut F) (x : M) :
    Relation.TransGen (IsRise α) x x := by
  refine rel_self_of_isTopologicallyTaut ht hS.subset hS.exists_mem_source
    (fun φ hφ ψ hψ => hS.preservesTransverseDirection hφ hψ) (fun _ _ _ => .trans)
    (fun p => ?_) x
  obtain ⟨φ, hφ, hp⟩ := hS.exists_mem_source p
  obtain ⟨ε, hε, hnear⟩ := exists_transGen_isRise_near h hφ hp
  obtain ⟨a, b, r, -, hT⟩ := hS.target_eq φ hφ
  refine ⟨φ, hS.subset hφ, hp, fun ψ hψ => hS.preservesTransverseDirection hφ hψ,
    φ.source ∩ φ ⁻¹' Metric.ball (φ p) ε, inter_mem (φ.open_source.mem_nhds hp)
      ((φ.continuousAt hp).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)), fun x hx y hy hxy => ?_⟩
  have h1 : ((φ y).1, (φ x).2) ∈ φ.target := by
    have hx' := φ.map_source hx.1
    have hy' := φ.map_source hy.1
    rw [hT] at hx' hy' ⊢
    exact ⟨hy'.1, hx'.2⟩
  -- the point below `y` in the leaf of `x`
  have h2 : Relation.TransGen (IsRise α) (φ.symm ((φ y).1, (φ x).2)) y :=
    transGen_isRise_of_fst_eq hS h hφ (φ.map_target h1) hy.1 (by rw [φ.right_inv h1])
      (by rwa [φ.right_inv h1])
  have hx2 := hx.2
  have hy2 := hy.2
  rw [mem_preimage, ← ball_prod_same] at hx2 hy2
  obtain ⟨z, hz, hxz⟩ := hnear _ hx2.1 _ hy2.1 _ hx2.2 _
    (eventually_transGen_isRise h.continuousInCharts h2)
  rw [Prod.mk.eta, φ.left_inv hx.1] at hxz
  exact hxz.trans hz

end FurtherProofs.TautFoliation
