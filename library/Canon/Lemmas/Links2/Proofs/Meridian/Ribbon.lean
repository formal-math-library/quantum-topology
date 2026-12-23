/-
Meridians of the edges of a ribbon graph in a manifold, by a disc and by a straightened copy of
space.
-/
import Canon.Lemmas.Links2.Proofs.Meridian.Transition
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph

/-!
# Meridians of ribbon graphs

A meridian of an edge of a ribbon graph in an oriented 3-manifold bounds an embedded disc that the
graph meets in one point, where the edge crosses it positively.  In the proofs it is the unit circle
of a copy of space that the graph meets exactly in the vertical axis, run upwards by the edge.  Both
conditions say the same of every closed curve off the graph.

## Main results

* `Published2.Links.Meridian.isMeridian_iff_isMeridianLoop`
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory Set Filter Metric Skein RibbonGraphB RibbonGraphB.InManifold

universe v u

noncomputable section

namespace Published2.Links.Meridian

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential of a transition map. -/
theorem mfderiv_transition {β ψ : ℝ × ℝ × ℝ → M} {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q p : ℝ × ℝ × ℝ}
    (hq : T q = p) (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I β p) (hT : DifferentiableAt ℝ T q)
    (h : ∀ᶠ q' in 𝓝 q, β (T q') = ψ q') (w : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ q w : E) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β p (fderiv ℝ T q w) := by
  rw [← mfderiv_comp_apply_of_eq hq hβ hT w]
  have h' : ψ =ᶠ[𝓝 q] β ∘ T := h.mono fun _ hx => hx.symm
  rw [h'.mfderiv_eq]
  rfl

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The core of a ribbon of a drawing, run in the direction of the ribbon from `0` to `1`. -/
def directedCore (P : Drawing C o) (ρ : Fin P.diagram.graph.ribbons) (t : ℝ) : M :=
  P.chart (P.diagram.strand ρ (if P.diagram.graph.dir ρ then t else 1 - t))

/-- The set of points of a graph that is drawn is closed. -/
theorem isClosed_support [T2Space M] (P : Drawing C o) : IsClosed P.graph.support := by
  rw [P.support_graph]
  exact (P.diagram.isCompact_support.image_of_continuousOn
    (P.continuousOn_chart.mono P.support_subset_nhd)).isClosed

/-- A coupon lies on one side of a disc that meets the graph only at the end of a ribbon attached to
the coupon: the side away from the ribbon. -/
theorem eventually_coupon_nonpos (P : Drawing C o) {ρ : Fin P.diagram.graph.ribbons}
    {c : Fin P.diagram.graph.coupons} {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ unitSquare) (hq : P.diagram.plaque c q₀ = P.diagram.strand ρ s₀)
    {β : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hT0 : T (P.diagram.strand ρ s₀) = 0)
    (hT : ∀ᶠ q in 𝓝 (P.diagram.strand ρ s₀), q ∈ P.nhd ∧ ContDiffAt ℝ ∞ T q ∧ T q ∈ N ∧
      β (T q) = P.chart q)
    (honly : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → β (x, y, 0) ∈ P.graph.support → x = 0 ∧ y = 0)
    {σ τ : ℝ} (hσ : σ * σ = 1) (hτ : ∀ e, s₀ = RibbonGraphB.level e → τ = -outward e)
    (hpos : 0 < (fderiv ℝ T (P.diagram.strand ρ s₀)
      (σ • deriv (P.diagram.strand ρ) s₀)).2.2) :
    ∀ᶠ q in 𝓝 q₀, q ∈ unitSquare → σ * τ * (T (P.diagram.plaque c q)).2.2 ≤ 0 := by
  obtain ⟨e, top, hleg, rfl, hq2⟩ := P.diagram.strand_plaque ρ c s₀ q₀ hs₀ hq₀ hq.symm
  obtain ⟨x, hx, hend, ⟨a, b, hb, hdir⟩, -⟩ := P.diagram.exists_isLegAt hleg
  dsimp only at hend hdir
  have hxs : (x, RibbonGraphB.level top) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [RibbonGraphB.level]⟩
  obtain rfl : q₀ = (x, RibbonGraphB.level top) :=
    (P.diagram.plaque_injective c c q₀ _ hq₀ hxs (hq.trans hend)).2
  obtain rfl := hτ e rfl
  have hout : outward e * outward e = 1 := by cases e <;> simp [outward]
  set S := P.diagram.strand ρ with hS
  set κ := P.diagram.plaque c with hκ
  have hκd : ∀ q, DifferentiableAt ℝ κ q := fun q =>
    (P.diagram.plaque_contDiff c).differentiable (by simp) q
  have hT' : ∀ᶠ q in 𝓝 (x, RibbonGraphB.level top), κ q ∈ P.nhd ∧ ContDiffAt ℝ ∞ T (κ q) ∧
      T (κ q) ∈ N ∧ β (T (κ q)) = P.chart (κ q) :=
    (hκd _).continuousAt.eventually (by rw [hq]; exact hT)
  have hTd : DifferentiableAt ℝ T (κ (x, RibbonGraphB.level top)) :=
    hT'.self_of_nhds.2.1.differentiableAt (by simp)
  have hz : ∀ q, ContDiffAt ℝ ∞ T (κ q) →
      ContinuousAt (fun q => σ * -outward e * (T (κ q)).2.2) q := fun q h =>
    continuousAt_const.mul ((h.continuousAt.comp (hκd q).continuousAt).snd.snd)
  have hg : HasFDerivAt (fun q => σ * -outward e * (T (κ q)).2.2)
      ((σ * -outward e) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
          ((fderiv ℝ T (κ (x, RibbonGraphB.level top))).comp
            (fderiv ℝ κ (x, RibbonGraphB.level top)))) (x, RibbonGraphB.level top) :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp _
        (hTd.hasFDerivAt.comp _ (hκd _).hasFDerivAt)).const_mul _
  refine eventually_nonpos hx top (hT'.mono fun q h => hz q h.2.1) hg.differentiableAt
    (by rw [hq, hT0]; simp) ?_ (a := a) hb ?_
  · -- the coupon meets the disc only at the end of the ribbon
    have hsmall : ∀ᶠ q in 𝓝 (x, RibbonGraphB.level top), ‖T (κ q)‖ < 1 / 2 := by
      have h : ContinuousAt (fun q => ‖T (κ q)‖) (x, RibbonGraphB.level top) :=
        (hTd.continuousAt.comp (hκd _).continuousAt).norm
      have h0 : ‖T (κ (x, RibbonGraphB.level top))‖ < 1 / 2 := by rw [hq, hT0]; norm_num
      exact h.eventually_lt_const h0
    filter_upwards [hT', hsmall] with q hqT hqs hsq hq0
    have h2 : (T (κ q)).2.2 = 0 := by
      have hne : σ * -outward e ≠ 0 := by
        refine mul_ne_zero (fun h => ?_) (neg_ne_zero.2 fun h => ?_)
        · rw [h] at hσ; norm_num at hσ
        · rw [h] at hout; norm_num at hout
      exact (mul_eq_zero.1 hq0).resolve_left hne
    have h3 : T (κ q) = ((T (κ q)).1, (T (κ q)).2.1, 0) := by rw [← h2]
    have hmem : P.chart (κ q) ∈ P.graph.support := by
      rw [P.support_graph]
      exact ⟨κ q, Or.inr (mem_iUnion.2 ⟨c, q, hsq, rfl⟩), rfl⟩
    simp only [Prod.norm_def, Real.norm_eq_abs, sup_lt_iff] at hqs
    obtain ⟨h4, h5⟩ := honly (T (κ q)).1 (T (κ q)).2.1
      (by nlinarith [sq_abs (T (κ q)).1, sq_abs (T (κ q)).2.1, abs_nonneg (T (κ q)).1,
        abs_nonneg (T (κ q)).2.1, hqs.1, hqs.2.1])
      (by rw [← h3, hqT.2.2.2]; exact hmem)
    have h6 : T (κ q) = T (S (RibbonGraphB.level e)) := by rw [hT0, h3, h4, h5]; rfl
    have h7 : P.chart (κ q) = P.chart (κ (x, RibbonGraphB.level top)) := by
      rw [← hqT.2.2.2, ← hT'.self_of_nhds.2.2.2, h6, hq]
    exact (P.diagram.plaque_injective c c q _ hsq hxs
      (P.injOn_chart hqT.1 hT'.self_of_nhds.1 h7)).2
  · -- the ribbon leaves the coupon into the other side
    have hlin : fderiv ℝ κ (x, RibbonGraphB.level top) (a, b * outward top) =
        -outward e • deriv S (RibbonGraphB.level e) := by
      rw [hdir, ← map_smul, ← map_smul, ← map_add]
      simp
    rw [hg.fderiv]
    show 0 < (σ * -outward e) * (fderiv ℝ T (κ (x, RibbonGraphB.level top))
      (fderiv ℝ κ (x, RibbonGraphB.level top) (a, b * outward top))).2.2
    rw [hlin, hq, map_smul]
    rw [map_smul] at hpos
    simp only [Prod.smul_snd, smul_eq_mul] at hpos ⊢
    calc 0 < σ * (fderiv ℝ T (S (RibbonGraphB.level e))
          (deriv S (RibbonGraphB.level e))).2.2 := hpos
      _ = _ := by linear_combination -(σ * (fderiv ℝ T (S (RibbonGraphB.level e))
          (deriv S (RibbonGraphB.level e))).2.2) * hout

/-- Near a point of a ribbon the ribbon is the only ribbon of the graph, and only its parameters
near that of the point matter. -/
theorem eventually_strand [T2Space M] (P : Drawing C o) {ρ : Fin P.diagram.graph.ribbons} {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 (P.chart (P.diagram.strand ρ s₀)), ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      P.chart (P.diagram.strand r s) = y →
        ∃ t, |t| < η ∧ P.diagram.strand r s = P.diagram.strand ρ (s₀ + t) := by
  refine eventually_all.2 fun r => ?_
  have hc : ContinuousOn (fun s => P.chart (P.diagram.strand r s)) (Icc 0 1) :=
    P.continuousOn_chart.comp (P.diagram.strand_contDiff r).continuous.continuousOn
      fun s hs => P.strand_mem_nhd r hs
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, P.chart (P.diagram.strand r s) =
      P.chart (P.diagram.strand ρ s₀) →
        r = ρ ∧ (s = s₀ ∨ P.diagram.graph.annular r = true ∧ |s - s₀| = 1) := fun s hs h =>
    P.diagram.strand_injective r ρ s s₀ hs hs₀
      (P.injOn_chart (P.strand_mem_nhd r hs) (P.strand_mem_nhd ρ hs₀) h)
  by_cases hr : r = ρ
  · subst hr
    by_cases ha : P.diagram.graph.annular r = true
    · have hper := (P.diagram.annular_periodic r ha).1
      refine (eventually_mem_of_isCompact isCompact_Icc hc
        ((isOpen_ball (x := s₀) (ε := η)).union ((isOpen_ball (x := s₀ + 1) (ε := η)).union
          (isOpen_ball (x := s₀ - 1) (ε := η)))) fun s hs h => ?_).mono fun y hy s hs h => ?_
      · rcases (heq s hs h).2 with rfl | ⟨-, h1⟩
        · exact Or.inl (mem_ball_self hη)
        · rcases eq_or_eq_neg_of_abs_eq h1 with h2 | h2
          · rw [show s = s₀ + 1 by linarith]
            exact Or.inr (Or.inl (mem_ball_self hη))
          · rw [show s = s₀ - 1 by linarith]
            exact Or.inr (Or.inr (mem_ball_self hη))
      · rcases hy s hs h with h1 | h1 | h1
        · exact ⟨s - s₀, by rwa [mem_ball, Real.dist_eq] at h1, by rw [add_sub_cancel]⟩
        · refine ⟨s - (s₀ + 1), by rwa [mem_ball, Real.dist_eq] at h1, ?_⟩
          rw [← hper (s₀ + (s - (s₀ + 1)))]
          congr 1
          ring
        · refine ⟨s - (s₀ - 1), by rwa [mem_ball, Real.dist_eq] at h1, ?_⟩
          rw [← hper s]
          congr 1
          ring
    · refine (eventually_mem_of_isCompact isCompact_Icc hc (isOpen_ball (x := s₀) (ε := η))
        fun s hs h => ?_).mono fun y hy s hs h => ?_
      · rcases (heq s hs h).2 with rfl | ⟨h1, -⟩
        · exact mem_ball_self hη
        · exact absurd h1 ha
      · have h1 := hy s hs h
        exact ⟨s - s₀, by rwa [mem_ball, Real.dist_eq] at h1, by rw [add_sub_cancel]⟩
  · exact (eventually_mem_of_isCompact isCompact_Icc hc isOpen_empty
      fun s hs h => absurd (heq s hs h).1 hr).mono fun y hy s hs h => absurd (hy s hs h)
        (notMem_empty s)

variable [FiniteDimensional ℝ E]

/-- **A curve around an edge is the unit circle of a straightened copy of space.** -/
theorem isMeridianLoop_of_isMeridian [T2Space M] (P : Drawing C o) (ρ : Fin P.diagram.graph.ribbons)
    {μ : C(Circle, ↥(P.graph.support)ᶜ)} (h : P.graph.IsMeridian (P.edge ρ) μ) :
    Canon.IsMeridianLoop o.toOther P.graph.support (directedCore P ρ) (Icc 0 1) μ := by
  obtain ⟨N, β, hN, hdisc, hβ, hinj, hpos, honly, ⟨X, a, ν, -, h0e, ha, hstr⟩, hμ⟩ := h
  have hdisc' : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → (⟨x, y⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    fun x y hxy => by
      rw [mem_closedBall_zero_iff, Complex.norm_def, Complex.normSq_mk]
      exact Real.sqrt_le_one.2 (by nlinarith)
  have honly' : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → β (x, y, 0) ∈ P.graph.support → x = 0 ∧ y = 0 :=
    fun x y hxy hm => by
      have := honly ⟨x, y⟩ (hdisc' x y hxy) hm
      exact ⟨congrArg Complex.re this, congrArg Complex.im this⟩
  have h0N : (0 : ℝ × ℝ × ℝ) ∈ N := hdisc 0 (by simp)
  -- the point of the ribbon at the centre of the disc
  obtain ⟨z, ⟨r, s₀, hs₀, k, hk, b, -, c', rfl⟩, hz⟩ := hstr
  have hz0 : P.chart (P.diagram.strand r s₀) = β 0 := congrArg Sigma.fst hz
  obtain rfl : r = ρ := P.eq_of_mem_edge ⟨_, ⟨s₀, hs₀, rfl⟩, hz0⟩ h0e
  have hv : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s₀)
      ((k * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s₀) : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0 a :=
    congrArg (fun w : Σ x : M, TangentSpace I x × TangentSpace I x × C => (w.2.1 : E)) hz
  set S := P.diagram.strand r with hS
  set σ := outward (P.diagram.graph.dir r) with hσ
  have hσ2 : σ * σ = 1 := by rw [hσ]; cases P.diagram.graph.dir r <;> simp [outward]
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ2; norm_num at hσ2
  have hS' : ContDiff ℝ ∞ S := P.diagram.strand_contDiff r
  -- the coordinates of the disc near the centre
  obtain ⟨T, hT0, hT⟩ := exists_transition P.isOpen_nhd P.contMDiffOn_chart hN hβ hpos
    (P.strand_mem_nhd r hs₀) h0N hz0
  have hTd : DifferentiableAt ℝ T (S s₀) := hT.self_of_nhds.2.1.differentiableAt (by simp)
  have hβd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0 :=
    (hβ.contMDiffAt (hN.mem_nhds h0N)).mdifferentiableAt (by simp)
  have haT : fderiv ℝ T (S s₀) ((k * σ) • deriv S s₀) = a := by
    obtain ⟨A, hA, -⟩ := hpos 0 h0N
    have h1 := (mfderiv_transition hT0 hβd hTd (hT.mono fun q hq => hq.2.2.2)
      ((k * σ) • deriv S s₀)).symm.trans hv
    exact A.injective ((hA _).trans (Eq.trans h1 (hA _).symm))
  -- the ribbon in these coordinates
  set c : ℝ → ℝ × ℝ × ℝ := fun t => T (S (s₀ + σ * t)) with hc
  have hlin : Tendsto (fun t : ℝ => S (s₀ + σ * t)) (𝓝 0) (𝓝 (S s₀)) := by
    have h1 : Continuous fun t : ℝ => S (s₀ + σ * t) := hS'.continuous.comp (by fun_prop)
    simpa using h1.tendsto 0
  have hcT := hlin.eventually hT
  have hc0 : c 0 = 0 := by
    show T (S (s₀ + σ * 0)) = 0
    rw [mul_zero, add_zero, hT0]
  have hcs : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ c t := hcT.mono fun t ht =>
    ht.2.1.comp t (hS'.contDiffAt.comp t (by fun_prop))
  have hcd : deriv c 0 = fderiv ℝ T (S s₀) (σ • deriv S s₀) := by
    have h1 : HasDerivAt (fun t : ℝ => s₀ + σ * t) σ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add s₀
    have h2 : HasDerivAt S (deriv S s₀) (s₀ + σ * 0) := by
      simpa using (hS'.differentiable (by simp) s₀).hasDerivAt
    have h3 : HasFDerivAt T (fderiv ℝ T (S s₀)) (S (s₀ + σ * 0)) := by
      simpa using hTd.hasFDerivAt
    exact (h3.comp_hasDerivAt (0 : ℝ) (h2.scomp (0 : ℝ) h1)).deriv
  have hcpos : 0 < (fderiv ℝ T (S s₀) (σ • deriv S s₀)).2.2 := by
    have h1 : k • fderiv ℝ T (S s₀) (σ • deriv S s₀) = a := by
      rw [← map_smul, smul_smul, haT]
    rw [← h1] at ha
    exact (mul_pos_iff_of_pos_left hk).1 ha
  -- the side of the disc on which the ribbon goes on
  set τ : ℝ := if s₀ < 1 then 1 else -1 with hτ
  have hτ2 : τ * τ = 1 := by rw [hτ]; split_ifs <;> norm_num
  have hτe : ∀ e, s₀ = RibbonGraphB.level e → τ = -outward e := by
    rintro e rfl
    rw [hτ]
    cases e <;> simp [RibbonGraphB.level, outward]
  have hκ : |σ * τ| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
    linear_combination τ * τ * hσ2 + hτ2
  obtain ⟨η₀, hη₀, hin⟩ : ∃ η₀ > 0, ∀ t, |t| < η₀ → 0 < σ * τ * t →
      s₀ + σ * t ∈ Icc (0 : ℝ) 1 := by
    rcases hs₀.2.lt_or_eq with h1 | h1
    · refine ⟨1 - s₀, sub_pos.2 h1, fun t ht h2 => ?_⟩
      rw [hτ, if_pos h1, mul_one] at h2
      have h3 : |σ * t| = |t| := by
        rw [abs_mul, show |σ| = 1 by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; linarith,
          one_mul]
      rw [abs_of_pos h2] at h3
      exact ⟨by linarith [hs₀.1], by linarith⟩
    · refine ⟨1, one_pos, fun t ht h2 => ?_⟩
      rw [hτ, if_neg h1.not_lt] at h2
      have h3 : |σ * t| = |t| := by
        rw [abs_mul, show |σ| = 1 by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; linarith,
          one_mul]
      rw [abs_of_neg (by linarith)] at h3
      exact ⟨by linarith, by linarith⟩
  have hcK : ∀ᶠ t in 𝓝 0, 0 < σ * τ * t → β (c t) ∈ P.graph.support := by
    filter_upwards [hcT, ball_mem_nhds 0 hη₀] with t ht htη h2
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at htη
    rw [show β (c t) = P.chart (S (s₀ + σ * t)) from ht.2.2.2, P.support_graph]
    exact ⟨_, Or.inl (mem_iUnion.2 ⟨r, _, hin t htη h2, rfl⟩), rfl⟩
  -- on that side the graph is the ribbon
  have hside : ∀ η > 0, ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), 0 < σ * τ * p.2.2 → β p ∈ P.graph.support →
      ∃ t, |t| < η ∧ p = c t := by
    intro η hη
    obtain ⟨η₁, hη₁, hcη⟩ := Metric.eventually_nhds_iff_ball.1 hcT
    have hβc : Tendsto β (𝓝 0) (𝓝 (P.chart (S s₀))) := by
      rw [hz0]
      exact (hβ.contMDiffAt (hN.mem_nhds h0N)).continuousAt
    have hcoupon : ∀ᶠ y in 𝓝 (P.chart (S s₀)), ∀ c, ∀ q ∈ unitSquare,
        P.chart (P.diagram.plaque c q) = y → T (P.diagram.plaque c q) ∈ N ∧
          β (T (P.diagram.plaque c q)) = y ∧ σ * τ * (T (P.diagram.plaque c q)).2.2 ≤ 0 := by
      refine eventually_all.2 fun c => ?_
      have hmem : ∀ q ∈ unitSquare, P.diagram.plaque c q ∈ P.nhd := fun q hq =>
        P.support_subset_nhd (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))
      have hcont : ContinuousOn (fun q => P.chart (P.diagram.plaque c q)) unitSquare :=
        P.continuousOn_chart.comp (P.diagram.plaque_contDiff c).continuous.continuousOn hmem
      have hcomp : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
      have hU : ∀ᶠ q in 𝓝ˢ {q ∈ unitSquare | P.chart (P.diagram.plaque c q) = P.chart (S s₀)},
          q ∈ unitSquare → T (P.diagram.plaque c q) ∈ N ∧
            β (T (P.diagram.plaque c q)) = P.chart (P.diagram.plaque c q) ∧
              σ * τ * (T (P.diagram.plaque c q)).2.2 ≤ 0 := by
        refine eventually_nhdsSet_iff_forall.2 fun q₀ hq₀ => ?_
        have hq : P.diagram.plaque c q₀ = S s₀ :=
          P.injOn_chart (hmem q₀ hq₀.1) (P.strand_mem_nhd r hs₀) hq₀.2
        have h1 : Tendsto (P.diagram.plaque c) (𝓝 q₀) (𝓝 (S s₀)) := by
          rw [← hq]
          exact (P.diagram.plaque_contDiff c).continuous.tendsto q₀
        filter_upwards [h1.eventually hT, eventually_coupon_nonpos P hs₀ hq₀.1 hq hT0 hT honly' hσ2
          hτe hcpos] with q h2 h3 hqs
        exact ⟨h2.2.2.1, h2.2.2.2, h3 hqs⟩
      obtain ⟨U, hUo, hUs, hUp⟩ := eventually_nhdsSet_iff_exists.1 hU
      filter_upwards [eventually_mem_of_isCompact hcomp hcont hUo
        fun q hq h => hUs ⟨hq, h⟩] with y hy q hq hqy
      obtain ⟨h1, h2, h3⟩ := hUp q (hy q hq hqy) hq
      exact ⟨h1, h2.trans hqy, h3⟩
    filter_upwards [hN.mem_nhds h0N, hβc.eventually hcoupon,
      hβc.eventually (eventually_strand P hs₀ (lt_min hη hη₁))] with p hp hpc hps hp2 hpK
    rw [P.support_graph] at hpK
    obtain ⟨q, hq | hq, hqp⟩ := hpK
    · obtain ⟨r', s, hs, rfl⟩ := mem_iUnion.1 hq
      obtain ⟨t, ht, hts⟩ := hps r' s hs hqp
      have hσt : |σ * t| = |t| := by
        rw [abs_mul, show |σ| = 1 by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; linarith,
          one_mul]
      have hct := hcη (σ * t) (by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, hσt]
        exact ht.trans_le (min_le_right _ _))
      have hst : s₀ + σ * (σ * t) = s₀ + t := by rw [← mul_assoc, hσ2, one_mul]
      refine ⟨σ * t, hσt ▸ ht.trans_le (min_le_left _ _), hinj hp hct.2.2.1 ?_⟩
      rw [hct.2.2.2, hst]
      exact hqp.symm.trans (congrArg P.chart hts)
    · obtain ⟨c', q', hq', rfl⟩ := mem_iUnion.1 hq
      obtain ⟨h1, h2, h3⟩ := hpc c' q' hq' hqp
      rw [hinj h1 hp h2] at h3
      exact absurd hp2 h3.not_gt
  obtain ⟨η₂, hη₂, hcη₂⟩ := Metric.eventually_nhds_iff_ball.1 hcT
  obtain ⟨φ, hφl, hφi, hφo, hφK, ⟨θ, hθm, hθc, hθ⟩, hφc⟩ := exists_straight hN hβ hinj hpos
    (isClosed_support P) (fun x y hxy => hdisc ⟨x, y⟩ (hdisc' x y hxy)) honly' hcs hc0
    (hcd ▸ hcpos) hκ hcK hside (lt_min hη₀ hη₂)
  have haxis : ∀ z, s₀ + σ * θ z ∈ Icc (0 : ℝ) 1 ∧
      φ !₂[0, 0, z] = P.chart (S (s₀ + σ * θ z)) := fun z => by
    obtain ⟨h1, h2, h3⟩ := hθ z
    refine ⟨hin _ (h2.trans_le (min_le_left _ _)) h1, h3.trans (hcη₂ _ ?_).2.2.2⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact h2.trans_le (min_le_right _ _)
  refine ⟨φ, hφl, hφi, ?_, hφK, ?_, fun w => ?_⟩
  · rw [← Manifold.Orientation.toOther_euclidean, Manifold.Orientation.preserves_toOther_iff]
    exact hφo
  · cases hd : P.diagram.graph.dir r
    · have hσ1 : σ = -1 := by rw [hσ, hd]; rfl
      refine ⟨fun z => 1 - s₀ + θ z, fun z z' h => (add_lt_add_iff_left _).2 (hθm h),
        continuous_const.add hθc, fun z => ?_⟩
      obtain ⟨h1, h2⟩ := haxis z
      rw [hσ1] at h1 h2
      refine ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩
      rw [h2, directedCore, hd, if_neg (by simp)]
      congr 2
      ring
    · have hσ1 : σ = 1 := by rw [hσ, hd]; rfl
      refine ⟨fun z => s₀ + θ z, fun z z' h => (add_lt_add_iff_left _).2 (hθm h),
        continuous_const.add hθc, fun z => ?_⟩
      obtain ⟨h1, h2⟩ := haxis z
      rw [hσ1, one_mul] at h1 h2
      exact ⟨h1, by rw [h2, directedCore, hd, if_pos rfl]⟩
  · rw [hμ, hφc]
    have := Circle.normSq_coe w
    rw [Complex.normSq_apply] at this
    linarith [this, sq (w : ℂ).re, sq (w : ℂ).im]

/-- **The unit circle of a straightened copy of space bounds a disc that the edge crosses once.** -/
theorem isMeridian_of_isMeridianLoop (P : Drawing C o) (ρ : Fin P.diagram.graph.ribbons)
    {μ : C(Circle, ↥(P.graph.support)ᶜ)}
    (h : Canon.IsMeridianLoop o.toOther P.graph.support (directedCore P ρ) (Icc 0 1) μ) :
    P.graph.IsMeridian (P.edge ρ) μ := by
  obtain ⟨φ, hφl, hφi, hφo, hφK, ⟨s, hsm, hsc, hs⟩, hμ⟩ := h
  rw [← Manifold.Orientation.toOther_euclidean, Manifold.Orientation.preserves_toOther_iff] at hφo
  set β : ℝ × ℝ × ℝ → M := φ ∘ ofCoords3 with hβ
  have hβa : ∀ x y z : ℝ, β (x, y, z) = φ !₂[x, y, z] := fun x y z =>
    congrArg φ (ofCoords3_apply _)
  have hβs : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ β := fun p =>
    (hφl _).contMDiffAt.comp p ofCoords3.contMDiff.contMDiffAt
  have hβi : Function.Injective β := hφi.comp
    (Function.LeftInverse.injective (g := Knot.coords3) coords3_ofCoords3)
  have hβp : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      o β p := fun p => (hφo _).comp (preserves_ofCoords3 p) ((hφl _).mdifferentiableAt (by simp))
        (ofCoords3.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  -- the point of the ribbon at the origin
  set S := P.diagram.strand ρ with hS
  set σ := outward (P.diagram.graph.dir ρ) with hσ
  obtain ⟨s₁, hs₁, hrun⟩ : ∃ s₁ ∈ Icc (0 : ℝ) 1, ∀ z, directedCore P ρ (s z) =
      P.chart (S (s₁ + σ * (s z - s 0))) := by
    have h0 := (hs 0).1
    cases hd : P.diagram.graph.dir ρ
    · refine ⟨1 - s 0, ⟨by linarith [h0.2], by linarith [h0.1]⟩, fun z => ?_⟩
      rw [directedCore, hσ, hd, if_neg (by simp), outward]
      congr 2
      simp
    · refine ⟨s 0, h0, fun z => ?_⟩
      rw [directedCore, hσ, hd, if_pos rfl, outward]
      congr 2
      simp
  have hz0 : P.chart (S s₁) = β 0 := by
    have h1 := hrun 0
    rw [sub_self, mul_zero, add_zero, ← (hs 0).2, ← hβa] at h1
    exact h1.symm
  obtain ⟨T, hT0, hT⟩ := exists_transition P.isOpen_nhd P.contMDiffOn_chart isOpen_univ
    hβs.contMDiffOn (fun p _ => hβp p) (P.strand_mem_nhd ρ hs₁) (mem_univ 0) hz0
  have hTd : DifferentiableAt ℝ T (S s₁) := hT.self_of_nhds.2.1.differentiableAt (by simp)
  have hS' : ContDiff ℝ ∞ S := P.diagram.strand_contDiff ρ
  set a := fderiv ℝ T (S s₁) (σ • deriv S s₁) with ha
  have hβT := mfderiv_transition hT0 (hβs.mdifferentiable (by simp) 0) hTd
    (hT.mono fun q hq => hq.2.2.2)
  have ha0 : a ≠ 0 := fun h => by
    obtain ⟨A, hA, -⟩ := P.preservesAt_chart (S s₁) (P.strand_mem_nhd ρ hs₁)
    have h1 := hβT (σ • deriv S s₁)
    rw [← ha, h] at h1
    have h2 : A (σ • deriv S s₁) = A 0 := (hA _).trans
      (Eq.trans (Eq.trans h1 (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0))) (map_zero A).symm)
    have h3 : σ • deriv S s₁ = 0 := A.injective h2
    have hσ0 : σ ≠ 0 := by rw [hσ]; cases P.diagram.graph.dir ρ <;> simp [outward]
    exact (P.diagram.framing_independent ρ s₁ hs₁).ne_zero 0 ((smul_eq_zero.1 h3).resolve_left hσ0)
  have hcd : HasDerivAt (fun t => T (S (s₁ + σ * t))) a 0 := by
    have h1 : HasDerivAt (fun t : ℝ => s₁ + σ * t) σ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add s₁
    have h2 : HasDerivAt S (deriv S s₁) (s₁ + σ * 0) := by
      simpa using (hS'.differentiable (by simp) s₁).hasDerivAt
    have h3 : HasFDerivAt T (fderiv ℝ T (S s₁)) (S (s₁ + σ * 0)) := by
      simpa using hTd.hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) (h2.scomp (0 : ℝ) h1)
  have hapos : 0 < a.2.2 := by
    have hg : Tendsto (fun z => s z - s 0) (𝓝 0) (𝓝 0) := by
      simpa using (hsc.tendsto 0).sub_const (s 0)
    have hg' : Tendsto (fun z => s z - s 0) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hg.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => (sub_pos.2 (hsm hz)).ne'⟩
    have hlin : Tendsto (fun t : ℝ => S (s₁ + σ * t)) (𝓝 0) (𝓝 (S s₁)) := by
      have h1 : Continuous fun t : ℝ => S (s₁ + σ * t) := hS'.continuous.comp (by fun_prop)
      simpa using h1.tendsto 0
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.1 hcd).comp hg'
    set A : Set (ℝ × ℝ × ℝ) := {p | p.1 = 0 ∧ p.2.1 = 0 ∧ 0 ≤ p.2.2}
    have hcl : IsClosed A := by
      have h1 : IsClosed {p : ℝ × ℝ × ℝ | p.1 = 0} := isClosed_eq (by fun_prop) continuous_const
      have h2 : IsClosed {p : ℝ × ℝ × ℝ | p.2.1 = 0} := isClosed_eq (by fun_prop) continuous_const
      have h3 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} := isClosed_le continuous_const (by fun_prop)
      exact h1.inter (h2.inter h3)
    obtain ⟨h1, h2, h3⟩ := hcl.mem_of_tendsto hlim (by
      filter_upwards [(hg.eventually (hlin.eventually hT)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z hzT hz
      have h4 : T (S (s₁ + σ * (s z - s 0))) = (0, 0, z) := by
        refine hβi (hzT.2.2.2.trans ?_)
        rw [← hrun, ← (hs z).2, hβa]
      have h5 : 0 < s z - s 0 := sub_pos.2 (hsm hz)
      show (s z - s 0)⁻¹ • (T (S (s₁ + σ * (0 + (s z - s 0)))) - T (S (s₁ + σ * 0))) ∈ A
      rw [zero_add, h4, mul_zero, add_zero, show T (S s₁) = 0 from hT0, sub_zero]
      exact ⟨mul_zero _, mul_zero _, mul_nonneg (inv_nonneg.2 h5.le) (le_of_lt hz)⟩)
    exact lt_of_le_of_ne h3 fun h4 => ha0 (Prod.ext h1 (Prod.ext h2 h4.symm))
  refine ⟨univ, β, isOpen_univ, fun _ _ => mem_univ _, hβs.contMDiffOn, hβi.injOn,
    fun p _ => hβp p, fun w _ hw => ?_, ⟨P.diagram.colouring.ribbon ρ, a,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (S s₁)
        ((1 : ℝ) • P.diagram.framing ρ s₁ + (0 : ℝ) • deriv S s₁) : E), P.isEdge ρ,
      ⟨_, ⟨s₁, hs₁, rfl⟩, hz0⟩, hapos, ?_⟩, fun z => ?_⟩
  · rw [hβa, hφK] at hw
    exact Complex.ext (by simpa using hw.1) (by simpa using hw.2)
  · refine ⟨_, ⟨ρ, s₁, hs₁, 1, one_pos, 1, one_pos, 0, rfl⟩, sigma_tangent_ext hz0 ?_⟩
    refine Prod.ext ?_ rfl
    show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (S s₁) ((1 * σ) • deriv S s₁) : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0 a
    rw [one_mul]
    exact hβT _
  · rw [hμ, hβa]

/-- **Meridians of ribbon graphs.**  In an oriented Hausdorff 3-manifold, with or without boundary,
let a ribbon graph be drawn and let `ρ` be one of its ribbons or annuli.  A closed curve off the
graph is a meridian of the edge `ρ`, the boundary of an embedded disc that the graph meets in one
point of the edge, crossed there with intersection number `+1`, exactly when it is a meridian loop
of the core of `ρ` run in the direction of the ribbon: the unit circle of a positively oriented open
copy of space that the graph meets in the vertical axis, run upwards by the core. -/
theorem isMeridian_iff_isMeridianLoop [T2Space M] (P : Drawing C o)
    (ρ : Fin P.diagram.graph.ribbons) (μ : C(Circle, ↥(P.graph.support)ᶜ)) :
    P.graph.IsMeridian (P.edge ρ) μ ↔
      Canon.IsMeridianLoop o.toOther P.graph.support (directedCore P ρ) (Icc 0 1) μ :=
  ⟨isMeridianLoop_of_isMeridian P ρ, isMeridian_of_isMeridianLoop P ρ⟩

end Published2.Links.Meridian

end
