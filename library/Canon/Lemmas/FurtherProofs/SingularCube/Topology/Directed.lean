/-
The smoothings of a link directed by a checkerboard colouring.
-/
import Canon.Lemmas.Knot.CommonArcs
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.ChartColours
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.ChartCurve

/-!
# The smoothings of a link, directed by a colouring

Let the plane have a checkerboard colouring for the diagram of a link.  When every crossing is
smoothed, the curves that are left can be directed with black on their left: at a crossing the
direction turns from one branch to the other.

## Main definitions and results

* `FurtherProofs.SingularCube.IsColouredSystem`: charts at all crossings of a diagram, and the
  colours in them.
* `FurtherProofs.SingularCube.IsChartSystem.exists_isColouredSystem`: there are such colours.
* `FurtherProofs.SingularCube.IsColouredSystem.exists_directed`: the directed smoothings.
-/

open Set Filter Topology Diagram Metric
open scoped ContDiff Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

variable {n m : ℕ} {ι : Type*}

/-- The maps `φ i` are charts of space at all the crossings of the diagram `D` of the link `K`,
over disjoint parts of the plane, and the signs `σ i` tell the colours of the sectors in the
charts. -/
structure IsColouredSystem (D : PlaneDiagram n)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (c : EuclideanSpace ℝ (Fin 2) → Bool)
    (φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (σ : ι → ℝ) : Prop where
  isProjectionOf : D.IsProjectionOf K
  isColouring : IsColouring D c
  isChartSystem : IsChartSystem K φ
  exists_vertProj_eq : ∀ x ∈ D.crossings, ∃ i, vertProj (φ i 0) = x
  sq_eq_one : ∀ i, σ i ^ 2 = 1
  colour_iff : ∀ i (p : ℝ × ℝ), p.1 ^ 2 ≠ p.2 ^ 2 →
    (c (planeChart (φ i) p) = true ↔ 0 < σ i * (p.2 ^ 2 - p.1 ^ 2))

variable {D : PlaneDiagram n}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {c : EuclideanSpace ℝ (Fin 2) → Bool}
  {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {σ : ι → ℝ}

/-- Every diagram has a checkerboard colouring, with signs for given charts at its crossings. -/
theorem IsChartSystem.exists_isColouredSystem (hφ : IsChartSystem K φ) (hK : D.IsProjectionOf K)
    (h : ∀ x ∈ D.crossings, ∃ i, vertProj (φ i 0) = x) : ∃ c σ, IsColouredSystem D K c φ σ := by
  obtain ⟨c, hc1, hc2⟩ := exists_colouring D
  choose σ hσ hσc using fun i => (hφ.isCrossingChart i).exists_colour hK ⟨hc1, hc2⟩
  exact ⟨c, σ, hK, ⟨hc1, hc2⟩, hφ, h, hσ, hσc⟩

/-- At the parameter `s` the curve `γ`, taken in its direction if `τ = 1` and against it if
`τ = -1`, has black on its left outside the balls, and in the charts its first coordinate moves as
the signs say. -/
def IsDirectedAt (c : EuclideanSpace ℝ (Fin 2) → Bool)
    (φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (σ : ι → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (τ s : ℝ) : Prop :=
  (γ s ∉ ⋃ i, φ i '' closedBall 0 1 →
    HasBlackLeft c (vertProj (γ s)) (τ • vertProj (deriv γ s))) ∧
    ∀ i, γ s ∈ range (φ i) → 0 < τ * (σ i * deriv (chartCurve (φ i) γ) s 0)

/-- Only one of the two directions is right. -/
theorem IsDirectedAt.not_neg {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {τ s : ℝ}
    (h1 : IsDirectedAt c φ σ γ τ s) : ¬ IsDirectedAt c φ σ γ (-τ) s := by
  intro h2
  by_cases hr : ∃ i, γ s ∈ range (φ i)
  · obtain ⟨i, hi⟩ := hr
    linarith [h1.2 i hi, h2.2 i hi]
  · have hs : γ s ∉ ⋃ i, φ i '' closedBall 0 1 := fun hs => by
      obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 hs
      exact hr ⟨i, q, hq⟩
    have h3 := h2.1 hs
    rw [neg_smul] at h3
    exact (h1.1 hs).not_neg h3

/-- Running backwards changes the sign of the direction. -/
theorem IsDirectedAt.comp_neg {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {τ s : ℝ}
    (h1 : IsDirectedAt c φ σ γ (-τ) (-s)) : IsDirectedAt c φ σ (fun t => γ (-t)) τ s := by
  have e : ∀ v : EuclideanSpace ℝ (Fin 3), τ • vertProj (-v) = -τ • vertProj v := fun v => by
    rw [neg_smul, ← smul_neg]
    exact congrArg _ (vertProjL.map_neg v)
  refine ⟨fun hs => ?_, fun i hi => ?_⟩
  · rw [deriv_comp_neg, e]
    exact h1.1 hs
  · have h2 : deriv (chartCurve (φ i) fun t => γ (-t)) s = -deriv (chartCurve (φ i) γ) (-s) :=
      deriv_comp_neg (chartCurve (φ i) γ) s
    rw [h2, PiLp.neg_apply]
    linarith [h1.2 i hi]

namespace IsColouredSystem

variable (h : IsColouredSystem D K c φ σ)
include h

/-- Outside the balls no point of the link lies over a crossing. -/
theorem sameParam_of_notMem {j : Fin n} {t : ℝ} (ht : K j t ∉ ⋃ i, φ i '' closedBall 0 1)
    (i : Fin n) (s : ℝ) (hs : D i s = D j t) : SameParam i j s t := by
  by_contra hne
  obtain ⟨a, ha⟩ := h.exists_vertProj_eq (D j t) ⟨i, j, s, t, hs, rfl, hne⟩
  have hi := h.isChartSystem.isCrossingChart a
  rw [hi.vertProj_apply] at ha
  obtain ⟨q, hq, hq0, hKq⟩ := hi.exists_mem_longArcs h.isProjectionOf ha.symm
  refine ht (mem_iUnion.2 ⟨a, q, mem_closedBall_zero_iff.2
    ((norm_le_one_iff_of_mem_longArcs hq).2 ?_), hKq.symm⟩)
  have h2 : q 2 = 0 := congrArg Prod.snd hq0
  rw [h2, abs_zero]
  positivity

variable {v : ι → ZMod 3}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  (hL : L.carrier = smoothing K φ v) {k : Fin m} {s : ℝ}

omit h in
/-- The balls are closed. -/
theorem isClosed_balls [Finite ι] (hφ : IsChartSystem K φ) :
    IsClosed (⋃ i, φ i '' closedBall 0 1) :=
  isClosed_iUnion_of_finite fun i => ((isCompact_closedBall _ _).image
    (hφ.isCrossingChart i).isOrientedBall.1.continuous).isClosed

include hL

/-- The first coordinate in a chart tells which direction of a smoothing has black on its left. -/
theorem hasBlackLeft_of_mem_range (hs : L k s ∉ ⋃ i, φ i '' closedBall 0 1) {i : ι}
    (hi : L k s ∈ range (φ i)) {τ : ℝ}
    (hτ : 0 < τ * (σ i * deriv (chartCurve (φ i) (L k)) s 0)) :
    HasBlackLeft c (vertProj (L k s)) (τ • vertProj (deriv (L k) s)) := by
  have hc := h.isChartSystem.isCrossingChart i
  have hq1 : 1 < ‖chartCurve (φ i) (L k) s‖ := by
    by_contra hn
    exact hs (mem_iUnion.2 ⟨i, _, mem_closedBall_zero_iff.2 (not_lt.1 hn),
      IsCrossingChart.apply_chartCurve hi⟩)
  obtain ⟨hray, hq0, hw⟩ := h.isChartSystem.deriv_chartCurve_of_one_lt_norm hL hi hq1
  have e : τ • vertProj (deriv (L k) s) = vertProj (fderiv ℝ (φ i) (chartCurve (φ i) (L k) s)
      (τ • deriv (chartCurve (φ i) (L k)) s)) := by
    rw [map_smul, hc.fderiv_deriv_chartCurve (L.contDiff k) hi]
    exact (vertProjL.map_smul τ _).symm
  rw [e, ← IsCrossingChart.apply_chartCurve hi]
  set q := chartCurve (φ i) (L k) s
  set w := deriv (chartCurve (φ i) (L k)) s
  have hw1 : w 1 = w 0 / q 0 * q 1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hw
  have hw2 : w 2 = w 0 / q 0 * q 2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hw
  refine hc.hasBlackLeft (h.colour_iff i) (hray.1.trans hray.2.1.symm) ?_ ?_
  · show τ * w 1 * q 2 = τ * w 2 * q 1
    rw [hw1, hw2]
    ring
  · show 0 < σ i * (τ * w 1 * q 2)
    have h1 : 0 < q 0 * q 1 * q 2 := by
      refine hray.2.2.lt_of_ne' (mul_ne_zero (mul_ne_zero hq0 fun h1 => ?_) fun h2 => ?_)
      · have := hray.1
        rw [h1, zero_pow two_ne_zero] at this
        exact hq0 (sq_eq_zero_iff.1 this.symm)
      · have := hray.2.1
        rw [h2, zero_pow two_ne_zero] at this
        exact hq0 (sq_eq_zero_iff.1 this.symm)
    have h2 : σ i * (τ * w 1 * q 2) = τ * (σ i * w 0) * (q 0 * q 1 * q 2) / q 0 ^ 2 := by
      rw [hw1]
      field_simp
    rw [h2]
    positivity

omit hL in
/-- Where the link runs with black on the left, it does so nearby. -/
theorem eventually_hasBlackLeft {j : Fin n} {t : ℝ} (ht : K j t ∉ ⋃ i, φ i '' closedBall 0 1)
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (hb : HasBlackLeft c (D j t) (τ • deriv (D j) t)) :
    ∀ᶠ z in 𝓝 (D j t), ∀ i u, D i u = z → HasBlackLeft c (D i u) (τ • deriv (D i) u) := by
  have hper : ∀ i (k : ℤ) u, deriv (D i) (u + k * (2 * Real.pi)) = deriv (D i) u := fun i k u => by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · u) (funext fun x => (D.periodic i).int_mul k x)
  refine StatementNotions.StateSurfaceGuts.eventually_param D (fun i k u hu => ?_) fun i u hu => ?_
  · rwa [hper, (D.periodic i).int_mul k u] at hu
  · obtain ⟨rfl, k, hk⟩ := h.sameParam_of_notMem ht i u hu
    have hu' : u = t + k * (2 * Real.pi) := by linarith
    have hb' : HasBlackLeft c (D i u) (τ • deriv (D i) u) := by
      rw [hu', hper, (D.periodic i).int_mul k t]
      exact hb
    have hs : ∀ i' t', D i' t' = D i u → SameParam i' i t' u := fun i' t' he =>
      (h.sameParam_of_notMem ht i' t' (he.trans hu)).trans (h.sameParam_of_notMem ht i u hu).symm
    filter_upwards [h.isColouring.eventually_hasBlackLeft hs] with x hx
    rcases hτ with rfl | rfl
    · rw [one_smul] at hb' ⊢
      exact hx.1 hb'
    · rw [neg_one_smul] at hb' ⊢
      exact hx.2 hb'

/-- Outside the balls the smoothing runs along the diagram. -/
theorem exists_deriv_eq [Finite ι] (hs : L k s ∉ ⋃ i, φ i '' closedBall 0 1) :
    ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ᶠ u in 𝓝 s, ∃ i t, ∃ a > (0 : ℝ), L k u = K i t ∧
      vertProj (L k u) = D i t ∧ vertProj (deriv (L k) u) = (d * a) • deriv (D i) t := by
  obtain ⟨i, d, ρ, hd, hρ, H⟩ := Knot.Link.exists_deriv_eq_smul_of_carrier_diff_subset K L
    (isClosed_balls h.isChartSystem)
    (fun x hx => (mem_smoothing_iff_of_notMem v hx.2).1 (hL ▸ hx.1)) hs
  refine ⟨d, hd, ?_⟩
  filter_upwards [Metric.ball_mem_nhds s hρ] with u hu
  obtain ⟨t, a, ha, h1, h2⟩ := H u hu
  have h3 : deriv (D i) t = vertProj (deriv (K i) t) := by
    rw [← deriv_vertProj_comp ((K.contDiff i).differentiable (by simp) t)]
    exact congrArg (deriv · t) (funext (h.isProjectionOf.1 i))
  refine ⟨i, t, a, ha, h1, by rw [h1, h.isProjectionOf.1], ?_⟩
  rw [h2, h3]
  exact vertProjL.map_smul _ _

/-- One of the two directions of a smoothing has black on its left. -/
theorem hasBlackLeft_or [Finite ι] (hs : L k s ∉ ⋃ i, φ i '' closedBall 0 1) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      HasBlackLeft c (vertProj (L k s)) (τ • vertProj (deriv (L k) s)) := by
  obtain ⟨d, hd, H⟩ := h.exists_deriv_eq hL hs
  obtain ⟨i, t, a, ha, h1, h2, h3⟩ := H.self_of_nhds
  rw [h2, h3]
  have hK : K i t ∉ ⋃ i, φ i '' closedBall 0 1 := h1 ▸ hs
  rcases h.isColouring.hasBlackLeft_or (h.sameParam_of_notMem hK) with h4 | h4 <;>
    rcases hd with rfl | rfl
  · exact ⟨1, Or.inl rfl, by simpa using h4.smul ha⟩
  · exact ⟨-1, Or.inr rfl, by simpa using h4.smul ha⟩
  · exact ⟨-1, Or.inr rfl, by simpa using h4.smul ha⟩
  · exact ⟨1, Or.inl rfl, by simpa using h4.smul ha⟩

/-- Where a smoothing runs with black on the left outside the balls, it does so nearby. -/
theorem eventually_hasBlackLeft_smoothing [Finite ι] (hs : L k s ∉ ⋃ i, φ i '' closedBall 0 1)
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hb : HasBlackLeft c (vertProj (L k s)) (τ • vertProj (deriv (L k) s))) :
    ∀ᶠ u in 𝓝 s, HasBlackLeft c (vertProj (L k u)) (τ • vertProj (deriv (L k) u)) := by
  obtain ⟨d, hd, H⟩ := h.exists_deriv_eq hL hs
  obtain ⟨i, t, a, ha, h1, h2, h3⟩ := H.self_of_nhds
  have hK : K i t ∉ ⋃ i, φ i '' closedBall 0 1 := h1 ▸ hs
  have hτd : τ * d = 1 ∨ τ * d = -1 := by
    rcases hτ with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num
  rw [h2, h3] at hb
  have hb' : HasBlackLeft c (D i t) ((τ * d) • deriv (D i) t) := by
    have := hb.smul (inv_pos.2 ha)
    rw [smul_smul, smul_smul] at this
    convert this using 2
    field_simp
  have hc : ContinuousAt (fun u => vertProj (L k u)) s :=
    (vertProjL.continuous.comp (L.contDiff k).continuous).continuousAt
  have hev := h.eventually_hasBlackLeft hK hτd hb'
  rw [← h2] at hev
  filter_upwards [hc.eventually hev, H] with u hu ⟨i', t', a', ha', e1, e2, e3⟩
  rw [e2, e3]
  have := (hu i' t' e2.symm).smul ha'
  rw [smul_smul] at this
  rw [smul_smul]
  convert this using 2
  ring

variable [Finite ι] (hv : ∀ i, v i ≠ 2)
include hv

omit hv [Finite ι] in
/-- In the range of a chart the first coordinate decides. -/
theorem isDirectedAt_of_mem_range {i : ι} (hi : L k s ∈ range (φ i)) {τ : ℝ}
    (hτ : 0 < τ * (σ i * deriv (chartCurve (φ i) (L k)) s 0)) :
    IsDirectedAt c φ σ (L k) τ s := by
  refine ⟨fun hs => h.hasBlackLeft_of_mem_range hL hs hi hτ, fun j hj => ?_⟩
  obtain ⟨q, hq⟩ := hi
  obtain ⟨p, hp⟩ := hj
  obtain ⟨rfl, -⟩ := h.isChartSystem.eq_of_apply_eq (hq.trans hp.symm)
  exact hτ

omit [Finite ι] in
/-- The first coordinate is monotone along a smoothing. -/
theorem mul_deriv_ne_zero {i : ι} (hi : L k s ∈ range (φ i)) :
    σ i * deriv (chartCurve (φ i) (L k)) s 0 ≠ 0 := by
  refine mul_ne_zero (fun h0 => ?_)
    (h.isChartSystem.deriv_chartCurve_zero_ne_zero hL hi (hv i))
  have := h.sq_eq_one i
  rw [h0] at this
  norm_num at this

/-- One of the two directions is right. -/
theorem isDirectedAt_or (k : Fin m) (s : ℝ) :
    IsDirectedAt c φ σ (L k) 1 s ∨ IsDirectedAt c φ σ (L k) (-1) s := by
  by_cases hr : ∃ i, L k s ∈ range (φ i)
  · obtain ⟨i, hi⟩ := hr
    rcases (h.mul_deriv_ne_zero hL hv hi).lt_or_gt with h0 | h0
    · exact Or.inr (h.isDirectedAt_of_mem_range hL hi (by linarith))
    · exact Or.inl (h.isDirectedAt_of_mem_range hL hi (by linarith))
  · have hs : L k s ∉ ⋃ i, φ i '' closedBall 0 1 := fun hs => by
      obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 hs
      exact hr ⟨i, q, hq⟩
    obtain ⟨τ, hτ, hb⟩ := h.hasBlackLeft_or hL hs
    have H : IsDirectedAt c φ σ (L k) τ s := ⟨fun _ => hb, fun i hi => absurd ⟨i, hi⟩ hr⟩
    rcases hτ with rfl | rfl
    · exact Or.inl H
    · exact Or.inr H

/-- The right direction stays right. -/
theorem eventually_isDirectedAt {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (h1 : IsDirectedAt c φ σ (L k) τ s) : ∀ᶠ u in 𝓝 s, IsDirectedAt c φ σ (L k) τ u := by
  by_cases hr : ∃ i, L k s ∈ range (φ i)
  · obtain ⟨i, hi⟩ := hr
    have hc := h.isChartSystem.isCrossingChart i
    have hcont : ContinuousAt (fun u => τ * (σ i * deriv (chartCurve (φ i) (L k)) u 0)) s := by
      have h2 := (hc.contDiffAt_chartCurve (L.contDiff k) hi).continuousAt_fderiv (by simp)
      have h3 : ContinuousAt (fun u => deriv (chartCurve (φ i) (L k)) u 0) s := by
        simp only [← fderiv_apply_one_eq_deriv]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp
          (h2.clm_apply continuousAt_const)
      exact continuousAt_const.mul (continuousAt_const.mul h3)
    filter_upwards [hc.eventually_mem_range (L.contDiff k) hi,
      hcont.eventually_const_lt (h1.2 i hi)] with u hu hu1
    exact h.isDirectedAt_of_mem_range hL hu hu1
  · have hs : L k s ∉ ⋃ i, φ i '' closedBall 0 1 := fun hs => by
      obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 hs
      exact hr ⟨i, q, hq⟩
    filter_upwards [h.eventually_hasBlackLeft_smoothing hL hs hτ (h1.1 hs),
      (L.contDiff k).continuous.continuousAt.eventually
        ((isClosed_balls h.isChartSystem).isOpen_compl.mem_nhds hs)] with u hu hu1
    refine ⟨fun _ => hu, fun i hi => ?_⟩
    have h0 : τ * (σ i * deriv (chartCurve (φ i) (L k)) u 0) ≠ 0 :=
      mul_ne_zero (by rcases hτ with rfl | rfl <;> norm_num) (h.mul_deriv_ne_zero hL hv hi)
    by_contra hn
    have h2 := h.hasBlackLeft_of_mem_range hL hu1 hi (τ := -τ) (by
      rw [neg_mul, neg_pos]
      exact (not_lt.1 hn).lt_of_ne h0)
    rw [neg_smul] at h2
    exact hu.not_neg h2

/-- **Every component of a smoothing can be directed.** -/
theorem exists_forall_isDirectedAt (k : Fin m) :
    ∃ b : Bool, ∀ s, IsDirectedAt c φ σ (L k) (if b then -1 else 1) s := by
  by_contra! hcon
  obtain ⟨s₁, h1⟩ := hcon false
  obtain ⟨s₂, h2⟩ := hcon true
  rw [if_neg (by simp)] at h1
  rw [if_pos rfl] at h2
  obtain ⟨s, -, h3, h4⟩ := isPreconnected_univ {s | IsDirectedAt c φ σ (L k) 1 s}
    {s | IsDirectedAt c φ σ (L k) (-1) s}
    (isOpen_iff_mem_nhds.2 fun s hs => h.eventually_isDirectedAt hL hv (Or.inl rfl) hs)
    (isOpen_iff_mem_nhds.2 fun s hs => h.eventually_isDirectedAt hL hv (Or.inr rfl) hs)
    (fun s _ => h.isDirectedAt_or hL hv k s)
    ⟨s₂, mem_univ _, (h.isDirectedAt_or hL hv k s₂).resolve_right h2⟩
    ⟨s₁, mem_univ _, (h.isDirectedAt_or hL hv k s₁).resolve_left h1⟩
  exact IsDirectedAt.not_neg h3 h4

/-- **A smoothing of all crossings can be directed.** -/
theorem exists_reorient :
    ∃ b : Fin m → Bool, ∀ k s, IsDirectedAt c φ σ (L.reorient b k) 1 s := by
  choose b hb using h.exists_forall_isDirectedAt hL hv
  refine ⟨b, fun k s => ?_⟩
  have h1 := hb k
  rcases hbk : b k with _ | _ <;> rw [hbk] at h1
  · have e : L.reorient b k = L k :=
      funext fun t => by simp [Knot.Link.reorient_apply, hbk, Knot.Link.flip]
    rw [e]
    exact h1 s
  · have e : L.reorient b k = fun t => L k (-t) :=
      funext fun t => by simp [Knot.Link.reorient_apply, hbk, Knot.Link.flip]
    rw [e]
    exact IsDirectedAt.comp_neg (h1 (-s))

omit hL in
/-- **The directed smoothings.**  When every crossing is smoothed, there is a link on the curves
that are left which runs with black on its left outside the balls and, in every chart, in the
direction of the first coordinate that the sign of the chart tells. -/
theorem exists_directed : ∃ (m : ℕ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      L.carrier = smoothing K φ v ∧ ∀ k s, IsDirectedAt c φ σ (L k) 1 s := by
  obtain ⟨m, L, hL⟩ := h.isChartSystem.isBallSystem.exists_link v
  obtain ⟨b, hb⟩ := h.exists_reorient hL hv
  exact ⟨m, L.reorient b, (L.carrier_reorient b).trans hL, hb⟩

end IsColouredSystem

end FurtherProofs.SingularCube
