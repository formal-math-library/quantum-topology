/-
Bifolds from germs of charts.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.LocalCharts

/-!
# Bifolds from germs of charts

At each point of a space let a chart of a bifold be given, and near its centre let the identity lift
to the charts at the points close to it.  Then small parts of these charts are a bifold atlas.

## Main result

* `FoamBifolds.exists_bifoldAtlas`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb FurtherProofs.FoamMaps

noncomputable section

namespace FoamBifolds

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- A part of a chart of a bifold which is stable under the group is a chart. -/
theorem _root_.FurtherProofs.FoamMaps.IsBifoldChart.mono {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {T : Finset (Fin n)} {D D' : Set (Coord n)} {c : Coord n → M}
    (h : IsBifoldChart I S T D c) (hD' : IsOpen D')
    (hs : ∀ s ∈ signGroup T, MapsTo (signAct s) D' D') (hD : D' ⊆ D) :
    IsBifoldChart I S T D' c where
  card_axes := h.card_axes
  isOpen_domain := hD'
  stable_domain := hs
  continuousOn := h.continuousOn.mono hD
  isOpen_image U hU hUD := h.isOpen_image U hU (hUD.trans hD)
  eq_iff x hx y hy := h.eq_iff x (hD hx) y (hD hy)
  mem_iff x hx := h.mem_iff x (hD hx)
  contMDiffAt x hx := h.contMDiffAt x (hD hx)
  bijective_mfderiv x hx := h.bijective_mfderiv x (hD hx)

/-- Sign changes of axes on which a point vanishes keep the balls about it. -/
theorem mapsTo_signAct_ball {T : Finset (Fin n)} {x : Coord n} (hx : ∀ k ∈ T, x k = 0)
    {s : Fin n → ℤˣ} (hs : s ∈ signGroup T) (ε : ℝ) :
    MapsTo (signAct s) (Metric.ball x ε) (Metric.ball x ε) := fun y hy => by
  have h : dist (signAct s y) x = dist y x := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    by_cases hk : k ∈ T
    · rcases Int.units_eq_one_or (s k) with h | h <;> simp [signAct, h, hx k hk]
    · simp [signAct, hs.1 k hk]
  rwa [Metric.mem_ball, h]

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {T : M → Finset (Fin n)}
  {c : M → Coord n → M} {x : M → Coord n}

/-- **Bifolds from germs of charts.**  At each point `p` there is a chart `c p` with centre `x p`,
and near the centre the identity lifts to the charts of the points close to `p`. -/
theorem exists_bifoldAtlas
    (h : ∀ p, (∃ D, x p ∈ D ∧ IsBifoldChart I S (T p) D (c p)) ∧ (∀ k ∈ T p, x p k = 0) ∧
      c p (x p) = p)
    (hc : ∀ p, ∀ᶠ y in 𝓝 (x p), ∃ ψ : Coord n → Coord n, ψ y = x (c p y) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ y ∧
        ∀ᶠ r in 𝓝 y, c (c p y) (ψ r) = c p r) :
    ∃ A : BifoldAtlas n I M S,
      ∀ p, ∃ i, x p ∈ A.domain i ∧ A.axes i = T p ∧ A.chart i = c p := by
  have h1 (p : M) : ∃ D, x p ∈ D ∧ IsBifoldChart I S (T p) D (c p) ∧ ∀ y ∈ D,
      ∃ ψ : Coord n → Coord n, ψ y = x (c p y) ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ y ∧
          ∀ᶠ r in 𝓝 y, c (c p y) (ψ r) = c p r := by
    obtain ⟨⟨D, hxD, hD⟩, h0, -⟩ := h p
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (hD.isOpen_domain.mem_nhds hxD) (hc p))
    exact ⟨Metric.ball (x p) ε, Metric.mem_ball_self hε, hD.mono Metric.isOpen_ball
      (fun s hs => mapsTo_signAct_ball h0 hs ε) fun y hy => (hb hy).1, fun y hy => (hb hy).2⟩
  choose D hxD hD hl using h1
  refine ⟨{
    Index := M
    axes := T
    card_axes := fun p => (hD p).card_axes
    domain := D
    isOpen_domain := fun p => (hD p).isOpen_domain
    stable_domain := fun p => (hD p).stable_domain
    chart := c
    continuousOn_chart := fun p => (hD p).continuousOn
    isOpen_image := fun p => (hD p).isOpen_image
    chart_eq_iff := fun p => (hD p).eq_iff
    chart_mem_iff := fun p => (hD p).mem_iff
    exists_chart := fun p => ⟨p, x p, hxD p, (h p).2.2⟩
    contMDiffAt_chart := fun p => (hD p).contMDiffAt
    bijective_mfderiv := fun p => (hD p).bijective_mfderiv
    exists_lift := fun p p' y hy y' hy' e => ?_ }, fun p => ⟨p, hxD p, rfl, rfl⟩⟩
  obtain ⟨α, hα, hα', hαc⟩ := hl p y hy
  obtain ⟨β, hβ, hβ', hβc⟩ := hl p' y' hy'
  rw [e, ← hβ] at hα
  rw [e] at hαc
  have h1 := hβ'.localInverse_isLocalDiffeomorphAt
  have h2 := hβ'.localInverse_eventuallyEq_right
  rw [← hα] at h1 h2
  have h3 := hα'.comp (g := hβ'.localInverse) _ _ h1
  have h4 : (hβ'.localInverse ∘ α) y = y' := by
    rw [Function.comp_apply, hα]
    exact hβ'.localInverse_left_inv hβ'.localInverse_mem_target
  have h5 : Tendsto (hβ'.localInverse ∘ α) (𝓝 y) (𝓝 y') := by
    simpa only [ContinuousAt, h4] using h3.contMDiffAt.continuousAt
  obtain ⟨Φ, hΦ, hΦe⟩ := h3
  obtain ⟨U, hU, hUo, hyU⟩ := mem_nhds_iff.1 (inter_mem ((hD p).isOpen_domain.mem_nhds hy)
    (inter_mem (h5 ((hD p').isOpen_domain.mem_nhds hy')) (inter_mem (Φ.open_source.mem_nhds hΦ)
      (hαc.and ((hα'.contMDiffAt.continuousAt.eventually h2).and (h5.eventually hβc))))))
  refine ⟨U, hβ'.localInverse ∘ α, hUo, hyU, fun r hr => (hU hr).1, h4, fun r hr => (hU hr).2.1,
    ((Φ.contMDiffOn_toFun.congr hΦe).mono fun r hr => (hU hr).2.2.1).contDiffOn, fun r hr => ?_⟩
  obtain ⟨-, -, -, h6, h7, h8⟩ := hU hr
  exact h8.symm.trans ((congrArg _ h7).trans h6)

end FoamBifolds
