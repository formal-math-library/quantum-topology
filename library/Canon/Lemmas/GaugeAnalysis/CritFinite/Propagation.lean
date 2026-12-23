/-
Bounds on families of maps carried along one coordinate through charts.
-/
import Mathlib.Topology.Connected.Clopen
import Canon.Lemmas.GaugeAnalysis.CritFinite.TransportBounds

/-!
# Propagation of bounds along time

Families of maps are read in charts that cover a product of an interval and an open set.  If
boundedness near a point passes between the charts and, within one chart, from a slice of a small
box to the box, then bounds near the slice at one time give bounds in all charts.

## Main results

* `GaugeAnalysis.IsBoundedFamily.of_locally`: local bounds give bounds on relatively compact sets.
* `GaugeAnalysis.IsBoundedFamily.of_propagation`: bounds carried along time.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis.IsBoundedFamily

universe u

variable {ι : Type*} {k : ℕ}

/-- **Local bounds.**  A family that is bounded near each point of the compact closure of an open
set is bounded on the set. -/
theorem of_locally {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ι → E → F} {W : Set E} (hW : IsOpen W) (hWc : IsCompact (closure W))
    (h : ∀ x ∈ closure W, ∃ N ∈ 𝓝 x, IsBoundedFamily k f N) : IsBoundedFamily k f W := by
  choose! N hN hb using h
  obtain ⟨t, ht, hcov⟩ := hWc.elim_nhds_subcover N fun x hx => hN x hx
  choose! C hC0 hC using fun x (hx : x ∈ closure W) => (hb x hx).exists_bound
  refine ⟨hW, fun a x hx => ?_, ∑ x ∈ t, C x, Finset.sum_nonneg fun x hx => hC0 x (ht x hx),
    fun a l hl x hx => ?_⟩
  · exact ((hb x (subset_closure hx)).contDiffAt a
      (mem_of_mem_nhds (hN x (subset_closure hx)))).contDiffWithinAt
  · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov (subset_closure hx))
    exact (hC z (ht z hz) a l hl x hxz).trans
      (Finset.single_le_sum (fun i hi => hC0 i (ht i hi)) hz)

variable {Y V : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Bounds carried along time.**  Let families `f a`, `a ∈ s`, be given on open sets `D a` that
cover `Ioo t₁ t₂ ×ˢ Ω`, let local boundedness pass from one to another and let, for each, bounds
on a slice of a box with compact closure in its set give bounds on the box.  If some `f a` is
bounded near each point of the slice at `t₀`, all are bounded on relatively compact sets. -/
theorem of_propagation {κ : Type*} {s : Set κ} {D : κ → Set (ℝ × Y)} {f : κ → ι → ℝ × Y → V}
    {t₁ t₂ t₀ : ℝ} {Ω : Set Y} (hΩ : IsOpen Ω) (ht₀ : t₀ ∈ Ioo t₁ t₂)
    (hD : ∀ a ∈ s, IsOpen (D a)) (hcover : ∀ p ∈ Ioo t₁ t₂ ×ˢ Ω, ∃ a ∈ s, p ∈ D a)
    (hchange : ∀ a ∈ s, ∀ b ∈ s, ∀ p ∈ Ioo t₁ t₂ ×ˢ Ω, p ∈ D a → p ∈ D b →
      (∃ N ∈ 𝓝 p, IsBoundedFamily k (f a) N) → ∃ N ∈ 𝓝 p, IsBoundedFamily k (f b) N)
    (hstep : ∀ a ∈ s, ∀ (σ₁ σ₂ τ : ℝ) (O : Set Y), IsOpen O → IsCompact (closure O) →
      τ ∈ Ioo σ₁ σ₂ → Icc σ₁ σ₂ ×ˢ closure O ⊆ Ioo t₁ t₂ ×ˢ Ω ∩ D a →
      IsBoundedFamily k (fun n z => f a n (τ, z)) O → IsBoundedFamily k (f a) (Ioo σ₁ σ₂ ×ˢ O))
    (h0 : ∀ y ∈ Ω, ∃ a ∈ s, (t₀, y) ∈ D a ∧
      ∃ N ∈ 𝓝 y, IsBoundedFamily k (fun n z => f a n (t₀, z)) N)
    {a : κ} (ha : a ∈ s) {W : Set (ℝ × Y)} (hW : IsOpen W) (hWc : IsCompact (closure W))
    (hWD : closure W ⊆ Ioo t₁ t₂ ×ˢ Ω ∩ D a) : IsBoundedFamily k (f a) W := by
  have : ProperSpace Y := FiniteDimensional.proper_real Y
  have hbox : ∀ b ∈ s, ∀ p ∈ Ioo t₁ t₂ ×ˢ Ω ∩ D b, ∃ ε > 0, Icc (p.1 - ε) (p.1 + ε) ×ˢ
      closure (Metric.ball p.2 ε) ⊆ Ioo t₁ t₂ ×ˢ Ω ∩ D b := fun b hb p hp => by
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((isOpen_Ioo.prod hΩ).inter (hD b hb)).mem_nhds hp)
    refine ⟨ε, hε, (Set.prod_mono ?_ Metric.closure_ball_subset_closedBall).trans
      ((closedBall_prod_same p.1 p.2 ε).trans_subset hsub)⟩
    rw [Real.closedBall_eq_Icc]
  have hslice : ∀ {b : κ} {τ : ℝ} {y : Y}, (∃ N ∈ 𝓝 (τ, y), IsBoundedFamily k (f b) N) →
      ∀ ε > 0, ∃ r > 0, r ≤ ε ∧ IsBoundedFamily k (fun n z => f b n (τ, z)) (Metric.ball y r) := by
    rintro b τ y ⟨N, hN, hb⟩ ε hε
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 hN
    refine ⟨min r ε, lt_min hr hε, min_le_right _ _, ?_⟩
    have hbox : IsBoundedFamily k (f b) (Ioo (τ - r) (τ + r) ×ˢ Metric.ball y (min r ε)) :=
      hb.mono (isOpen_Ioo.prod Metric.isOpen_ball) ((Set.prod_mono (Real.ball_eq_Ioo τ r).ge
        (Metric.ball_subset_ball (min_le_left _ _))).trans
          ((ball_prod_same τ y r).trans_subset hsub))
    exact hbox.slice Metric.isOpen_ball ⟨by linarith, by linarith⟩
  suffices hgood : ∀ p ∈ Ioo t₁ t₂ ×ˢ Ω, ∀ b ∈ s, p ∈ D b →
      ∃ N ∈ 𝓝 p, IsBoundedFamily k (f b) N from
    of_locally hW hWc fun x hx => hgood x (hWD hx).1 a ha (hWD hx).2
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  set G : ℝ → Prop := fun τ => ∀ b ∈ s, (τ, y) ∈ D b → ∃ N ∈ 𝓝 (τ, y), IsBoundedFamily k (f b) N
  have hlocal : ∀ τ ∈ Ioo t₁ t₂, ∃ ε > 0, ∀ σ ∈ Ioo (τ - ε) (τ + ε), ∀ σ' ∈ Ioo (τ - ε) (τ + ε),
      G σ → G σ' := fun τ hτ => by
    obtain ⟨b, hb, hbp⟩ := hcover (τ, y) ⟨hτ, hy⟩
    obtain ⟨ε, hε, hsub⟩ := hbox b hb (τ, y) ⟨⟨hτ, hy⟩, hbp⟩
    refine ⟨ε, hε, fun σ hσ σ' hσ' hG => ?_⟩
    have hin : ∀ ρ ∈ Ioo (τ - ε) (τ + ε), (ρ, y) ∈ Ioo t₁ t₂ ×ˢ Ω ∩ D b := fun ρ hρ =>
      hsub ⟨Ioo_subset_Icc_self hρ, subset_closure (Metric.mem_ball_self hε)⟩
    obtain ⟨r, hr, hrε, hrb⟩ := hslice (hG b hb (hin σ hσ).2) ε hε
    have hB := hstep b hb _ _ σ _ Metric.isOpen_ball
      ((isCompact_closedBall y r).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall) hσ
      ((Set.prod_mono subset_rfl (closure_mono (Metric.ball_subset_ball hrε))).trans hsub) hrb
    exact fun b' hb' hb'p => hchange b hb b' hb' _ (hin σ' hσ').1 (hin σ' hσ').2 hb'p
      ⟨_, (isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨hσ', Metric.mem_ball_self hr⟩, hB⟩
  have hstart : G t₀ := fun b hb hbp => by
    obtain ⟨c, hc, hcp, N, hN, hcN⟩ := h0 y hy
    obtain ⟨ε, hε, hsub⟩ := hbox c hc (t₀, y) ⟨⟨ht₀, hy⟩, hcp⟩
    obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_ball.mem_iff.1 hN
    have hB := hstep c hc _ _ t₀ (Metric.ball y (min r ε)) Metric.isOpen_ball
      ((isCompact_closedBall y _).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall) (by constructor <;> linarith)
      ((Set.prod_mono subset_rfl
        (closure_mono (Metric.ball_subset_ball (min_le_right _ _)))).trans hsub)
      (hcN.mono Metric.isOpen_ball ((Metric.ball_subset_ball (min_le_left _ _)).trans hrN))
    exact hchange c hc b hb _ ⟨ht₀, hy⟩ hcp hbp ⟨_, (isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
      ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self (lt_min hr hε)⟩, hB⟩
  refine isPreconnected_Ioo.induction₂' (fun σ σ' => G σ → G σ') (fun τ hτ => ?_)
    (fun _ _ _ _ _ _ h h' hG => h' (h hG)) ht₀ ht hstart
  obtain ⟨ε, hε, hloc⟩ := hlocal τ hτ
  have hτε : τ ∈ Ioo (τ - ε) (τ + ε) := ⟨by linarith, by linarith⟩
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hτε)] with σ hσ
  exact ⟨hloc τ hτε σ hσ, hloc σ hσ τ hτε⟩

end GaugeAnalysis.IsBoundedFamily

end
