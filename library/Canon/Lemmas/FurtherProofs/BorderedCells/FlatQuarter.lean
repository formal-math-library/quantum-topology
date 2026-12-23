/-
A cell near its corners in charts in which the curves are straight lines.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.FlatCharts
import Canon.Lemmas.FloerTheory.BorderedNice.CellGeometry

/-!
# Corners in flat charts

In a flat chart at a corner of a cell the closed disc of the cell lies near the corner in one closed
quarter of the plane.

## Main results

* `FurtherProofs.BorderedCells.exists_flat_quarter`: the quarter.
-/

open Set Filter Metric HeegaardFloer BorderedFloer BorderedFloer.Strips FloerTheory.BorderedNice
open scoped Topology Manifold

noncomputable section

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} (C : Cell H x y ρs n)
include C

omit C in
/-- A corner lies on a lower and an upper curve. -/
theorem mem_curves_of_mem_corners {a : H.Surface} (ha : a ∈ x.1 \ y.1 ∪ y.1 \ x.1) :
    a ∈ H.alphaSet ∩ H.betaSet := by
  rcases ha with h | h
  exacts [⟨(x.2.1 h.1).1.1, (x.2.1 h.1).2⟩, ⟨(y.2.1 h.1).1.1, (y.2.1 h.1).2⟩]

omit C in
/-- A flat chart takes a crossing to zero. -/
theorem flatChart_apply_eq_zero {a : H.Surface} (ha : a ∈ H.alphaSet ∩ H.betaSet)
    {b : OpenPartialHomeomorph H.Surface ℂ} (hb : IsFlatChart H b) (hab : a ∈ b.source) :
    b a = 0 ∧ (∀ p ∈ b.source, p ∈ H.alphaSet ↔ (b p).im = 0) ∧
      ∀ p ∈ b.source, p ∈ H.betaSet ↔ (b p).re = 0 := by
  have hα := hb.alpha.resolve_left fun h => disjoint_left.1 h hab ha.1
  have hβ := hb.beta.resolve_left fun h => disjoint_left.1 h hab ha.2
  exact ⟨Complex.ext ((hβ a hab).1 ha.2) ((hα a hab).1 ha.1), hα, hβ⟩

/-- **At a corner the closed disc is in one quarter** of a flat chart. -/
theorem exists_flat_quarter (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {a : H.Surface} (ha : a ∈ x.1 \ y.1 ∪ y.1 \ x.1) {b : OpenPartialHomeomorph H.Surface ℂ}
    (hb : IsFlatChart H b) (hab : a ∈ b.source) :
    ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      ∀ᶠ p in 𝓝 a, p ∈ C.param '' closedBall 0 1 → 0 ≤ σ * (b p).re ∧ 0 ≤ τ * (b p).im := by
  obtain ⟨hb0, hα, hβ⟩ := flatChart_apply_eq_zero (mem_curves_of_mem_corners ha) hb hab
  obtain ⟨ρ, hρ, hρb⟩ := Metric.isOpen_iff.1 b.open_target 0 (hb0 ▸ b.map_source hab)
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  -- the chart scaled to the unit ball
  set c : OpenPartialHomeomorph (univ : Set H.Surface) ℂ :=
    (Homeomorph.Set.univ H.Surface).toOpenPartialHomeomorph.trans
      ((b.symm.restrOpen (ball 0 ρ) isOpen_ball).symm.transHomeomorph
        (Homeomorph.mulLeft₀ (ρ : ℂ)⁻¹ (inv_ne_zero hρ0)))
  have hcs : ∀ z, (c.symm z : H.Surface) = b.symm (ρ * z) := fun z => by
    show b.symm ((ρ : ℂ)⁻¹⁻¹ * z) = _
    rw [inv_inv]
  have hball : ∀ z : ℂ, (ρ : ℂ) * z ∈ ball (0 : ℂ) ρ ↔ z ∈ ball (0 : ℂ) 1 := fun z => by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ, mul_lt_iff_lt_one_right hρ]
  have hct : c.target = ball 0 1 := by
    ext z
    have h : z ∈ c.target ↔ (ρ : ℂ)⁻¹⁻¹ * z ∈ b.target ∩ ball 0 ρ := by
      simp only [c, OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
        preimage_univ, inter_univ]
      exact Iff.rfl
    rw [h, inv_inv, ← hball z]
    exact ⟨fun h => h.2, fun h => ⟨hρb h, h⟩⟩
  have hc : Manifold3.IsCrossingChart univ H.alphaSet H.betaSet a c := by
    refine ⟨hct, ?_, fun z hz => ?_⟩
    · rw [hcs, mul_zero, ← hb0, b.left_inv hab]
    · have ht := hρb ((hball z).2 hz)
      rw [hcs, hα _ (b.map_target ht), hβ _ (b.map_target ht), b.right_inv ht,
        Complex.im_ofReal_mul, Complex.re_ofReal_mul]
      simp [hρ.ne']
  obtain ⟨j, hj⟩ := C.exists_quarter hn ha hc
  refine ⟨(-1) ^ ((j.val + 1) / 2), (-1) ^ (j.val / 2), neg_one_pow_eq_or ℝ _,
    neg_one_pow_eq_or ℝ _, ?_⟩
  have hev : ∀ᶠ p in 𝓝 a, b p ∈ ball (0 : ℂ) ρ :=
    (b.continuousAt hab).eventually_mem (hb0 ▸ isOpen_ball.mem_nhds (mem_ball_self hρ))
  filter_upwards [hev, b.open_source.mem_nhds hab] with p hp hps hpC
  have he : (ρ : ℂ) * ((ρ : ℂ)⁻¹ * b p) = b p := mul_inv_cancel_left₀ hρ0 _
  have h := hj ((ρ : ℂ)⁻¹ * b p) ((hball _).1 (by rwa [he])) (by rwa [hcs, he, b.left_inv hps])
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_left_comm,
    mul_left_comm _ ρ⁻¹] at h
  exact ⟨(mul_nonneg_iff_of_pos_left (inv_pos.2 hρ)).1 h.1,
    (mul_nonneg_iff_of_pos_left (inv_pos.2 hρ)).1 h.2⟩

end FurtherProofs.BorderedCells
