/-
The bootstrap for quotients of differences of critical connections in axial gauges.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugeQuotient

/-!
# The bootstrap for differences

The critical equation is linear in the gauged gradient and, along the lines of an axial gauge, the
curvature is linear in the form.  Hence the quotients `c (a' - a)` of two families of critical
forms in axial gauges by scalars `c` are bounded of every order as soon as those of the gauged
gradients are bounded and gain one order over those of the forms and curvatures.

## Main results

* `GaugeAnalysis.isBoundedFamily_gaugedForm_sub`: the bootstrap for differences.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb Gauge.RadialGauge

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S}
  {ι : Type} {B B' ν ν' : ι → FrameOneForm A} {u u' : ι → Patch A → Coord 3 → End3}
  {s : Set (Patch A)}

/-- **The bootstrap for differences.** -/
theorem isBoundedFamily_gaugedForm_sub (g : BifoldMetric A) (c : ι → ℝ)
    {P P' : ι → BifoldBundle A} (hB : ∀ t, (P t).IsConnection (B t))
    (hB' : ∀ t, (P' t).IsConnection (B' t)) (hu : ∀ t, ∀ a ∈ s, a.IsGauge (B t) (u t a))
    (hu' : ∀ t, ∀ a ∈ s, a.IsGauge (B' t) (u' t a))
    (hcrit : ∀ t i, ∀ y ∈ A.domain i, ∀ μ,
      starTwo g (curvature (B t)) i y μ + ν t i y μ = 0)
    (hcrit' : ∀ t i, ∀ y ∈ A.domain i, ∀ μ,
      starTwo g (curvature (B' t)) i y μ + ν' t i y μ = 0)
    (h0 : ∀ a ∈ s, ∀ l, ∀ r < 1, IsBoundedFamily 0 (fun t x =>
      c t • (a.gaugedValue (ν' t) (u' t a) l x - a.gaugedValue (ν t) (u t a) l x)) (cube 3 r))
    (hgain : ∀ k, (∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily k (fun t x =>
        c t • (a.gaugedForm (B' t) (u' t a) μ x - a.gaugedForm (B t) (u t a) μ x)) (cube 3 r)) →
      (∀ a ∈ s, ∀ μ d, ∀ r < 1, IsBoundedFamily k (fun t x =>
        c t • (formCurvature (a.gaugedForm (B' t) (u' t a)) μ d x -
          formCurvature (a.gaugedForm (B t) (u t a)) μ d x)) (cube 3 r)) →
      ∀ a ∈ s, ∀ l, ∀ r < 1, IsBoundedFamily (k + 1) (fun t x =>
        c t • (a.gaugedValue (ν' t) (u' t a) l x - a.gaugedValue (ν t) (u t a) l x)) (cube 3 r))
    (k : ℕ) : ∀ a ∈ s, ∀ r < 1, ∀ μ,
      IsBoundedFamily k (fun t x =>
        c t • (a.gaugedForm (B' t) (u' t a) μ x - a.gaugedForm (B t) (u t a) μ x)) (cube 3 r) ∧
      IsBoundedFamily k (fun t x =>
        c t • (a.gaugedValue (ν' t) (u' t a) μ x - a.gaugedValue (ν t) (u t a) μ x))
        (cube 3 r) := by
  have hF : ∀ k, (∀ a ∈ s, ∀ l, ∀ r < 1, IsBoundedFamily k (fun t x =>
      c t • (a.gaugedValue (ν' t) (u' t a) l x - a.gaugedValue (ν t) (u t a) l x)) (cube 3 r)) →
      ∀ a ∈ s, ∀ μ d, ∀ r < 1, IsBoundedFamily k (fun t x =>
        c t • (formCurvature (a.gaugedForm (B' t) (u' t a)) μ d x -
          formCurvature (a.gaugedForm (B t) (u t a)) μ d x)) (cube 3 r) := by
    intro k hk a ha μ d r hr
    refine a.isBoundedFamily_of_pairs g hr
      (F := fun t μ d x => c t • (formCurvature (a.gaugedForm (B' t) (u' t a)) μ d x -
        formCurvature (a.gaugedForm (B t) (u t a)) μ d x))
      (fun l => hk a ha l r hr) (fun t μ d x => ?_) (fun t x hx d => ?_) μ d
    · rw [formCurvature_swap _ μ d, formCurvature_swap _ μ d, ← smul_neg, neg_sub,
        neg_sub_neg]
    · have hx1 : x ∈ cube 3 1 := fun ν => (hx ν).trans hr
      rw [a.formCurvature_gaugedForm g (hB' t) (hcrit' t a.index) (hu' t a ha) hx1,
        a.formCurvature_gaugedForm g (hB t) (hcrit t a.index) (hu t a ha) hx1,
        ← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [← smul_sub, smul_comm]
  have hform : ∀ k, (∀ a ∈ s, ∀ l, ∀ r < 1, IsBoundedFamily k (fun t x =>
      c t • (a.gaugedValue (ν' t) (u' t a) l x - a.gaugedValue (ν t) (u t a) l x)) (cube 3 r)) →
      ∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily k (fun t x =>
        c t • (a.gaugedForm (B' t) (u' t a) μ x - a.gaugedForm (B t) (u t a) μ x))
        (cube 3 r) := by
    intro k hk a ha μ r hr
    have hsub : cube 3 r ⊆ cube 3 1 := fun _ hx ν => (hx ν).trans hr
    have hs : ∀ t ν, ContDiffOn ℝ ∞ (a.gaugedForm (B' t) (u' t a) ν) (cube 3 r) ∧
        ContDiffOn ℝ ∞ (a.gaugedForm (B t) (u t a) ν) (cube 3 r) := fun t ν =>
      ⟨(a.contDiffOn_gaugedForm (hB' t) (hu' t a ha) ν).mono hsub,
        (a.contDiffOn_gaugedForm (hB t) (hu t a ha) ν).mono hsub⟩
    have hax : ∀ (t : ι) (u₀ : Coord 3 → End3) (B₀ : FrameOneForm A),
        a.IsGauge B₀ u₀ → IsAxial (a.gaugedForm B₀ u₀) (cube 3 r) := fun _ _ _ h =>
      ⟨fun x hx => h.2.2.2.1 x (hsub hx), fun x hx => h.2.2.2.2.1 x (hsub hx),
        fun x hx => h.2.2.2.2.2 x (hsub hx)⟩
    have hd : ∀ t ν, ∀ y ∈ cube 3 r, ∀ e, fderiv ℝ (fun x =>
        c t • (a.gaugedForm (B' t) (u' t a) ν x - a.gaugedForm (B t) (u t a) ν x)) y e =
        c t • (fderiv ℝ (a.gaugedForm (B' t) (u' t a) ν) y e -
          fderiv ℝ (a.gaugedForm (B t) (u t a) ν) y e) := fun t ν y hy e => by
      have h1 := ((hs t ν).1.differentiableOn (by simp)).differentiableAt
        ((isOpen_cube r).mem_nhds hy)
      have h2 := ((hs t ν).2.differentiableOn (by simp)).differentiableAt
        ((isOpen_cube r).mem_nhds hy)
      rw [fderiv_fun_const_smul (h1.fun_sub h2), _root_.smul_apply, fderiv_fun_sub h1 h2,
        _root_.sub_apply]
    refine isBoundedFamily_of_axial_lines (a := fun t ν x =>
        c t • (a.gaugedForm (B' t) (u' t a) ν x - a.gaugedForm (B t) (u t a) ν x))
      (fun t ν => ((hs t ν).1.sub (hs t ν).2).const_smul (c t))
      (fun t => ⟨fun x hx => ?_, fun x hx h => ?_, fun x hx h h' => ?_⟩)
      (fun ν => (hF k hk a ha 0 ν r hr).congr fun t x hx => ?_)
      (((hF k hk a ha 1 2 r hr).comp_coordProj 0).congr fun t x hx => ?_) μ
    · simp [(hax t _ _ (hu' t a ha)).1 x hx, (hax t _ _ (hu t a ha)).1 x hx]
    · simp [(hax t _ _ (hu' t a ha)).2.1 x hx h, (hax t _ _ (hu t a ha)).2.1 x hx h]
    · simp [(hax t _ _ (hu' t a ha)).2.2 x hx h h', (hax t _ _ (hu t a ha)).2.2 x hx h h']
    · beta_reduce
      rw [hd t ν x hx, (hax t _ _ (hu' t a ha)).formCurvature_zero hx,
        (hax t _ _ (hu t a ha)).formCurvature_zero hx]
    · beta_reduce
      rw [hd t 2 _ (coordProj_mem_cube hx 0),
        (hax t _ _ (hu' t a ha)).formCurvature_slice ((hs t 1).1.differentiableOn (by simp)) hx,
        (hax t _ _ (hu t a ha)).formCurvature_slice ((hs t 1).2.differentiableOn (by simp)) hx]
  have hall : ∀ k, ∀ a ∈ s, ∀ l, ∀ r < 1, IsBoundedFamily k (fun t x =>
      c t • (a.gaugedValue (ν' t) (u' t a) l x - a.gaugedValue (ν t) (u t a) l x))
      (cube 3 r) := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => exact hgain k (hform k ih) (hF k ih)
  exact fun a ha r hr μ => ⟨hform k (hall k) a ha μ r hr, hall k a ha μ r hr⟩

end GaugeAnalysis
