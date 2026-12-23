/-
Differences of axial gauges of connections and of what is gauged by them.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.Bootstrap
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra

/-!
# Differences of axial gauges

Along the lines of an axial gauge a gauge solves a linear equation whose coefficient is the form,
so the quotients `c (u' - u)` of two axial gauges by scalars `c` are bounded where those of the
forms are, and so are the quotients of gauged one-forms.

## Main results

* `GaugeAnalysis.isBoundedFamily_of_lines`: bounds from the derivatives along the lines of the gauge.
* `GaugeAnalysis.Patch.isBoundedFamily_gauge_sub`: quotients of axial gauges.
* `GaugeAnalysis.Patch.isBoundedFamily_gaugedValue_sub`: quotients of gauged values.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb Gauge.RadialGauge

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- A family is bounded if its derivatives along the three lines of an axial gauge and its values
at the origin are. -/
theorem isBoundedFamily_of_lines {ι : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ} {k : ℕ} {h : ι → Coord 3 → V} (hh : ∀ t, ContDiffOn ℝ ∞ (h t) (cube 3 r))
    (h0 : IsBoundedFamily k
      (fun t x => fderiv ℝ (h t) x (EuclideanSpace.single 0 1)) (cube 3 r))
    (h1 : IsBoundedFamily k
      (fun t x => fderiv ℝ (h t) (coordProj 0 x) (EuclideanSpace.single 1 1)) (cube 3 r))
    (h2 : IsBoundedFamily k (fun t x => fderiv ℝ (h t) (coordProj 0 (coordProj 1 x))
      (EuclideanSpace.single 2 1)) (cube 3 r))
    (h3 : IsBoundedFamily k (fun t _ => h t 0) (cube 3 r)) :
    IsBoundedFamily k h (cube 3 r) := by
  have hc := isOpen_cube (n := 3) r
  have hd : ∀ t (L : Coord 3 →L[ℝ] Coord 3), MapsTo L (cube 3 r) (cube 3 r) →
      ∀ x ∈ cube 3 r, ∀ e, fderiv ℝ (fun y => h t (L y)) x e = fderiv ℝ (h t) (L x) (L e) := by
    intro t L hL x hx e
    rw [show (fun y => h t (L y)) = h t ∘ L from rfl,
      fderiv_comp x (((hh t).differentiableOn (by simp)).differentiableAt (hc.mem_nhds (hL hx)))
        L.differentiableAt, L.fderiv]
    rfl
  refine IsBoundedFamily.of_fderiv_coord 0 hh h0 ?_
  refine IsBoundedFamily.of_fderiv_coord 1
    (fun t => (hh t).comp (coordProj 0).contDiff.contDiffOn fun x hx => coordProj_mem_cube hx 0)
    (h1.congr fun t x hx => ?_) ?_
  · beta_reduce
    rw [hd t (coordProj 0) (fun y hy => coordProj_mem_cube hy 0) x hx]
    simp [coordProj_single]
  refine IsBoundedFamily.of_fderiv_coord 2
    (fun t => (hh t).comp ((coordProj 0).comp (coordProj 1)).contDiff.contDiffOn
      fun x hx => coordProj_mem_cube (coordProj_mem_cube hx 1) 0)
    (h2.congr fun t x hx => ?_) (h3.congr fun t x _ => congrArg (h t) ?_)
  · show fderiv ℝ (fun y => h t (((coordProj 0).comp (coordProj 1)) y)) x _ = _
    rw [hd t ((coordProj 0).comp (coordProj 1))
      (fun y hy => coordProj_mem_cube (coordProj_mem_cube hy 1) 0) x hx]
    simp [coordProj_single]
  · ext i
    fin_cases i <;> simp [coordProj_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S}

namespace Patch

variable (a : Patch A) {ι : Type*} {B B' : ι → FrameOneForm A}
  {u u' : ι → Coord 3 → End3} {r : ℝ}

/-- Axial gauges are bounded. -/
theorem isBoundedFamily_gauge (hr : r ≤ 1) (hu : ∀ t, a.IsGauge (B t) (u t)) :
    IsBoundedFamily 0 u (cube 3 r) :=
  .of_norm_le (isOpen_cube r) (fun t => (hu t).1.mono fun _ hx μ => (hx μ).trans_le hr) (C := 1)
    fun t x hx => norm_le_one_of_isRotation ((hu t).2.1 x fun μ => (hx μ).trans_le hr)

/-- The adjoints of axial gauges are bounded. -/
theorem isBoundedFamily_star_gauge (hr : r ≤ 1) (hu : ∀ t, a.IsGauge (B t) (u t)) :
    IsBoundedFamily 0 (fun t x => star (u t x)) (cube 3 r) :=
  (a.isBoundedFamily_gauge hr hu).clm (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap

/-- The derivative of a gauge along a line where the gauged form vanishes. -/
theorem fderiv_gauge_of_eq_zero {B : FrameOneForm A} {u : Coord 3 → End3} (hu : a.IsGauge B u)
    {x : Coord 3} (hx : x ∈ cube 3 1) {μ : Fin 3} (h : a.gaugedForm B u μ x = 0) :
    fderiv ℝ u x (EuclideanSpace.single μ 1) = -(a.pullForm B μ x * u x) := by
  have hs : ∀ v : End3, v * star v = 1 → star v * a.pullForm B μ x * v +
      star v * fderiv ℝ u x (EuclideanSpace.single μ 1) = 0 →
      fderiv ℝ u x (EuclideanSpace.single μ 1) = -(a.pullForm B μ x * v) := fun v hv e => by
    have e' := congrArg (v * ·) e
    simp only [mul_add, ← mul_assoc, hv, one_mul, mul_zero] at e'
    exact eq_neg_of_add_eq_zero_right e'
  exact hs (u x) (Unitary.mem_iff.1 (mem_unitary_of_isRotation (hu.2.1 x hx))).2 h

/-- **Quotients of axial gauges.**  They are bounded where those of the forms are. -/
theorem isBoundedFamily_gauge_sub
    (hu : ∀ t, a.IsGauge (B t) (u t)) (hu' : ∀ t, a.IsGauge (B' t) (u' t)) (hr : r ≤ 1)
    (c : ι → ℝ) (hd : ∀ μ, IsBoundedFamily 0
      (fun t x => c t • (a.pullForm (B' t) μ x - a.pullForm (B t) μ x)) (cube 3 r)) :
    IsBoundedFamily 0 (fun t x => c t • (u' t x - u t x)) (cube 3 r) := by
  have hsub : cube 3 r ⊆ cube 3 1 := fun _ hx μ => (hx μ).trans_le hr
  have hU : ∀ t, ∀ x ∈ cube 3 1, u t x ∈ unitary End3 := fun t x hx =>
    mem_unitary_of_isRotation ((hu t).2.1 x hx)
  set q : ι → Coord 3 → End3 := fun t x => c t • (star (u t x) * u' t x - 1) with hq
  have hqs : ∀ t, ContDiffOn ℝ ∞ (q t) (cube 3 r) := fun t =>
    (((((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn (hu t).1).mul (hu' t).1).sub
      contDiffOn_const).const_smul (c t)).mono hsub
  have key : ∀ t (y : Coord 3) (μ : Fin 3), y ∈ cube 3 r → a.gaugedForm (B t) (u t) μ y = 0 →
      a.gaugedForm (B' t) (u' t) μ y = 0 →
      fderiv ℝ (q t) y (EuclideanSpace.single μ 1) =
        -(star (u t y) * (c t • (a.pullForm (B' t) μ y - a.pullForm (B t) μ y)) * u' t y) := by
    intro t y μ hy h h'
    have hy1 := hsub hy
    have hd : DifferentiableAt ℝ (u t) y := ((hu t).1.differentiableOn (by simp)).differentiableAt
      ((isOpen_cube 1).mem_nhds hy1)
    have hd' : DifferentiableAt ℝ (u' t) y := ((hu' t).1.differentiableOn
      (by simp)).differentiableAt ((isOpen_cube 1).mem_nhds hy1)
    have e : fderiv ℝ (q t) y (EuclideanSpace.single μ 1) = c t •
        fderiv ℝ (fun z => star (u t z) * u' t z) y (EuclideanSpace.single μ 1) := by
      rw [hq, fderiv_fun_const_smul ((hd.star.fun_mul hd').sub_const 1), _root_.smul_apply,
        fderiv_sub_const]
    rw [e, fderiv_mul_apply hd.star hd', a.fderiv_gauge_of_eq_zero (hu' t) hy1 h',
      fderiv_star_apply_of_unitary (isOpen_cube 1) hd (hU t) hy1,
      a.fderiv_gauge_of_eq_zero (hu t) hy1 h]
    simp only [mul_neg, neg_mul, neg_neg, mul_assoc, (Unitary.mem_iff.1 (hU t y hy1)).2, mul_one,
      mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
    rw [← smul_neg, neg_sub, neg_add_eq_sub]
  have hb : ∀ μ, IsBoundedFamily 0 (fun t x =>
      -(star (u t x) * (c t • (a.pullForm (B' t) μ x - a.pullForm (B t) μ x)) * u' t x))
      (cube 3 r) := fun μ =>
    (((a.isBoundedFamily_star_gauge hr hu).mul (hd μ)).mul
      (a.isBoundedFamily_gauge hr hu')).clm (-ContinuousLinearMap.id ℝ End3)
  have hq0 : IsBoundedFamily 0 q (cube 3 r) := by
    refine isBoundedFamily_of_lines hqs ((hb 0).congr fun t x hx => ?_)
      (((hb 1).comp_coordProj 0).congr fun t x hx => ?_)
      ((((hb 2).comp_coordProj 0).comp_coordProj 1).congr fun t x hx => ?_)
      ((IsBoundedFamily.const (isOpen_cube r) (0 : End3)).congr fun t x hx => ?_)
    · exact key t x 0 hx ((hu t).2.2.2.1 x (hsub hx)) ((hu' t).2.2.2.1 x (hsub hx))
    · have hy := coordProj_mem_cube hx 0
      have h0 : coordProj 0 x 0 = 0 := by simp [coordProj_apply]
      exact key t _ 1 hy ((hu t).2.2.2.2.1 _ (hsub hy) h0) ((hu' t).2.2.2.2.1 _ (hsub hy) h0)
    · have hy := coordProj_mem_cube (coordProj_mem_cube hx 1) 0
      have h0 : coordProj 0 (coordProj 1 x) 0 = 0 := by simp [coordProj_apply]
      have h1 : coordProj 0 (coordProj 1 x) 1 = 0 := by simp [coordProj_apply]
      exact key t _ 2 hy ((hu t).2.2.2.2.2 _ (hsub hy) h0 h1)
        ((hu' t).2.2.2.2.2 _ (hsub hy) h0 h1)
    · simp [hq, (hu t).2.2.1, (hu' t).2.2.1]
  refine ((a.isBoundedFamily_gauge hr hu).mul hq0).congr fun t x hx => ?_
  simp only [hq, mul_smul_comm, mul_sub, ← mul_assoc, (Unitary.mem_iff.1 (hU t x (hsub hx))).2,
    one_mul, mul_one]

/-- **Quotients of gauged values.** -/
theorem isBoundedFamily_gaugedValue_sub {ν ν' : ι → FrameOneForm A}
    (hu : ∀ t, a.IsGauge (B t) (u t)) (hu' : ∀ t, a.IsGauge (B' t) (u' t)) (hr : r ≤ 1)
    (c : ι → ℝ) {l : Fin 3}
    (hν : IsBoundedFamily 0 (fun t x => ν t a.index (a.toFun x) l) (cube 3 r))
    (hν' : IsBoundedFamily 0 (fun t x => ν' t a.index (a.toFun x) l) (cube 3 r))
    (hd : IsBoundedFamily 0
      (fun t x => c t • (ν' t a.index (a.toFun x) l - ν t a.index (a.toFun x) l)) (cube 3 r))
    (hg : IsBoundedFamily 0 (fun t x => c t • (u' t x - u t x)) (cube 3 r)) :
    IsBoundedFamily 0
      (fun t x => c t • (a.gaugedValue (ν' t) (u' t) l x - a.gaugedValue (ν t) (u t) l x))
      (cube 3 r) := by
  refine ((((hg.clm (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap).mul hν').mul
    (a.isBoundedFamily_gauge hr hu')).add ((((a.isBoundedFamily_star_gauge hr hu).mul hd).mul
    (a.isBoundedFamily_gauge hr hu')).add (((a.isBoundedFamily_star_gauge hr hu).mul hν).mul
      hg))).congr fun t x _ => ?_
  simp only [gaugedValue, Gauge.RadialGauge.conj]
  show _ = star (c t • (u' t x - u t x)) * _ * _ + _
  simp only [star_smul, star_trivial, star_sub, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    ← smul_add]
  abel_nf

end Patch

end GaugeAnalysis
