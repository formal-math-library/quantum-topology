/-
The gradient of a perturbation on a manifold is tame.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameBasic
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameChange
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameGaugedField

/-!
# The gradient of a perturbation is tame

For an empty singular set the gradient of a perturbation is tame on patches that cover the
manifold: in gauges it is bounded of one order more than the forms and their curvatures, since the
weight fields of the loops and the changes of gauge are.

## Main results

* `GaugeAnalysis.isBoundedFamily_carriedGain`, `GaugeAnalysis.isBoundedFamily_carriedGain_sub`: the terms
  of the gradient.
* `GaugeAnalysis.isTamePerturbation`.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {A : BifoldAtlas 3 I M (∅ : Set M)} {U w : Set M}
  {s : Set (Patch A)} {ι : Type*} {P : ι → BifoldBundle A} (D : CylinderDatum A U w)
  {L : ∀ n, SpinLift (P n) (U \ (∅ ∪ w))} {B B' : ι → FrameOneForm A}
  {u u' : ι → Patch A → Coord 3 → End3} {k : ℕ}
  (hs : ∀ m : M, ∃ a ∈ s, m ∈ a.point '' cube 3 (1 / 2)) (g : BifoldMetric A)
  (kl : Fin D.l) {ρ : ℝ × Coord 2 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
  (hρO : tsupport ρ ⊆ univ ×ˢ Metric.ball 0 1)
  (hB : ∀ n, (P n).IsConnection (B n)) (hu : ∀ n, ∀ a ∈ s, a.IsGauge (B n) (u n a))
  (hform : ∀ a ∈ s, ∀ μ, ∀ r < 1,
    IsBoundedFamily k (fun n => a.gaugedForm (B n) (u n a) μ) (cube 3 r))
  (hcurv : ∀ a ∈ s, ∀ μ d, ∀ r < 1,
    IsBoundedFamily k (fun n => formCurvature (a.gaugedForm (B n) (u n a)) μ d) (cube 3 r))
  {ν ν' : ι → FrameOneForm A}
  (hν : ∀ n, IsPushForm g (P n) (fun p => D.q kl p.1 p.2) ρ (carriedField D (L n) (B n) kl) (ν n))
  {a : Patch A} (ha : a ∈ s) {r : ℝ} (hr : r < 1) (l : Fin 3)

include hs hρ hρc hρO hB hu hform hcurv hν ha hr

/-- **The pushed fields of one loop in gauges** are bounded of one order more than the forms and
their curvatures. -/
theorem isBoundedFamily_carriedGain :
    IsBoundedFamily (k + 1) (fun n => a.gaugedValue (ν n) (u n a) l) (cube 3 r) := by
  obtain ⟨m, b, hcov, hb⟩ := exists_gaugedBoxes D hs kl hρc hρO
  have hr' : max r (1 / 2) < 1 := max_lt hr (by norm_num)
  exact isBoundedFamily_gaugedPush g b hρ hρc hcov (fun i => (hb i).2)
    (fun n => isTorusWeight_carriedField D (hB n) kl) hν a (le_max_left _ _) hr'.le
    (le_max_right _ _) (fun n i => (hu n _ (hb i).1.1).2.1)
    (fun i => isBoundedFamily_gaugedWeight D hs hB hu hform hcurv kl (b i) (hb i).1)
    (fun i => Patch.isBoundedFamily_change hB hu hform ha (hb i).1.1 hr') l

/-- **Quotients of differences of the pushed fields of one loop in gauges**. -/
theorem isBoundedFamily_carriedGain_sub (hB' : ∀ n, (P n).IsConnection (B' n))
    (hu' : ∀ n, ∀ a ∈ s, a.IsGauge (B' n) (u' n a))
    (hform' : ∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun n => a.gaugedForm (B' n) (u' n a) μ) (cube 3 r))
    (hcurv' : ∀ a ∈ s, ∀ μ d, ∀ r < 1,
      IsBoundedFamily k (fun n => formCurvature (a.gaugedForm (B' n) (u' n a)) μ d) (cube 3 r))
    (hν' : ∀ n,
      IsPushForm g (P n) (fun p => D.q kl p.1 p.2) ρ (carriedField D (L n) (B' n) kl) (ν' n))
    (c : ι → ℝ) (hdu : ∀ a ∈ s, ∀ r < 1,
      IsBoundedFamily 0 (fun n x => c n • (u' n a x - u n a x)) (cube 3 r))
    (hdform : ∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily k (fun n x =>
      c n • (a.gaugedForm (B' n) (u' n a) μ x - a.gaugedForm (B n) (u n a) μ x)) (cube 3 r))
    (hdcurv : ∀ a ∈ s, ∀ μ d, ∀ r < 1, IsBoundedFamily k (fun n x =>
      c n • (formCurvature (a.gaugedForm (B' n) (u' n a)) μ d x -
        formCurvature (a.gaugedForm (B n) (u n a)) μ d x)) (cube 3 r)) :
    IsBoundedFamily (k + 1) (fun n x =>
      c n • (a.gaugedValue (ν' n) (u' n a) l x - a.gaugedValue (ν n) (u n a) l x)) (cube 3 r) := by
  obtain ⟨m, b, hcov, hb⟩ := exists_gaugedBoxes D hs kl hρc hρO
  have hr' : max r (1 / 2) < 1 := max_lt hr (by norm_num)
  exact isBoundedFamily_gaugedPush_sub g b hρ hρc hcov (fun i => (hb i).2)
    (fun n => isTorusWeight_carriedField D (hB n) kl) hν a
    (fun n => isTorusWeight_carriedField D (hB' n) kl) hν' c (le_max_left _ _) hr'.le
    (le_max_right _ _) (fun n i => (hu n _ (hb i).1.1).2.1) (fun n i => (hu' n _ (hb i).1.1).2.1)
    (fun i => isBoundedFamily_gaugedWeight D hs hB hu hform hcurv kl (b i) (hb i).1)
    (fun i => isBoundedFamily_gaugedWeight D hs hB' hu' hform' hcurv' kl (b i) (hb i).1)
    (fun i => isBoundedFamily_gaugedWeight_sub D hs hB hu hform hcurv hB' hu' hform' hcurv' c hdu
      hdform hdcurv kl (b i) (hb i).1)
    (fun i => Patch.isBoundedFamily_change hB hu hform ha (hb i).1.1 hr')
    (fun i => Patch.isBoundedFamily_change hB' hu' hform' ha (hb i).1.1 hr')
    (fun i => Patch.isBoundedFamily_change_sub hB hu hform ha (hb i).1.1 hr' hB' hu' hform' c hdu
      hdform) l

omit hs hρ hρc hρO hB hu hform hcurv hν ha hr [IsManifold I ∞ M] [T2Space M] in
/-- The gauged value is linear in the form. -/
theorem Patch.gaugedValue_smul_add (a : Patch A) (e : ℝ) (V W : FrameOneForm A)
    (v : Coord 3 → End3) (l : Fin 3) (x : Coord 3) :
    a.gaugedValue (e • V + W) v l x = e • a.gaugedValue V v l x + a.gaugedValue W v l x := by
  simp [Patch.gaugedValue, Gauge.RadialGauge.conj, mul_add, add_mul]

omit hs hρ hρc hρO hB hu hform hcurv hν ha hr [IsManifold I ∞ M] [T2Space M] in
/-- The gauged value of a sum of forms. -/
theorem Patch.gaugedValue_sum {κ : Type*} [Fintype κ] (a : Patch A) (V : κ → FrameOneForm A)
    (v : Coord 3 → End3) (l : Fin 3) (x : Coord 3) :
    a.gaugedValue (∑ j, V j) v l x = ∑ j, a.gaugedValue (V j) v l x := by
  simp [Patch.gaugedValue, Gauge.RadialGauge.conj, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_apply]

omit hρ hρc hρO hB hu hform hcurv hν ha hr in
include hs in
/-- **The gradient of a perturbation is tame** on patches that cover the manifold. -/
theorem isTamePerturbation (π : Perturbation A U w) : IsTamePerturbation g π s where
  isGradient := isGradient_gradient_tame g π
  differentiableAt := differentiableAt_gradient_line g π
  bounded := isBoundedFamily_gradient hs g π
  lipschitz := isBoundedFamily_gradient_sub hs g π
  gain := fun P L B u k hB hu hform hcurv a ha l r hr => by
    obtain ⟨ρ, hρ, h⟩ := exists_gradientTerms g π
    choose ν hν hνp using fun t => h (P t) (L t) (B t) (hB t)
    have hterm : ∀ D kl, IsBoundedFamily (k + 1)
        (fun t => a.gaugedValue (ν t D kl) (u t a) l) (cube 3 r) := fun D kl =>
      isBoundedFamily_carriedGain D hs g kl (hρ D).1 (hρ D).2.1 (hρ D).2.2 hB hu hform hcurv
        (fun t => hνp t D kl) ha hr l
    simp only [hν]
    clear hν h
    induction π with
    | nil =>
      exact (IsBoundedFamily.const (isOpen_cube r) (0 : End3)).congr fun t x _ => by
        simp [Patch.gaugedValue, Gauge.RadialGauge.conj]
    | cons e π ih =>
      refine (((IsBoundedFamily.sum Finset.univ (isOpen_cube r) fun kl _ => hterm e.2 kl).clm
        (e.1 • ContinuousLinearMap.id ℝ End3)).add ih).congr fun t x _ => ?_
      simp only [List.map_cons, List.sum_cons, Patch.gaugedValue_smul_add, Patch.gaugedValue_sum,
        _root_.smul_apply, ContinuousLinearMap.id_apply]
  gain_sub := fun P L B B' u u' c k hB hB' hu hu' hform hcurv hdu hdform hdcurv a ha l r hr => by
    obtain ⟨ρ, hρ, h⟩ := exists_gradientTerms g π
    choose ν hν hνp using fun t => h (P t) (L t) (B t) (hB t)
    choose ν' hν' hνp' using fun t => h (P t) (L t) (B' t) (hB' t)
    have hterm : ∀ D kl, IsBoundedFamily (k + 1) (fun t x => c t •
        (a.gaugedValue (ν' t D kl) (u' t a) l x - a.gaugedValue (ν t D kl) (u t a) l x))
          (cube 3 r) := fun D kl =>
      isBoundedFamily_carriedGain_sub D hs g kl (hρ D).1 (hρ D).2.1 (hρ D).2.2 hB hu
        (fun a ha μ r hr => (hform a ha μ r hr).1) (fun a ha μ d r hr => (hcurv a ha μ d r hr).1)
        (fun t => hνp t D kl) ha hr l hB' hu' (fun a ha μ r hr => (hform a ha μ r hr).2)
        (fun a ha μ d r hr => (hcurv a ha μ d r hr).2) (fun t => hνp' t D kl) c hdu hdform hdcurv
    simp only [hν, hν']
    clear hν hν' h
    induction π with
    | nil =>
      exact (IsBoundedFamily.const (isOpen_cube r) (0 : End3)).congr fun t x _ => by
        simp [Patch.gaugedValue, Gauge.RadialGauge.conj]
    | cons e π ih =>
      refine (((IsBoundedFamily.sum Finset.univ (isOpen_cube r) fun kl _ => hterm e.2 kl).clm
        (e.1 • ContinuousLinearMap.id ℝ End3)).add ih).congr fun t x _ => ?_
      simp only [List.map_cons, List.sum_cons, Patch.gaugedValue_smul_add, Patch.gaugedValue_sum,
        ← Finset.smul_sum, Finset.sum_sub_distrib, _root_.smul_apply, ContinuousLinearMap.id_apply,
        smul_sub, smul_add, smul_comm e.1 (c t)]
      abel

end GaugeAnalysis

end
