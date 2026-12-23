/-
Bounded sections over a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.InteriorBound
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.BoundedSection
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Truncate.Core
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Tail

/-!
# Bounded sections over cylinders over orbifolds

A bundle over a cylinder which is the same at all times has bounded curvature, and its smooth
sections which are constant far out are bounded with all their derivatives.  A section in `L⁴` which
is bounded with its derivative tends to zero.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_isCurvatureBound_of_translate`: the curvature.
* `FurtherProofs.Orbifold.MetricBundle.isBounded_of_forall_eq`: constant sections.
* `FurtherProofs.Orbifold.MetricBundle.IsBounded.exists_norm_le_of_memLp`: the decay.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (mapForm translate)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {f g : M → V}

/-- Sums of bounded sections are bounded. -/
theorem IsBounded.add (hf : F.IsBounded f) (hg : F.IsBounded g) :
    F.IsBounded fun x => f x + g x := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  refine ⟨hf.isSmooth.add hg.isSmooth, C + D, fun x => ⟨norm_add_le_of_le (hC x).1 (hD x).1, ?_⟩⟩
  rw [gradient_add (hf.isSmooth.isDiffAt x) (hg.isSmooth.isDiffAt x)]
  exact norm_add_le_of_le (hC x).2 (hD x).2

variable [FiniteDimensional ℝ V] {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [FiniteDimensional ℝ V'] {F' : MetricBundle T V'} {L : V →ₗ[ℝ] V'}

/-- Larger bounds of the curvature. -/
theorem IsCurvatureBound.mono {R R' : ℝ} (h : F.IsCurvatureBound R)
    (hR : R ≤ R') : F.IsCurvatureBound R' :=
  ⟨h.nonneg.trans hR, fun u hu i j x => (h.norm_extDeriv_le u hu i j x).trans
    (mul_le_mul_of_nonneg_right hR (norm_nonneg _))⟩

omit [FiniteDimensional ℝ V'] in
/-- Parallel maps and the covariant derivative. -/
theorem gradient_map (hL : IsParallel F F' L) (hf : F.IsSmooth f) :
    F'.gradient (fun x => L (f x)) = fun x => mapForm n L (F.gradient f x) :=
  funext fun x => PiLp.ext fun i => hL.deriv (hf.isDiffAt x) i

/-- Parallel maps carry bounded sections to bounded sections. -/
theorem IsBounded.map (hf : F.IsBounded f) (hL : IsParallel F F' L) :
    F'.IsBounded fun x => L (f x) := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  refine ⟨hL.isSmooth hf.isSmooth, max (‖L.toContinuousLinearMap‖ * C)
    (‖(mapForm n L).toContinuousLinearMap‖ * C), fun x => ⟨?_, ?_⟩⟩
  · exact (L.toContinuousLinearMap.le_of_opNorm_le_of_le le_rfl (hC x).1).trans (le_max_left _ _)
  · rw [gradient_map hL hf.isSmooth]
    exact ((mapForm n L).toContinuousLinearMap.le_of_opNorm_le_of_le le_rfl (hC x).2).trans
      (le_max_right _ _)

end General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N] {n : ℕ}
  {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T.cylinder V}
  (hF : ∀ c, F.IsIdentification F (translate N c))

section Bound

include hF

/-- **The curvature** of a bundle over a cylinder which is the same at all times is bounded. -/
theorem exists_isCurvatureBound_of_translate : ∃ R, F.IsCurvatureBound R := by
  obtain ⟨C, hC⟩ := F.exists_norm_curvatureMap_le
    (isCompact_singleton.prod isCompact_univ : IsCompact (({0} : Set ℝ) ×ˢ (univ : Set N)))
  refine ⟨|C|, isCurvatureBound_of_curvatureMap (abs_nonneg C) fun p i j => ?_⟩
  rw [(hF (-p.1)).curvatureMap_eq (mem_univ p)]
  exact (hC _ ⟨mem_singleton_iff.2 (add_neg_cancel p.1), mem_univ _⟩ i j).trans (le_abs_self C)

/-- The map `f` does not depend on the time after `R` and before `-R`. -/
private def IsConstant {W : Type*} (R : ℝ) (f : ℝ × N → W) : Prop :=
  ∀ s t y, (R ≤ s ∧ R ≤ t ∨ s ≤ -R ∧ t ≤ -R) → f (s, y) = f (t, y)

omit [CompactSpace N] in
private theorem isConstant_gradient {f : ℝ × N → V} (hf : F.IsSmooth f) {R : ℝ}
    (h : IsConstant R f) : IsConstant (R + 1) (F.gradient f) := by
  intro s t y hst
  have h1 := (hF (t - s)).gradient_comp (mem_univ (s, y)) (hf.isDiffAt _)
  have h2 : translate N (t - s) (s, y) = (t, y) := Prod.ext (add_sub_cancel s t) rfl
  rw [h2] at h1
  rw [← h1]
  refine gradient_congr ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds s one_pos)]
    with q hq
  have hq' := abs_lt.1 ((Real.dist_eq q.1 s).symm.trans_lt hq)
  refine h q.1 (q.1 + (t - s)) q.2 ?_
  rcases hst with hst | hst
  · exact .inl ⟨by linarith, by linarith⟩
  · exact .inr ⟨by linarith, by linarith⟩

omit [I.Boundaryless] [FiniteDimensional ℝ V] hF in
private theorem exists_norm_le_of_isConstant {W : Type*} [NormedAddCommGroup W] {f : ℝ × N → W}
    (hf : Continuous fun p => ‖f p‖) {R : ℝ} (h : IsConstant R f) : ∃ C, ∀ p, ‖f p‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -|R|) (b := |R|)).prod
    (isCompact_univ (X := N))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, fun ⟨t, y⟩ => ?_⟩
  have hR := le_abs_self R
  have hR' := neg_abs_le R
  have h1 (s : ℝ) (hs : |s| ≤ |R|) : ‖f (s, y)‖ ≤ C :=
    (norm_norm _).symm.trans_le (hC (s, y) ⟨abs_le.1 hs, mem_univ _⟩)
  rcases le_or_gt |t| |R| with ht | ht
  · exact h1 t ht
  rcases lt_abs.1 ht with ht | ht
  · rw [h t |R| y (.inl ⟨hR.trans ht.le, hR⟩)]
    exact h1 _ (abs_abs R).le
  · rw [h t (-|R|) y (.inr ⟨le_neg.2 (hR.trans ht.le), neg_le_neg hR⟩)]
    exact h1 _ (by rw [abs_neg, abs_abs])

/-- **Sections which are constant far out** are bounded with all their derivatives. -/
theorem isBounded_of_forall_eq {f : ℝ × N → V} (hf : F.IsSmooth f) {R : ℝ}
    (h : ∀ s t y, (R ≤ s ∧ R ≤ t ∨ s ≤ -R ∧ t ≤ -R) → f (s, y) = f (t, y)) :
    F.IsBounded f ∧ F.forms.IsBounded (F.gradient f) := by
  have hg := isSmooth_gradient hf
  have h1 := isConstant_gradient hF hf h
  have h2 := isConstant_gradient (fun c => (hF c).forms) hg h1
  obtain ⟨C, hC⟩ := exists_norm_le_of_isConstant hf.continuous_norm h
  obtain ⟨D, hD⟩ := exists_norm_le_of_isConstant hg.continuous_norm h1
  obtain ⟨K, hK⟩ := exists_norm_le_of_isConstant (isSmooth_gradient hg).continuous_norm h2
  exact ⟨⟨hf, max C D, fun p => ⟨(hC p).trans (le_max_left _ _), (hD p).trans (le_max_right _ _)⟩⟩,
    hg, max D K, fun p => ⟨(hD p).trans (le_max_left _ _), (hK p).trans (le_max_right _ _)⟩⟩

end Bound

open PropertyP (IsDiracSymbol)

/-- **Bounded sections in `L⁴` tend to zero** far out. -/
theorem IsBounded.exists_norm_le_of_memLp [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
    [BorelSpace N] [T2Space N] {T : MetricFrame I N 3} {F : MetricBundle T.cylinder V}
    (hF : ∀ c, F.IsIdentification F (translate N c)) {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F' : MetricBundle T.cylinder W}
    {γ : Fin 4 → V →L[ℝ] W} (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    {v : ℝ × N → V} (hv : F.IsBounded v) (hv4 : MemLp v 4 T.cylinder.volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ t, R ≤ |t| → ∀ y, ‖v (t, y)‖ ≤ δ := by
  obtain ⟨C, hC⟩ := hv.exists_bound
  have hB (x : ℝ × N) : ‖∑ i, γ i (F.deriv i v x)‖ ≤ (∑ i, ‖γ i‖) * |C| := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (γ i).le_of_opNorm_le_of_le le_rfl
      ((PiLp.norm_apply_le (F.gradient v x) i).trans ((hC x).2.trans (le_abs_self C))))
  obtain ⟨ε, hε, h1⟩ := h.exists_norm_le_of_eLpNorm_le hγ (K := {0} ×ˢ univ)
    (O := Ioo (-1) 1 ×ˢ univ) (isCompact_singleton.prod isCompact_univ)
    (isOpen_Ioo.prod isOpen_univ) (prod_mono (by simp) subset_rfl)
    (by positivity : 0 ≤ (∑ i, ‖γ i‖) * |C|) hδ
  obtain ⟨S, hS⟩ := ((PropertyP.tendsto_eLpNorm_indicator_le (s := fun p : ℝ × N => |p.1|)
    (by fun_prop) (by simp) (by simp) hv4).eventually_le_const (ENNReal.coe_pos.2 hε)).exists
  refine ⟨S + 1, fun t ht y => ?_⟩
  have h2 := h1 (v ∘ translate N t) (fun p _ => ?_) (fun p _ => ?_) ?_ (0, y) ⟨rfl, mem_univ _⟩
  · exact (congrArg (fun s => ‖v (s, y)‖) (zero_add t)).symm.trans_le h2
  · exact ((hF t).isSmoothAt_comp_iff (mem_univ p)).2 (hv.isSmooth.isSmoothAt _)
  · simp only [(hF t).deriv_comp (mem_univ p) (hv.isSmooth.isDiffAt _)]
    refine (hB _).trans (le_mul_of_one_le_right (by positivity) ?_)
    linarith [norm_nonneg ((v ∘ translate N t) p), sq_nonneg ‖(v ∘ translate N t) p‖]
  · set f := {p : ℝ × N | S ≤ |p.1|}.indicator v
    have hf : AEStronglyMeasurable f T.cylinder.volume :=
      hv4.1.indicator (measurableSet_le measurable_const (by fun_prop))
    have h3 : eLpNorm (v ∘ translate N t) 4 (T.cylinder.volume.restrict (Ioo (-1) 1 ×ˢ univ)) =
        eLpNorm (f ∘ translate N t) 4 (T.cylinder.volume.restrict (Ioo (-1) 1 ×ˢ univ)) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
      refine (indicator_of_mem (s := {p : ℝ × N | S ≤ |p.1|}) ?_ v).symm
      have h4 := abs_lt.2 hp.1
      have h5 := abs_sub_abs_le_abs_sub t (-p.1)
      rw [abs_neg, sub_neg_eq_add, add_comm t] at h5
      exact (by linarith : S ≤ |p.1 + t|)
    have h4 := (hF t).toIsIdentification.eLpNorm_indicator_comp (p := 4) hf
    rw [show (translate N t).source = univ from rfl, show (translate N t).target = univ from rfl,
      indicator_univ, indicator_univ] at h4
    exact h3.trans_le ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h4.trans_le hS))

end FurtherProofs.Orbifold.MetricBundle
