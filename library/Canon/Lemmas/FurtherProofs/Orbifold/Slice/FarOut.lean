/-
Solutions of elliptic inequalities tend to zero on cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.InteriorBound
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Tail

/-!
# Decay on cylindrical ends

On a cylinder the interior estimates hold with the same constants at all times.  So a one-form `w`
in `L⁴` tends to zero on cylindrical ends if its divergence and the self-dual part of its exterior
derivative are bounded by `1 + ‖w‖ + ‖w‖ ^ 2`.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.tendsto_cocompact_of_memLp`: the decay.
* `FurtherProofs.Orbifold.IsEndSystem.exists_norm_le_of_gradient`: forms which are small in `L⁴`
  are small at all points.
-/

open scoped NNReal Topology
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.IsEndSystem

open InstantonKnot (isDiracSymbol_valueSymbol translate valueSymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {κ : Type*} [Finite κ]
  {τ : M → ℝ} {Φ : κ → T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : ∀ k, MetricBundle (Φ k).frame V} {w : M → PiLp 2 fun _ : Fin 4 => V}

/-- The interior estimate at late times, with the same constant at all of them. -/
private theorem exists_forall_norm_le [I.Boundaryless] (h : IsEndSystem τ Φ)
    (hF : ∀ k, (F' k).cylinder.IsIdentification F (Φ k).map) : ∃ ν : ℝ, 0 < ν ∧ ∀ B δ : ℝ, 0 < δ →
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (w : M → PiLp 2 fun _ : Fin 4 => V) (S : ℝ), 0 ≤ S → F.forms.IsSmooth w →
      (∀ x, S ≤ τ x → ‖∑ i, valueSymbol V i (F.forms.deriv i w x)‖ ≤
        B * (1 + ‖w x‖ + ‖w x‖ ^ 2) + ν * ∑ i, ‖F.forms.deriv i w x‖) →
      eLpNorm ({x | S ≤ τ x}.indicator w) 4 T.volume ≤ ε → ∀ x, S + 1 < τ x → ‖w x‖ ≤ δ := by
  -- the interior estimate at the time zero of the cylinders
  have hint (k : κ) := (F' k).cylinder.isParallelSymbol_valueSymbol.exists_norm_le_of_gradient
    isDiracSymbol_valueSymbol (K := {0} ×ˢ univ) (O := Ioo (-1) 1 ×ˢ univ)
    (isCompact_singleton.prod isCompact_univ) (isOpen_Ioo.prod isOpen_univ)
    (prod_mono (by simp) subset_rfl)
  choose ν hν hint using hint
  obtain ⟨ν₀, hν₀k, hν₀⟩ : ∃ ν₀, (∀ k, ν₀ ≤ ν k) ∧ 0 < ν₀ :=
    ((eventually_all.2 fun k => Ioc_mem_nhdsGT (hν k)).and self_mem_nhdsWithin).exists.imp
      fun δ h => ⟨fun k => (h.1 k).2, h.2⟩
  refine ⟨ν₀, hν₀, fun B δ hδ => ?_⟩
  choose ε hε hint using fun k => hint k |B| δ (abs_nonneg B) hδ
  obtain ⟨ε₀, hε₀k, hε₀⟩ : ∃ ε₀, (∀ k, ε₀ ≤ ε k) ∧ 0 < ε₀ :=
    ((eventually_all.2 fun k => Ioc_mem_nhdsGT (hε k)).and self_mem_nhdsWithin).exists.imp
      fun δ h => ⟨fun k => (h.1 k).2, h.2⟩
  refine ⟨ε₀, hε₀, fun w S hS0 hw hB hwε x hx' => ?_⟩
  obtain ⟨k, ⟨s, y⟩, hp, rfl⟩ := h.exists_map_eq (by linarith : 0 < τ x)
  have hs : S + 1 < (Φ k).sign * s := (h.apply_map k _ hp) ▸ hx'
  set j := (translate (Φ k).Slice s).trans (Φ k).map
  have hj : (F' k).cylinder.IsIdentification F j :=
    ((F' k).isIdentification_translate s).trans (hF k)
  have hO : ∀ p ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (Φ k).Slice), p ∈ j.source ∧ S ≤ τ (j p) :=
    fun p hp => by
      have h1 : |(Φ k).sign * p.1| < 1 := by
        rw [abs_mul, (Φ k).abs_sign, one_mul]
        exact abs_lt.2 hp.1
      have h2 : S < (Φ k).sign * (p.1 + s) := by linarith [(abs_lt.1 h1).1]
      have h3 : translate (Φ k).Slice s p ∈ (Φ k).map.source :=
        ((Φ k).mem_source_map _).2 (hS0.trans_lt h2)
      exact ⟨⟨mem_univ _, h3⟩, h2.le.trans_eq (h.apply_map k _ h3).symm⟩
  have h0 : j (0, y) = (Φ k).map (s, y) := congrArg (Φ k).map (Prod.ext (zero_add s) rfl)
  have h1 := hint k (w ∘ j) (fun p hp => ?_) (fun p hp => ?_) ?_ (0, y) ⟨rfl, mem_univ _⟩
  · rwa [Function.comp_apply, h0] at h1
  · exact (hj.forms.isSmoothAt_comp_iff (hO p hp).1).2 (hw.isSmoothAt _)
  · simp only [hj.forms.deriv_comp (hO p hp).1 (hw.isDiffAt _)]
    exact (hB _ (hO p hp).2).trans (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self B)
      (by positivity)) (mul_le_mul_of_nonneg_right (hν₀k k) (by positivity)))
  · set f := {x | S ≤ τ x}.indicator w
    have hf : AEStronglyMeasurable f T.volume :=
      hw.stronglyMeasurable.aestronglyMeasurable.indicator
        (isClosed_le continuous_const h.contMDiff.continuous).measurableSet
    have h2 : eLpNorm (w ∘ j) 4 ((Φ k).frame.cylinder.volume.restrict (Ioo (-1) 1 ×ˢ univ)) =
        eLpNorm (j.source.indicator (f ∘ j)) 4
          ((Φ k).frame.cylinder.volume.restrict (Ioo (-1) 1 ×ˢ univ)) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
      rw [indicator_of_mem (hO p hp).1]
      exact (indicator_of_mem (s := {x | S ≤ τ x}) (hO p hp).2 w).symm
    rw [h2]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [hj.toIsIdentification.eLpNorm_indicator_comp hf]
    exact (eLpNorm_indicator_le _).trans (hwε.trans (ENNReal.coe_le_coe.2 (hε₀k k)))

/-- **Solutions of elliptic inequalities tend to zero** on cylindrical ends. -/
theorem tendsto_cocompact_of_memLp [I.Boundaryless] (h : IsEndSystem τ Φ)
    (hF : ∀ k, (F' k).cylinder.IsIdentification F (Φ k).map) (hw : F.forms.IsSmooth w)
    (hw4 : MemLp w 4 T.volume) {R B : ℝ} (hB : ∀ x, R ≤ τ x →
      ‖∑ i, valueSymbol V i (F.forms.deriv i w x)‖ ≤ B * (1 + ‖w x‖ + ‖w x‖ ^ 2)) :
    Tendsto w (cocompact M) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨ν, hν, hint⟩ := h.exists_forall_norm_le hF
  obtain ⟨ε, hε, hint⟩ := hint B _ (half_pos hδ)
  obtain ⟨S, hS, hSR⟩ := ((PropertyP.tendsto_eLpNorm_indicator_le
    h.contMDiff.continuous.measurable (by simp) (by simp) hw4).eventually_le_const
      (ENNReal.coe_pos.2 hε)).and (eventually_ge_atTop (max R 0)) |>.exists
  rw [eventually_iff, mem_cocompact]
  refine ⟨{x | τ x ≤ S + 1}, h.isCompact_le _, fun x hx => ?_⟩
  exact (dist_zero_right _).trans_lt ((hint w S ((le_max_right _ _).trans hSR) hw
    (fun y hy => (hB y (((le_max_left _ _).trans hSR).trans hy)).trans
      (le_add_of_nonneg_right (by positivity))) hS x (not_le.1 hx)).trans_lt (half_lt_self hδ))

/-- **Small solutions of elliptic inequalities**, up to a small multiple of the gradient, are small
at all points of an orbifold with cylindrical ends. -/
theorem exists_norm_le_of_gradient [I.Boundaryless] (h : IsEndSystem τ Φ)
    (hF : ∀ k, (F' k).cylinder.IsIdentification F (Φ k).map) : ∃ ν : ℝ, 0 < ν ∧
    ∀ B δ : ℝ, 0 ≤ B → 0 < δ → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ w : M → PiLp 2 fun _ : Fin 4 => V,
      F.forms.IsSmooth w →
      (∀ x, ‖∑ i, valueSymbol V i (F.forms.deriv i w x)‖ ≤
        B * (1 + ‖w x‖ + ‖w x‖ ^ 2) + ν * ∑ i, ‖F.forms.deriv i w x‖) →
      eLpNorm w 4 T.volume ≤ ε → ∀ x, ‖w x‖ ≤ δ := by
  obtain ⟨ν, hν, h1⟩ := h.exists_forall_norm_le hF
  obtain ⟨ν', hν', h2⟩ := F.isParallelSymbol_valueSymbol.exists_norm_le_of_gradient
    isDiracSymbol_valueSymbol (h.isCompact_le 1) isOpen_univ (subset_univ _)
  refine ⟨min ν ν', lt_min hν hν', fun B δ hB hδ => ?_⟩
  obtain ⟨ε, hε, h1⟩ := h1 B δ hδ
  obtain ⟨ε', hε', h2⟩ := h2 B δ hB hδ
  refine ⟨min ε ε', lt_min hε hε', fun w hw hw1 hwε x => ?_⟩
  have hmono {m : ℝ} (hm : min ν ν' ≤ m) (y : M) := (hw1 y).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hm (Finset.sum_nonneg fun i _ => norm_nonneg _)))
  rcases le_or_gt (τ x) 1 with hx | hx
  · refine h2 w (fun y _ => hw.isSmoothAt y) (fun y _ => hmono (min_le_right _ _) y) ?_ x hx
    rw [Measure.restrict_univ]
    exact hwε.trans (ENNReal.coe_le_coe.2 (min_le_right _ _))
  · exact h1 w 0 le_rfl hw (fun y _ => hmono (min_le_left _ _) y) ((eLpNorm_indicator_le _).trans
      (hwε.trans (ENNReal.coe_le_coe.2 (min_le_left _ _)))) x (by rwa [zero_add])

end FurtherProofs.Orbifold.IsEndSystem
