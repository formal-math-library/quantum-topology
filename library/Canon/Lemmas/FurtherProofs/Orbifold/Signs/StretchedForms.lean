/-
Rough self-dual two-forms in the frames of another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Stretch
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Difference
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughTwoForms

/-!
# Rough two-forms in other frames

The components of a self-dual two-form of length one are those of another two-form in the frames of
another metric.  If the first one is smooth off a thin set, with a bounded derivative, then so is
the second one, and it has complex structures of the forms, too.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_norm_gradient_stretch_le`: bounded derivatives on a
  compact set.
* `FurtherProofs.Orbifold.MetricFrame.IsRoughTwoForm.exists_stretch`: bounded derivatives.
* `FurtherProofs.Orbifold.MetricFrame.isThin_stretch`: thin sets.
* `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.exists_stretch`: **the two-form with the same
  components**.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs

namespace InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {G : T.Stretch}
  {u : M → PiLp 2 fun _ : Fin 4 => ℝ}

private theorem read_values_eq_sum (k : T.Index) : (trivial T ℝ).values.read k u =
    fun x => WithLp.toLp 2 fun i => ∑ j, PropertyP.valueTurn (T.turn k x) i j • u x j := rfl

/-- Values in a gauge do not depend on the metric. -/
private theorem read_values_stretch (k : T.Index) :
    (trivial (T.stretch G) ℝ).values.read k u = (trivial T ℝ).values.read k u :=
  (read_values_eq_sum (T := T.stretch G) k).trans (read_values_eq_sum k).symm

/-- Smooth values do not depend on the metric. -/
private theorem isSmooth_values_stretch (h : (trivial T ℝ).values.IsSmooth u) :
    (trivial (T.stretch G) ℝ).values.IsSmooth u := by
  intro (k : T.Index)
  have h1 := h k
  rwa [← read_values_stretch (G := G)] at h1

/-- Values which are smooth at a point do not depend on the metric. -/
private theorem isSmoothAt_values_stretch {x : M} (h : (trivial T ℝ).values.IsSmoothAt u x) :
    (trivial (T.stretch G) ℝ).values.IsSmoothAt u x :=
  ContMDiffAt.congr_of_eventuallyEq h (.of_forall (congrFun (read_values_stretch (T.index x))))

end InstantonKnot.MetricBundle

namespace Orbifold

open InstantonKnot (ImaginaryForm IsThin fieldForm norm_headForm)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : Set M} {C : ℝ≥0} {G : T.Stretch} {K : Set M}

omit [T2Space M] in
/-- On a compact set **two-forms with bounded derivatives** are so in the frames of another
metric. -/
theorem MetricFrame.exists_norm_gradient_stretch_le (G : T.Stretch) (hK : IsCompact K) (C : ℝ≥0) :
    ∃ C' : ℝ≥0, ∀ (w : M → PiLp 2 fun _ : Fin 3 => ℝ), ∀ x ∈ K, ‖w x‖ = 1 →
      (MetricBundle.trivial T ℝ).values.IsSmoothAt (fun y => fieldForm (w y)) x →
      ‖(MetricBundle.trivial T ℝ).values.gradient (fun y => fieldForm (w y)) x‖ ≤ C →
        (MetricBundle.trivial (T.stretch G) ℝ).values.IsSmoothAt (fun y => fieldForm (w y)) x ∧
        ‖(MetricBundle.trivial (T.stretch G) ℝ).values.gradient (fun y => fieldForm (w y)) x‖ ≤
          C' := by
  have := FiniteDimensional.complete ℝ E
  let F := (MetricBundle.trivial T ℝ).values
  let F' := (MetricBundle.trivial (T.stretch G) ℝ).values
  obtain ⟨R, -, hR, hd⟩ := MetricBundle.exists_deriv_field (F := F) (F' := F')
    (Y := fun _ => .id ℝ _) (S := G.toFun)
    (fun u hu => InstantonKnot.MetricBundle.isSmooth_values_stretch hu) (fun _ _ => rfl)
    G.stronglyMeasurable_apply fun K hK => G.exists_abs_le hK
  obtain ⟨A, hA⟩ := G.exists_abs_le hK
  obtain ⟨B, hB⟩ := hR K hK
  refine ⟨(√4 * (4 * (A * C) + B)).toNNReal, fun w x hx hw hs hC =>
    ⟨InstantonKnot.MetricBundle.isSmoothAt_values_stretch hs,
      le_trans ?_ (Real.le_coe_toNNReal _)⟩⟩
  have hA0 := (abs_nonneg _).trans (hA x hx 0 0)
  have hB0 := (norm_nonneg _).trans (hB x hx 0)
  have h1 : ‖fieldForm (w x)‖ = 1 := (norm_headForm (w x)).trans hw
  refine InstantonKnot.MetricBundle.norm_le_of_forall (by positivity) fun i => ?_
  refine (congrArg norm ((hd (lift x) ((fun y => fieldForm (w y)) ∘ proj)
    hs.isDiffAt.lift).2 i)).trans_le ?_
  rw [proj_lift]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (A * C) fun l _ => ?_).trans_eq (by simp))) ?_)
  · refine (norm_smul_le _ _).trans (mul_le_mul (hA x hx i l) ?_ (norm_nonneg _) hA0)
    exact (PiLp.norm_apply_le _ l).trans hC
  · refine ((R i x).le_of_opNorm_le (hB x hx i) _).trans_eq ?_
    rw [Function.comp_apply, proj_lift, h1, mul_one]

/-- **Rough two-forms** are so in the frames of another metric. -/
theorem MetricFrame.IsRoughTwoForm.exists_stretch {w : M → PiLp 2 fun _ : Fin 3 => ℝ}
    (hw : T.IsRoughTwoForm S C w) (h1 : ∀ x, ‖w x‖ = 1) (hK : IsCompact K)
    (hG : ∀ x ∉ K, G.toFun x = 1) : ∃ C', (T.stretch G).IsRoughTwoForm S C' w := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨C', hC'⟩ := MetricFrame.exists_norm_gradient_stretch_le G hK C
  have h2 {x} (hx : x ∉ S) : (MetricBundle.trivial (T.stretch G) ℝ).values.IsSmoothAt
      (fun y => fieldForm (w y)) x :=
    InstantonKnot.MetricBundle.isSmoothAt_values_stretch (hw.isSmoothAt hx)
  refine ⟨max C' C, h2, fun {x} hx => ?_⟩
  by_cases hxK : x ∈ K
  · exact (hC' w x hxK (h1 x) (hw.isSmoothAt hx) (hw.norm_gradient_le hx)).2.trans
      (le_max_left _ _)
  · refine le_trans (le_of_eq ?_) ((hw.norm_gradient_le hx).trans (le_max_right _ _))
    have h4 := ((MetricBundle.trivial T ℝ).isIdentification_stretch (G := G)
      hK.isClosed.isOpen_compl hG).toIsIdentification.trivial (V := ℝ)
    exact (congrArg norm (h4.values.gradient_comp (x := x) hxK
      (f := fun y => fieldForm (w y)) (h2 hx).isDiffAt)).symm

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The matrices of a metric which is one off a compact set are bounded. -/
private theorem exists_bound (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1) :
    ∃ C : ℝ≥0, (∀ x i j, |G.toFun x i j| ≤ C) ∧ ∀ x, (G.toFun x).det⁻¹ ≤ C := by
  obtain ⟨A, hA⟩ := G.exists_abs_le hK
  obtain ⟨A', hA'⟩ := hK.exists_bound_of_continuousOn
    (G.continuous_det.inv₀ fun x => (G.det_pos x).ne').continuousOn
  refine ⟨max (max A.toNNReal A'.toNNReal) 1, fun x i j => ?_, fun x => ?_⟩
  all_goals by_cases hx : x ∈ K
  · exact (hA x hx i j).trans ((Real.le_coe_toNNReal A).trans
      (NNReal.coe_le_coe.2 ((le_max_left _ _).trans (le_max_left _ _))))
  · rw [hG x hx, Matrix.one_apply]
    split_ifs <;> simp
  · exact (le_abs_self _).trans ((hA' x hx).trans ((Real.le_coe_toNNReal A').trans
      (NNReal.coe_le_coe.2 ((le_max_right _ _).trans (le_max_left _ _)))))
  · rw [hG x hx]
    simp

variable [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- **Thin sets** are so for another metric. -/
theorem MetricFrame.isThin_stretch (hS : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S)))
    (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1) (K' : Set M) (hK' : IsCompact K') :
    IsThin (T.stretch G).cover (proj ⁻¹' (K' ∩ S)) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  obtain ⟨B, hB, hB'⟩ := exists_bound hK hG
  exact (hS K' hK').stretch (G := G.cover) (fun y => hB (proj y)) fun y => hB' (proj y)

/-- **The two-form with the same components** in the frames of another metric. -/
theorem QuaternionBundle.TwoForm.exists_stretch {F : QuaternionBundle T} {w : F.TwoForm}
    (hw : T.IsRoughTwoForm S C w.toFun)
    (hS : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S))) (hK : IsCompact K)
    (hG : ∀ x ∉ K, G.toFun x = 1) : ∃ w' : (F.stretch G).TwoForm, w'.toFun = w.toFun := by
  obtain ⟨C', hC'⟩ := hw.exists_stretch w.norm_eq_one hK hG
  exact QuaternionBundle.exists_twoForm (MetricFrame.isThin_stretch hS hK hG) hC' w.norm_eq_one

end Orbifold

end FurtherProofs
