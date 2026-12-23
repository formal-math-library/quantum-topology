/-
The index of the linearised monopole equations on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Neck

/-!
# The dimension on a cylinder

The linearised monopole equations on a cylinder have the flow of the limits as their index.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.hasDimension_family`.
* `FurtherProofs.MonopoleKnot.SliceDatum.isFredholm_operator`.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [FiniteDimensional ℝ Φ] {C : Λ → (ℝ × D.Slice → PairSpace) → Φ} {l : Λ}
  {v : ℝ × D.Slice → PairSpace}

/-- **The dimension on the cylinder** is the flow of the limits. -/
theorem hasDimension_family (hC : D.spinc.theory.IsCondition C) (hx : D.IsNondegenerate x)
    (hy : D.IsNondegenerate y) (hv : SpincBundle.IsAsymptotic D.cylinder.toEnd v fun
      | .inl _ => x
      | .inr _ => y) :
    ((D.family Λ).problem C).HasDimension (l, v) (D.flow x y + finrank ℝ Λ - finrank ℝ Φ) := by
  have h : IsEndSystem D.cylinder.time fun k => (D.cylinder.toEnd k).toMetricEnd :=
    D.cylinder.isEndSystem
  let x' : ∀ k, MonopoleFloer.Field (D.cylinder.toEnd k).datum.Slice
    | .inl _ => x
    | .inr _ => x
  have hu : SpincBundle.IsAsymptotic D.cylinder.toEnd (D.pathEquiv (0, fun _ => x)) x' := by
    refine ⟨D.isSmooth_pathEquiv_const hx.1.smooth, fun k =>
      ⟨0, 1, one_pos, SpincBundle.End.isAsymptotic_of_eq (fun t _ => ?_) 1⟩⟩
    rcases k with k | k
    · exact (D.cylinder.toEnd (.inl k)).time_slice_eq (c := 0) (z := fun _ => x) fun y => rfl
    · exact (D.cylinder.toEnd (.inr k)).time_slice_eq (c := 0) (z := fun _ => x) fun y => rfl
  have hxs : ∀ k, IsSmoothField (x' k) := Sum.rec (fun _ => hx.1.smooth) fun _ => hx.1.smooth
  have hl (y : ℝ × D.Slice) : (((D.family Λ).metric l).toFun y).PosDef := Matrix.PosDef.one
  obtain ⟨⟨B, hB, hB'⟩, hm⟩ := D.exists_isTermDeriv_const hx.1.smooth
  have hB₁ : (D.family Λ).IsTermDeriv l (D.pathEquiv (0, fun _ => x)) B := hB
  obtain ⟨hF, hF'⟩ := isFredholm_of_isInvertible (isInvertible_family hB hm hx hB')
  obtain ⟨L, hL⟩ := SpincBundle.Family.exists_isLinearization hC
    ⟨hu.1, SpincBundle.exists_norm_le_of_isAsymptotic h hu.1 hxs hu.2⟩ hB₁
  obtain ⟨h1, h2⟩ := SpincBundle.Family.IsLinearization.isFredholm_index_eq h
    (D.isAdapted_family Λ) (D.isAdapted_family Λ) hl hu.1 hu.1 hxs hu.2 hu.2 hB₁ hm
    hF hL
  rw [hF'] at h2
  have h3 := SpincBundle.Family.hasDimension_add_flow h (D.isAdapted_family Λ) hl
    (D.isAdapted_family Λ) hl hC (Sum.rec (fun _ => hx) fun _ => hx)
    (Sum.rec (fun _ => hx) fun _ => hy) hu hv ⟨L, hL, h1, h2⟩
  have h4 : (D.cylinder.toEnd (.inl ())).flow x x + (D.cylinder.toEnd (.inr ())).flow x y =
      D.flow x y := by
    have h5 : ¬(0 : ℝ) < -1 := by norm_num
    exact (congrArg₂ (· + ·) ((if_neg h5).trans (flow_self hx.1.smooth)) (if_pos one_pos)).trans
      (zero_add _)
  rw [zero_add] at h3
  refine (congrArg (fun d : ℤ => ((D.family Λ).problem C).HasDimension (l, v)
    (d + finrank ℝ Λ - finrank ℝ Φ)) (Eq.trans ?_ h4)).mp h3
  refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact Fintype.sum_unique _
  · exact Fintype.sum_unique _

/-- The linearised equations with gauge fixing at the field `v` on the cylinder. -/
def operator (D : SliceDatum) (v : ℝ × D.Slice → PairSpace) :
    D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume :=
  (ContinuousLinearEquiv.prodUnique ℝ (Lp PairSpace 2 D.metric.cylinder.volume)
    Unit).toContinuousLinearMap ∘L
      ((D.family Unit).problem fun _ _ => ()).linearization ((), v) ∘L
        (ContinuousLinearEquiv.uniqueProd ℝ D.spinc.pairs.jets Unit).symm.toContinuousLinearMap

section

variable (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
  (hv : SpincBundle.IsAsymptotic D.cylinder.toEnd v fun
    | .inl _ => x
    | .inr _ => y)
include hx hy hv

/-- The linearised problem without parameters and conditions. -/
private theorem isFredholm_linearization : ((D.family Unit).problem fun _ _ => ()).IsLinearization
    ((), v) (((D.family Unit).problem fun _ _ => ()).linearization ((), v)) ∧
      (((D.family Unit).problem fun _ _ => ()).linearization ((), v)).IsFredholm ∧
        (((D.family Unit).problem fun _ _ => ()).linearization ((), v)).toLinearMap.index =
          D.flow x y := by
  obtain ⟨L, hL, h1, h2⟩ := hasDimension_family (l := ()) (C := fun _ _ => ())
    (D.spinc.theory.isCondition_of_contDiff contDiff_const) hx hy hv
  have h3 : D.flow x y + finrank ℝ Unit - finrank ℝ Unit = D.flow x y := add_sub_cancel_right _ _
  exact (congrArg (fun A => ((D.family Unit).problem fun _ _ => ()).IsLinearization ((), v) A ∧
    A.IsFredholm ∧ A.toLinearMap.index = D.flow x y) hL.linearization_eq).mpr
      ⟨hL, h1, h2.trans h3⟩

/-- **The index of the linearised equations** is the flow of the limits. -/
theorem isFredholm_operator :
    (D.operator v).IsFredholm ∧ (D.operator v).toLinearMap.index = D.flow x y := by
  obtain ⟨h0, h1, h2⟩ := isFredholm_linearization hx hy hv
  have h3 := FloerAnalysis.isFredholm_equiv_comp h1
    (ContinuousLinearEquiv.uniqueProd ℝ D.spinc.pairs.jets Unit).symm
    (ContinuousLinearEquiv.prodUnique ℝ (Lp PairSpace 2 D.metric.cylinder.volume) Unit)
  exact ⟨h3.1, h3.2.trans h2⟩

omit [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] in
/-- **The linearised problems** for all parameters and conditions have the linearised equations in
common. -/
theorem fst_linearization_apply
    {L : Λ × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × Φ}
    (hL : ((D.family Λ).problem C).IsLinearization (l, v) L) (J : D.spinc.pairs.jets) :
    (L (0, J)).1 = D.operator v J := by
  have h0 := (isFredholm_linearization hx hy hv).1
  let A : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume :=
    .fst ℝ _ Φ ∘L L ∘L .inr ℝ Λ D.spinc.pairs.jets
  exact MetricBundle.jets_induction (P := fun J => A J = D.operator v J)
    (isClosed_eq A.continuous (D.operator v).continuous) (fun J w _ hJ => Lp.ext <| by
      filter_upwards [(hL 0 J w hJ).1, (h0 0 J w hJ).1] with q h1 h2
      exact h1.unique h2) J

end

end FurtherProofs.MonopoleKnot.SliceDatum
