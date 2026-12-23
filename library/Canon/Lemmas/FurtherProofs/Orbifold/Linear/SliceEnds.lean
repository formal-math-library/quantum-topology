/-
Perturbations which are terms of the slices far out on the ends of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.PointwiseDerivative
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.WeightedEnds

/-!
# Perturbations which are terms of the slices on the ends

Far out on the ends of an orbifold let a perturbation be that of the slices.  Then its derivative
decays in the directions which decay.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.preservesDecay`
-/

open scoped NNReal Quaternion
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {P : Perturbation F}

/-- **Perturbations which are terms of the slices** far out on the ends preserve decay. -/
theorem preservesDecay (h : ∀ k, ∃ R, (W.toEnd k).IsSliceTermAfter P.toFun R) :
    W.PreservesDecay P where
  exists_isSliceTermAfter := h
  hasDerivAt x hb := by simpa using P.hasDerivAt_line isConnection_zero hb x
  exists_norm_deriv_le {b δ C} hb hδ hC := by
    have h0 := isConnection_zero (F := F)
    choose R hR using h
    obtain ⟨r, hr⟩ := (finite_range R).bddAbove
    set s := max r 0
    obtain ⟨D, hD⟩ := (W.isEndSystem.isCompact_le s).exists_bound_of_continuousOn
      (P.isSmooth_deriv h0 hb).continuous_norm.continuousOn
    obtain ⟨K, hK⟩ := (finite_range fun k => ((N k).term.bound : ℝ)).bddAbove
    refine ⟨max (D * Real.exp (δ * s)) (K * C), fun x => ?_⟩
    have h1 : IsClosed {x | ‖P.deriv 0 b x‖ ≤
        max (D * Real.exp (δ * s)) (K * C) * Real.exp (-δ * W.time x)} :=
      isClosed_le (P.isSmooth_deriv h0 hb).continuous_norm (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul W.isEndSystem.contMDiff.continuous)))
    refine h1.closure_subset_iff.2 ?_ (T.volume.dense_of_ae
      (P.ae_majorant_ne_top_of_isConnection hb) x)
    intro x hx
    rcases le_or_gt (W.time x) s with ht | ht
    · refine ((norm_norm _).symm.trans_le (hD x ht)).trans ?_
      have h2 : 0 ≤ D := (norm_nonneg _).trans (hD x ht)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right h2 (Real.one_le_exp (by nlinarith))
    · obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((le_max_right r 0).trans_lt ht)
      have h2 := W.isEndSystem.apply_map k (t, y) hp
      have h3 := ((W.endAt k).mem_source_map (t, y)).1 hp
      have h4 (z : (N k).Slice) : ‖(W.toEnd k).slice b t z‖ ≤
          C * Real.exp (-δ * W.time ((W.endAt k).map (t, y))) := by
        refine (InstantonKnot.norm_tailForm_le (b ((W.endAt k).map (t, z)))).trans ((hC _).trans_eq
          (congrArg (fun t => C * Real.exp (-δ * t)) ?_))
        exact (W.isEndSystem.apply_map k (t, z) (((W.endAt k).mem_source_map _).2 h3)).trans h2.symm
      have h5 := (N k).term.norm_deriv_le ((W.toEnd k).isConnection_slice h0 h3)
        ((W.toEnd k).isConnection_slice hb h3) h4 y
      have h6 : (W.toEnd k).IsSliceTermAfter P.toFun s := fun A hA t y ht' =>
        hR k A hA t y (((hr (mem_range_self k)).trans (le_max_left r 0)).trans_lt ht')
      refine ((congrArg norm (h6.deriv_eq (le_max_right r 0) h0 hb (ht.trans_eq h2) hx)).trans
        (InstantonKnot.norm_headForm _)).trans_le (h5.trans ((mul_assoc _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)))
      refine le_trans (mul_le_mul_of_nonneg_right (hK (mem_range_self k)) ?_) (le_max_right _ _)
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h4 y)) (Real.exp_pos _)

end FurtherProofs.Orbifold.QuaternionBundle.Ends
