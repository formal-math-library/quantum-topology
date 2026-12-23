/-
Gaps of the connections at which the linearised equation has a dual bound.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.OntoBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Pairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Divergence

/-!
# Gaps from dual bounds

The linearised equation contains the gauge fixing.  So a lower bound for its adjoint is one for the
covariant derivative of sections, and connections at which the equation is onto have a gap.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.HasDualBound.hasGap`: the gap.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}
  {c : ℝ≥0}

/-- **Gaps from dual bounds.** -/
theorem HasDualBound.hasGap (h : P.HasDualBound A univ c) (hA : F.IsConnection A) :
    F.HasGap A c := fun φ hφ => by
  obtain ⟨L, hL, hL'⟩ := F.toMetricBundle.exists_isParallel_single
  have hLφ (x : M) : L (φ x) = WithLp.toLp 2 (Pi.single 0 (φ x)) := hL' _
  have h1 := h (fun x => L (φ x)) (fun x => -F.covForm A φ x) (hL.isSmooth hφ.isSmooth)
    (fun x i => ?_) (hφ.hasCompactSupport.comp_left (map_zero L)) (subset_univ _)
    (hφ.memLp_covForm (fun _ hK => hA.1.memLp_restrict _ hK) 2).neg fun a ha hac => ?_
  · refine (eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)).trans_le
      (h1.trans_eq (congrArg _ (eLpNorm_neg _ _ _)))
    rw [hLφ]
    exact (PiLp.norm_single 2 (fun _ : Fin 4 => ℍ[ℝ]) 0 (φ x)).symm
  · rw [hLφ]
    rcases eq_or_ne i 0 with rfl | hi
    · simp [hφ.re_eq_zero x]
    · simp [hi]
  · simp only [inner_neg_right, integral_neg]
    rw [QuaternionBundle.integral_inner_covForm hA ha.1 hφ.isSmooth hφ.hasCompactSupport, neg_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_majorant_ne_top (P := P) ha.1 (ha.1.memLp 2 hac).2.ne] with x hx
    have h2 : P.deriv A a x 0 = 0 := apply_deriv_eq_zero hA ha x
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0) (fun B hB => P.apply_zero x hB) hx
    rw [hLφ, PiLp.inner_apply, Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp),
      PiLp.add_apply, h2, add_zero]
    exact congrArg _ (Pi.single_eq_same (M := fun _ : Fin 4 => ℍ[ℝ]) 0 (φ x))

end FurtherProofs.InstantonKnot.Perturbation
