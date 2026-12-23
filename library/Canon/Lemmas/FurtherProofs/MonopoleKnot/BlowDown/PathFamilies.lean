/-
Sobolev norms of smooth paths of pairs that depend smoothly on parameters.
-/
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.MonopoleFloer.PathNorm

/-!
# Sobolev norms of families of paths

The Sobolev norms on the cylinder of a path of pairs that depends smoothly on parameters depend
continuously on the parameters.

## Main results

* `FurtherProofs.MonopoleKnot.continuous_fieldNorm_family`: norms of pairs.
* `FurtherProofs.MonopoleKnot.continuous_pathNormNat_family`: norms of paths.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

include he in
/-- The sums of squares of derivatives along the frame of a smooth family are continuous. -/
theorem continuous_derivNormSq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : ℕ)
    {F : P → Y → V} (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : P × Y => F p.1 p.2) :
    Continuous fun p : P × Y => derivNormSq e l (F p.1) p.2 := by
  induction l generalizing F with
  | zero => exact hF.continuous.norm.pow 2
  | succ l ih =>
    exact continuous_finsetSum _ fun i _ =>
      ih (F := fun t => frameDeriv e i (F t)) (SeibergWitten.contMDiff_frameDeriv_family he i hF)

/-- The derivatives in the time of a smooth family of paths form smooth families. -/
theorem isSmoothFamily_timeDeriv_family {Z : P → ℝ → MonopoleFloer.Field Y}
    (hZ : IsSmoothFamily fun p : P × ℝ => Z p.1 p.2) (j : ℕ) :
    IsSmoothFamily fun p : P × ℝ => timeDeriv j (Z p.1) p.2 := by
  have key : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : P × ℝ → Y → V},
      ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ (fun p : (P × ℝ) × Y => F p.1 p.2) →
      ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞
        fun p : (P × ℝ) × Y => deriv (fun s => F (p.1.1, s) p.2) p.1.2 := by
    intro V _ _ F hF
    have h := (ParametricManifoldIntegral.contMDiffOn_fderiv (f := fun p : (P × ℝ) × Y => F p.1 p.2)
      isOpen_univ hF.contMDiffOn).clm_apply
        (contMDiffOn_const (c := ((0 : P), (1 : ℝ))))
    rw [univ_prod_univ, contMDiffOn_univ] at h
    refine h.congr fun p => ?_
    have hd : DifferentiableAt ℝ (fun z : P × ℝ => F z p.2) p.1 :=
      ((hF.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) _
    have hc : HasDerivAt (fun s : ℝ => ((p.1.1, s) : P × ℝ)) ((0 : P), (1 : ℝ)) p.1.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (hd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((p.1.1, s) : P × ℝ)) p.1.2 hc).deriv
  induction j with
  | zero => simpa [IsSmoothFamily, timeDeriv] using hZ
  | succ j ih =>
    have h1 := key (F := fun p y => (timeDeriv j (Z p.1) p.2).1 y) ih.1
    have h2 := key (F := fun p y => (timeDeriv j (Z p.1) p.2).2 y) ih.2
    exact ⟨by simpa [timeDeriv, iteratedDeriv_succ] using h1,
      by simpa [timeDeriv, iteratedDeriv_succ] using h2⟩

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

include he in
/-- The norms of a smooth family of pairs are continuous. -/
theorem continuous_fieldNorm_family {z : P → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (k : ℕ) : Continuous fun p => fieldNorm e k (z p) := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine Real.continuous_sqrt.comp (continuous_finsetSum (Finset.range (k + 1)) fun l _ => ?_)
  have h := (continuous_derivNormSq he l (F := fun t => (z t).2) hz.2).add
    (continuous_finsetSum Finset.univ fun i _ => continuous_derivNormSq he l
      (F := fun t y => (z t).1 y i) (contMDiff_pi_space.1 hz.1 i))
  exact continuousOn_univ.1 (continuousOn_integral_of_compact_support (μ := frameVolume e)
    (f := fun t y => derivNormSq e l (z t).2 y + ∑ i, derivNormSq e l (fun y => (z t).1 y i) y)
    isCompact_univ h.continuousOn fun _ y _ hy => absurd (mem_univ y) hy)

include he in
/-- The norms on the cylinder of a smooth family of paths are continuous. -/
theorem continuous_pathNormNat_family {Z : P → ℝ → MonopoleFloer.Field Y}
    (hZ : IsSmoothFamily fun p : P × ℝ => Z p.1 p.2) (k : ℕ) :
    Continuous fun p => pathNormNat e k (Z p) := by
  refine Real.continuous_sqrt.comp (continuous_finsetSum (Finset.range (k + 1)) fun j _ => ?_)
  have h := (continuous_fieldNorm_family he (isSmoothFamily_timeDeriv_family hZ j) (k - j)).pow 2
  simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] using
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun p t => fieldNorm e (k - j) (timeDeriv j (Z p) t) ^ 2) (by exact h) 0 1

end FurtherProofs.MonopoleKnot
