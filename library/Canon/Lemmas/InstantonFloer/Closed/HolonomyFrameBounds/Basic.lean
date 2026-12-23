/-
First lemmas: derivative bounds along a frame.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameDerivSum
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.Integral.Parametrization
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Derivative bounds along a frame: first lemmas

## Main results

* `Manifold.foldr_frameDeriv_eq_zero_of_notMem_tsupport`: they vanish off the support.
-/

open Set Module Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [BoundarylessManifold I M] [FiniteDimensional ℝ E] [Fintype ι] in
/-- The derivatives along a word of the frame of a smooth function are smooth. -/
theorem contMDiff_foldr_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (w : List ι) :
    ContMDiff I 𝓘(ℝ, V) ∞ (w.foldr (frameDeriv e) f) := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he a) ih

omit [BoundarylessManifold I M] [FiniteDimensional ℝ E] [Fintype ι] in
/-- The derivatives along a word of the frame are additive on finite sums of smooth functions. -/
theorem foldr_frameDeriv_sum (he : IsLocalFrameOn I E ∞ e univ) {κ : Type*} (s : Finset κ)
    {f : κ → M → V} (hf : ∀ k ∈ s, ContMDiff I 𝓘(ℝ, V) ∞ (f k)) (w : List ι) (x : M) :
    w.foldr (frameDeriv e) (fun y => ∑ k ∈ s, f k y) x =
      ∑ k ∈ s, w.foldr (frameDeriv e) (f k) x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldr_cons]
    rw [show w.foldr (frameDeriv e) (fun y => ∑ k ∈ s, f k y) =
      fun y => ∑ k ∈ s, w.foldr (frameDeriv e) (f k) y from funext ih]
    exact frameDeriv_sum s a (fun k hk => contMDiff_foldr_frameDeriv he (hf k hk) w) x

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [Fintype ι] [IsManifold I ∞ M] in
/-- The derivatives along a word of the frame vanish outside the support of the function. -/
theorem foldr_frameDeriv_eq_zero_of_notMem_tsupport {f : M → V} {x : M} (hx : x ∉ tsupport f)
    (w : List ι) : w.foldr (frameDeriv e) f x = 0 := by
  induction w generalizing x with
  | nil => exact image_eq_zero_of_notMem_tsupport hx
  | cons a w ih =>
    refine frameDeriv_eq_zero_of_notMem_tsupport e a fun h => hx ?_
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport f) h
    by_contra hy'
    exact hy (ih hy')

end Manifold
