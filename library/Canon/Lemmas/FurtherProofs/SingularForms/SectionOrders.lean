/-
Bounds of sections over the three-sphere by the iterates of the extended Hessian.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections

/-!
# Pairs and sections over the three-sphere with all derivatives

The iterates of the extended Hessian at the model connection on a pair on the complement of a link
bound the covariant derivatives of its section over the three-sphere, which is an orbifold, and are
bounded by them.

## Main results

* `FurtherProofs.Orbifold.IsSphere.exists_orderSize_toSection_le`: the Hessian bounds the
  derivatives of the section of a pair.
* `FurtherProofs.Orbifold.IsSphere.exists_hasHessianBound_ofSection`: the derivatives of a section
  bound the Hessian of its pair.
-/

open scoped Quaternion NNReal
open SingularInstanton
open FurtherProofs.InstantonKnot

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram}
  {A₀ : Form} {R : Gram} {r : X → ℍ[ℝ]} [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]

/-- **The Hessian bounds the derivatives** of the section of a pair. -/
theorem exists_orderSize_toSection_le [CompactSpace (Cover I X)] (h : IsSphere V G A₀ R F r)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ u, IsOrbifoldSmooth V G A₀ u → ∀ K : ℝ≥0,
      HasHessianBound V G A₀ (m + 3) K u →
        ∀ x, (F.prod F.forms).orderSize m (toSection V R r F u) x ≤ C * K := by
  have hp := isParallelSymbol_hessianSymbol F.onCover.toMetricBundle
  obtain ⟨C, hC⟩ := exists_orderSize_le_of_iterate hp inner_hessianMap hessianMap_hessianMap m
  refine ⟨C, fun u hu K hK x => ?_⟩
  have hs := h.isSmooth_toSection hu
  have hs' : (F.onCover.prod F.onCover.forms).IsSmooth (toSection V R r F u ∘ proj) := hs
  rw [hs.orderSize_eq]
  refine hC _ hs K (fun l hl => h.dense.induction (fun y hy => ?_)
    (isClosed_le (InstantonKnot.MetricBundle.isSmooth_iff.2 fun y =>
      hp.isSmoothAt_iterate (hs'.isSmoothAt y) l).continuous_norm continuous_const)) _
  exact (h.norm_iterate hu.1 hu.2.1 (fun x hx => toSection_apply u hx) l hy).trans_le (hK l hl _ hy)

/-- **The derivatives of a section bound the Hessian** of its pair. -/
theorem exists_hasHessianBound_ofSection (h : IsSphere V G A₀ R F r) (m : ℕ) : ∃ C : ℝ≥0,
    ∀ f, (F.prod F.forms).IsSmooth f → ∀ K : ℝ≥0, (∀ x, (F.prod F.forms).orderSize m f x ≤ K) →
      HasHessianBound V G A₀ m (C * K) (ofSection V R r f) := by
  obtain ⟨C, hC⟩ := h.exists_hasHessianBound m
  exact ⟨C, fun f hf K hK => hC f hf _ (h.smoothOn_ofSection hf).1 (h.smoothOn_ofSection hf).2
    (fun x hx => (h.readPair_ofSection f hx).symm) K hK⟩

end FurtherProofs.Orbifold.IsSphere
