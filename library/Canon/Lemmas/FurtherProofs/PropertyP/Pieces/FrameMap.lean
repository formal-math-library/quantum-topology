/-
Connections and complex structures under maps which preserve the frames.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RelatedFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.ParallelField

/-!
# Maps which preserve the frames

A map between framed manifolds, possibly with different models, which carries the frame to the frame
preserves derivatives along the frame, the curvature of connections and the torsion of complex
structures.

## Main results

* `FurtherProofs.PropertyP.curvature_eq_of_mfderiv`
* `FurtherProofs.PropertyP.leftCommutator_eq_of_mfderiv`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]

/-- A map is smooth if it is after a local diffeomorphism. -/
theorem contMDiffAt_of_comp_isLocalDiffeomorphAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {P : Type*}
    [TopologicalSpace P] [ChartedSpace K P] {Φ : X → M} {u : M → P} {x : X}
    (hΦ : IsLocalDiffeomorphAt I' I ∞ Φ x) (hu : ContMDiffAt I' J ∞ (fun y => u (Φ y)) x) :
    ContMDiffAt I J ∞ u (Φ x) := by
  have h1 : hΦ.localInverse (Φ x) = x := hΦ.localInverse_left_inv hΦ.localInverse_mem_target
  have h2 : ContMDiffAt I J ∞ ((fun y => u (Φ y)) ∘ hΦ.localInverse) (Φ x) :=
    ContMDiffAt.comp (Φ x) (by rwa [h1]) hΦ.localInverse_contMDiffAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hΦ.localInverse_eventuallyEq_right] with y hy using congrArg u hy.symm

section Derivatives

variable {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : X) → TangentSpace I' x}
  {Φ : X → M} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Derivatives along the frame under a map which preserves the frame. -/
theorem frameDeriv_eq_of_mfderiv {x : X} {i : ι} (hΦ : MDifferentiableAt I' I Φ x)
    (h : mfderiv I' I Φ x (e' i x) = e i (Φ x)) {f : M → V}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f (Φ x)) :
    frameDeriv e' i (fun x => f (Φ x)) x = frameDeriv e i f (Φ x) := by
  rw [frameDeriv, frameDeriv, ← h]
  exact mfderiv_comp_apply x hf hΦ (e' i x)

/-- **The curvature** of a connection which is carried back by a map which preserves the frame. -/
theorem curvature_eq_of_mfderiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M]
    [IsManifold I' ∞ X] [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I' E' ∞ e' univ) (hΦ : ContMDiff I' I ∞ Φ)
    (h : ∀ x i, mfderiv I' I Φ x (e' i x) = e i (Φ x)) {A : ι → M → ℍ[ℝ]} {x : X}
    (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) (Φ x)) (i k : ι) :
    curvature he' (fun i y => A i (Φ y)) i k x = curvature he A i k (Φ x) := by
  have h1 := structureFunction_eq_of_mfderiv he he' (hΦ x) (.of_forall h)
  have h2 := fun i k => frameDeriv_eq_of_mfderiv ((hΦ x).mdifferentiableAt (by simp)) (h x i) (hA k)
  simp only [curvature, extDeriv, h1, h2]

end Derivatives

section Complex

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold I' ∞ X]
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : X) → TangentSpace I' x} {Φ : X → M}

/-- **The torsion of a complex structure** under a map which preserves the frame. -/
theorem leftCommutator_eq_of_mfderiv (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I' E' ∞ e' univ) (hΦ : ContMDiff I' I ∞ Φ)
    (h : ∀ i x, mfderiv I' I Φ x (e' i x) = e i (Φ x)) {s : M → ℍ[ℝ]}
    (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (x : X) :
    leftCommutator he' (fun x => s (Φ x)) x = leftCommutator he s (Φ x) := by
  have h1 : ∀ i j k, structureFunction he' i j k x = structureFunction he i j k (Φ x) :=
    structureFunction_eq_of_mfderiv he he' (hΦ x) (.of_forall fun x i => h i x)
  have h2 : ∀ k, selfDualConnection he' k x = selfDualConnection he k (Φ x) := fun k => by
    simp only [selfDualConnection, frameLeviCivitaCoeff, h1]
    rfl
  simp only [leftCommutator_eq, h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [frameDeriv_eq_of_mfderiv ((hΦ x).mdifferentiableAt (by simp)) (h k x)
    ((hs _).mdifferentiableAt (by simp))]

end Complex

end FurtherProofs.PropertyP
