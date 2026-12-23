/-
Parallel isometries and identifications of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormAlgebra
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification

/-!
# Parallel isometries and identifications of bundles

If two bundles are identified, then so are two others whose fibres are carried to theirs by one
parallel isometry.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.of_isParallel`
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F' : MetricBundle T' V} {F : MetricBundle T V} {G' : MetricBundle T' W} {G : MetricBundle T W}
  {L : V ≃ₗᵢ[ℝ] W}

/-- Another space of values. -/
theorem isParallel_mapFibre (F : MetricBundle T V) (L : V ≃ₗᵢ[ℝ] W) :
    IsParallel F (F.mapFibre L) L.toLinearEquiv.toLinearMap where
  turn {k x} _ p := congrArg (fun v => L (F.turn k x v)) (L.symm_apply_apply p)
  form {k x} _ i p := congrArg (fun v => L (F.form k i x v)) (L.symm_apply_apply p)

/-- The rotations between two gauges are carried by the isometry. -/
theorem transition_of_isParallel (hL' : IsParallel F' G' L.toLinearEquiv.toLinearMap)
    (hL : IsParallel F G L.toLinearEquiv.toLinearMap) {k : T.Index} {l : T'.Index} {x : N}
    (hk : j x ∈ T.source k) (hl : x ∈ T'.source l) : G'.transition G j k l x =
      L.toContinuousLinearEquiv.arrowCongr L.toContinuousLinearEquiv (F'.transition F j k l x) := by
  refine ContinuousLinearMap.ext fun p => ?_
  have h1 : (G'.turn l x).symm p = L ((F'.turn l x).symm (L.symm p)) := by
    refine (G'.turn l x).injective (Eq.trans ?_ (hL'.turn hl _).symm)
    simp
  exact (congrArg (G.turn k (j x)) h1).trans (hL.turn hk _)

/-- **Parallel isometries and identifications.** -/
theorem IsIdentification.of_isParallel (h : F'.IsIdentification F j)
    (hL' : IsParallel F' G' L.toLinearEquiv.toLinearMap)
    (hL : IsParallel F G L.toLinearEquiv.toLinearMap) : G'.IsIdentification G j := by
  let Φ := L.toContinuousLinearEquiv.arrowCongr L.toContinuousLinearEquiv
  have h1 {k : T.Index} {l : T'.Index} {x : N} (hx : x ∈ j.source) (hk : j x ∈ T.source k)
      (hl : x ∈ T'.source l) :
      G'.transition G j k l =ᶠ[𝓝 x] fun y => Φ (F'.transition F j k l y) := by
    filter_upwards [(j.isOpen_inter_preimage (T.isOpen_source k)).mem_nhds ⟨hx, hk⟩,
      (T'.isOpen_source l).mem_nhds hl] with y hy hy'
    exact transition_of_isParallel hL' hL hy.2 hy'
  refine ⟨h.toIsIdentification, fun {k l x} hx hk hl => ?_, fun {k l x} i p hx hk hl => ?_⟩
  · exact (Φ.contDiff.contMDiff.contMDiffAt.comp x
      (h.contMDiffAt_transition hx hk hl)).congr_of_eventuallyEq (h1 hx hk hl)
  · obtain ⟨q, rfl⟩ := L.surjective p
    have h2 : frameDeriv T'.frame i (G'.transition G j k l) x =
        Φ (frameDeriv T'.frame i (F'.transition F j k l) x) :=
      (congrArg (fun D : TangentSpace I' x →L[ℝ] W →L[ℝ] W => D (T'.frame i x))
        (h1 hx hk hl).mfderiv_eq).trans (frameDeriv_clm_apply T'.frame i
          (Φ : (V →L[ℝ] V) →L[ℝ] W →L[ℝ] W)
          ((h.contMDiffAt_transition hx hk hl).mdifferentiableAt (by simp)))
    have h3 (A : V →L[ℝ] V) (v : V) : Φ A (L v) = L (A v) :=
      congrArg (fun v => L (A v)) (L.symm_apply_apply v)
    rw [h2, transition_of_isParallel hL' hL hk hl]
    refine (congrArg (Φ _) (hL'.form hl i q)).trans ?_
    refine ((h3 _ _).trans (congrArg L (h.transition_form i q hx hk hl))).trans ?_
    rw [map_add, h3]
    exact congrArg _ ((hL.form hk i _).symm.trans (congrArg _ (h3 _ _).symm))

end FurtherProofs.InstantonKnot.MetricBundle
