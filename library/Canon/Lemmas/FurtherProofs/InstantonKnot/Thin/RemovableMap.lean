/-
Isomorphisms of bundles off thin sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RemovablePoint
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.LinearEquation

/-!
# Isomorphisms of bundles off thin sets

Isomorphisms of two bundles of quaternion algebras which keep the connections and are given off a
thin set in a Riemannian manifold extend over the set.

## Main result

* `FurtherProofs.InstantonKnot.IsThin.exists_isCovered_of_notMem`
-/

open Set Manifold Filter Topology
open scoped Manifold ContDiff Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T T₁ : MetricFrame I M n} {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁} {S D : Set M}

/-- **Isomorphisms of bundles** which keep the connections extend over a thin set. -/
theorem IsThin.exists_isCovered_of_notMem (hS : IsThin T S) (hD : Dense D)
    {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : M}
    (h : ∀ᶠ y in 𝓝 c, y ∉ S → ∃ (s : Set M) (hs : IsOpen s) (W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (B : M → Matrix (Fin n) (Fin n) ℝ), y ∈ s ∧ F₁.IsBundleMap F (.ofSet s hs) W B 0 ∧
        ∀ z ∈ s, z ∈ D → W z = V z) :
    ∃ (s : Set M) (hs : IsOpen s) (W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), c ∈ s ∧
      F₁.IsCovered F.toMetricBundle (.ofSet s hs) W ∧ ∀ z ∈ s, z ∉ S → z ∈ D → W z = V z := by
  refine QuaternionBundle.exists_isCovered_of_removable hS.isClosed hS.dense_compl
    (fun {a a' u} hu => ?_) hD h
  let b : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
  let L := ContinuousLinearMap.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ]
  have hb {a : E → E →L[ℝ] ℍ[ℝ]} {z : E} (ha : ContDiffAt ℝ ∞ a z)
      (K : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]) :
      ContDiffAt ℝ ∞ (fun z => K.comp (b.comp (a z))) z :=
    contDiffAt_const.clm_comp (contDiffAt_const.clm_comp ha)
  refine hS.exists_contDiffAt_of_fderiv_eq (Ψ := fun z =>
    { toFun := fun T => (L T).comp (b.comp (a' z)) - (L.flip T).comp (b.comp (a z))
      map_add' := fun T T' => by
        simp only [map_add, ContinuousLinearMap.add_comp, add_sub_add_comm]
      map_smul' := fun c T => by
        simp only [map_smul, ContinuousLinearMap.smul_comp, smul_sub, RingHom.id_apply] })
    (hu.mono fun z hz => ⟨fun T => (hb hz.2.1 _).sub (hb hz.1 _), fun hzS => ⟨(hz.2.2 hzS).1,
      (hz.2.2 hzS).2.1, ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun p => ?_⟩⟩)
  rw [(hz.2.2 hzS).2.2]
  simp [L, b, Ring.lie_def]

end FurtherProofs.InstantonKnot
