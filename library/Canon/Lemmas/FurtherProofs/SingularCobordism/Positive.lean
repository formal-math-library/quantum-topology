/-
The orientation of the orbifold of a singular connection on the product of the line with the
3-sphere.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeMetric
import Canon.Lemmas.FurtherProofs.SingularCobordism.Extension
import Canon.Lemmas.FurtherProofs.SingularCobordism.OrthonormalOver

/-!
# The orientation of orbifolds over oriented manifolds

Frames of an orbifold over an oriented manifold are positive if they are so over a dense set.  So
the frames of the orbifold of a singular connection on `ℝ × S³` are positive.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.isPositiveOver_of_dense`
* `FurtherProofs.Orbifold.IsCobordism.isPositiveOver`
-/

open Set Manifold SingularInstanton
open Metric (sphere)
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : ConeStructure J M} {n : ℕ}

/-- Frames which are positive over a dense set are positive. -/
theorem MetricFrame.isPositiveOver_of_dense {T : MetricFrame 𝓘(ℝ, F) (ConeManifold D) n}
    {S : InstantonKnot.MetricFrame J M n} {O : Set (Cover 𝓘(ℝ, F) (ConeManifold D))} (hO : Dense O)
    (h : ∀ y ∈ O, 0 < (T.cover.derivMatrix S (proj : _ → ConeManifold D) y).det) :
    T.IsPositiveOver S := by
  obtain ⟨T₀, hT₀⟩ := ConeManifold.exists_isPositiveOver D S
  let c (y : Cover 𝓘(ℝ, F) (ConeManifold D)) : ℝ := (T.cover.derivMatrix T₀.cover id y).det
  have h1 : Continuous c := continuous_iff_continuousAt.2 fun y =>
    InstantonKnot.MetricFrame.continuousAt_det_derivMatrix (j := OpenPartialHomeomorph.refl _)
      contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn (mem_univ y)
  have h2 (y) : c y ≠ 0 := InstantonKnot.MetricFrame.det_derivMatrix_ne_zero (g := id)
    mdifferentiableAt_id mdifferentiableAt_id (.of_forall fun _ => rfl)
  have h3 (y) : (T.cover.derivMatrix S (proj : _ → ConeManifold D) y).det =
      c y * (T₀.cover.derivMatrix S (proj : _ → ConeManifold D) y).det := by
    have h4 := InstantonKnot.MetricFrame.derivMatrix_comp (T := S) (T' := T₀.cover)
      (T'' := T.cover) (f := id) ((ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp))
      mdifferentiableAt_id
    exact (congrArg Matrix.det h4).trans (Matrix.det_mul _ _)
  have h4 (y) : 0 ≤ c y := by
    refine (isClosed_Ici.preimage h1).closure_subset_iff.2 (fun z hz => ?_)
      (hO.inter_of_isOpen_right dense_regular isOpen_regular y)
    have h5 := h z hz.1
    rw [h3] at h5
    exact (pos_of_mul_pos_left h5 (hT₀ z hz.2).le).le
  exact fun y hy => (h3 y).symm ▸ mul_pos ((h4 y).lt_of_ne' (h2 y)) (hT₀ y hy)

/-- **The frames of a singular connection** on `ℝ × S³` are positive. -/
theorem IsCobordism.isPositiveOver
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    {F : QuaternionBundle T} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A : PairPath}
    (hF : IsCobordism W G A R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) :
    T.IsPositiveOver sphereFrame.cylinder :=
  MetricFrame.isPositiveOver_of_dense hF.dense fun y hy => by
    have h1 := congrArg Matrix.det (hF.derivMatrix_eq (y := y) hy)
    exact h1.symm ▸ hF.isReading.det_pos hy

end FurtherProofs.Orbifold
