/-
An isomorphic bundle over given frames.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IsometricBundle
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Basic

/-!
# Isomorphic bundles over identified frames

A bundle over an orbifold is isomorphic to a bundle over another orbifold with the same frames.
Then its fibres are turned and its reference connection is changed, so that the bundles are
identified.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.exists_isTurn`
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace (Cover I X)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X X'} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **An isomorphic bundle over identified frames** is identified with a bundle over these frames,
to which the given bundle is turned. -/
theorem MetricFrame.IsIdentification.exists_isTurn (hT : T.IsIdentification T' j)
    (hs : j.source = univ) (ht : j.target = univ) (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F.toMetricBundle.IsCovered F'.toMetricBundle j U) :
    ∃ (B : QuaternionBundle T) (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]),
      B.IsTurn F V b ∧ B.toMetricBundle.IsIdentification F'.toMetricBundle j ∧
        ∀ x, lift x ∈ (regular : Set (Cover I X)) → V x = (U x).symm := by
  obtain ⟨B, D, V, b, hD, h1, h2, h3⟩ := QuaternionBundle.exists_isBundleMap_of_isIsometry
    (j := j.symm) ht hs hT.symm.isIsometry isClosed_empty (hT.symm.restrOpen _)
    (fun x p q => (U (j.symm x)).injective (by simp [hmul])) hU.symm
  have : CompactSpace X :=
    Function.Surjective.compactSpace continuous_proj fun x => ⟨lift (I := I) x, proj_lift x⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (MetricBundle.isSmooth_iff.2
    fun x => h2.isSmoothAt_shift (mem_univ x)).continuous_norm.continuousOn
  refine ⟨B, V, b, ⟨h2, C, fun x => (norm_norm _).symm.trans_le (hC x (mem_univ x))⟩,
    (h1.isIdentification fun x _ => ⟨rfl, hD x (notMem_empty x), rfl⟩).symm, fun x hx => ?_⟩
  obtain ⟨e, he⟩ := hT x (hs.ge (mem_univ x))
  have h4 := h3 (j x) (he.apply_lift ▸ (he.mem_regular_iff he.lift_mem_source).2 hx)
  rwa [j.left_inv (hs.ge (mem_univ x))] at h4

end FurtherProofs.Orbifold
