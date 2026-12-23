/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Lemmas.Skein.SLnCut.ModelCurve
import Canon.Lemmas.Skein.WideStrip

/-!
# Coordinates of a box in a thickened surface

Coordinates of an open part of a thickened surface have an inverse, which gives coordinates of
points and of tangent vectors.

## Main definitions

* `FurtherTheorems.SLnInjective.IsBoxCoord`: coordinates of a box.
* `FurtherTheorems.SLnInjective.boxInv`, `FurtherTheorems.SLnInjective.boxVec`: the coordinates of points
  and of tangent vectors.
-/

open Set Filter Topology Bundle Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- The map `φ` gives coordinates on an open part of the thickened surface in which the half-spaces
above the bottom are closed sets of the thickened surface. -/
structure IsBoxCoord (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) : Prop where
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ φ
  /-- It is injective. -/
  injective : Function.Injective φ
  /-- The upper half-spaces are closed sets. -/
  isClosed_image : ∀ a : ℝ, 0 ≤ a → IsClosed (φ '' {q | a ≤ q 0})

variable (φ) in
/-- The inverse of coordinates. -/
def boxInv : S × ℝ → EuclideanSpace ℝ (Fin 3) :=
  Function.invFunOn φ univ

variable (φ) in
/-- The coordinates of a tangent vector. -/
def boxVec (x : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) : EuclideanSpace ℝ (Fin 3) :=
  (tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (boxInv φ) x).2

namespace IsBoxCoord

variable (hφ : IsBoxCoord φ)
include hφ

omit [IsManifold (𝓡∂ 2) ∞ S] in
theorem boxInv_apply (q : EuclideanSpace ℝ (Fin 3)) : boxInv φ (φ q) = q :=
  hφ.injective.injOn.leftInvOn_invFunOn (mem_univ q)

omit [IsManifold (𝓡∂ 2) ∞ S] in
theorem apply_boxInv {p : S × ℝ} (hp : p ∈ range φ) : φ (boxInv φ p) = p := by
  obtain ⟨q, rfl⟩ := hp
  rw [hφ.boxInv_apply]

omit [IsManifold (𝓡∂ 2) ∞ S] in
theorem contMDiffAt_boxInv {p : S × ℝ} (hp : p ∈ range φ) :
    ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (boxInv φ) p := by
  obtain ⟨q, rfl⟩ := hp
  have hf := hφ.isLocalDiffeomorph q
  refine hf.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source] with y hy
  have h : φ (hf.localInverse y) = y := hf.localInverse_right_inv hy
  calc boxInv φ y = boxInv φ (φ (hf.localInverse y)) := by rw [h]
    _ = hf.localInverse y := hφ.boxInv_apply _

omit [IsManifold (𝓡∂ 2) ∞ S] in
theorem isOpen_range : IsOpen (range φ) :=
  hφ.isLocalDiffeomorph.isOpen_range

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The points with coordinates are interior points of the surface. -/
theorem fst_mem_interior (q : EuclideanSpace ℝ (Fin 3)) : (φ q).1 ∈ (𝓡∂ 2).interior S := by
  have h1 : φ q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).interior (S × ℝ) :=
    ((hφ.isLocalDiffeomorph q).contMDiffAt.mdifferentiableAt
      (by simp)).isInteriorPoint_of_surjective_mfderiv
      ((hφ.isLocalDiffeomorph q).mfderivToContinuousLinearEquiv (by simp)).surjective
      BoundarylessManifold.isInteriorPoint
  rw [ModelWithCorners.interior_prod] at h1
  exact h1.1

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The coordinates of the image of a vector. -/
theorem boxVec_mfderiv (q u : EuclideanSpace ℝ (Fin 3)) :
    boxVec φ ⟨φ q, mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ q u⟩ = u := by
  have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) (boxInv φ ∘ φ) q (ContinuousLinearMap.id ℝ _) := by
    rw [show boxInv φ ∘ φ = id from funext hφ.boxInv_apply]
    exact hasMFDerivAt_id q
  have h2 := ((hφ.contMDiffAt_boxInv ⟨q, rfl⟩).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
    ((hφ.isLocalDiffeomorph q).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L u)
    (hasMFDerivAt_unique h2 h1)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A vector is the image of its coordinates. -/
theorem mfderiv_boxVec {q : EuclideanSpace ℝ (Fin 3)} (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ q (boxVec φ ⟨φ q, v⟩)) v := by
  obtain ⟨u, hu⟩ : ∃ u, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ q u) v :=
    ((hφ.isLocalDiffeomorph q).mfderivToContinuousLinearEquiv (by simp)).surjective v
  have h := hφ.boxVec_mfderiv q u
  subst hu
  exact congrArg (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ q) h

/-- The coordinates of a tangent vector are continuous. -/
theorem continuousOn_boxVec :
    ContinuousOn (boxVec φ) (TotalSpace.proj ⁻¹' range φ) := by
  have h1 : ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (boxInv φ) (range φ) := fun p hp =>
    (hφ.contMDiffAt_boxInv hp).contMDiffWithinAt
  have h2 := h1.continuousOn_tangentMapWithin (by simp) hφ.isOpen_range.uniqueMDiffOn
  have h3 : Continuous fun x : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
      (x.2 : EuclideanSpace ℝ (Fin 3)) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph (𝓡 3)).continuous
  refine (h3.comp_continuousOn h2).congr fun x hx => ?_
  have hx' : x.proj ∈ range φ := hx
  show (tangentMap _ _ _ x).2 = (tangentMapWithin _ _ _ _ x).2
  rw [tangentMapWithin_eq_tangentMap (hφ.isOpen_range.uniqueMDiffOn _ hx')
    ((hφ.contMDiffAt_boxInv hx').mdifferentiableAt (by simp))]

omit [IsManifold (𝓡∂ 2) ∞ S] hφ in
/-- The coordinates of a combination of vectors. -/
theorem boxVec_add_smul {p : S × ℝ} (a b : ℝ) (v f : EuclideanSpace ℝ (Fin 2) × ℝ) :
    boxVec φ ⟨p, a • v + b • f⟩ = a • boxVec φ ⟨p, v⟩ + b • boxVec φ ⟨p, f⟩ := by
  have h : ∀ L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      L (a • v + b • f) = a • L v + b • L f := fun L => by rw [map_add, map_smul, map_smul]
  exact h (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (boxInv φ) p)

omit [IsManifold (𝓡∂ 2) ∞ S] hφ in
/-- The coordinates of a multiple of a vector. -/
theorem boxVec_smul {p : S × ℝ} (a : ℝ) (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    boxVec φ ⟨p, a • v⟩ = a • boxVec φ ⟨p, v⟩ :=
  map_smul (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (boxInv φ) p) a v

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Vectors are independent if their coordinates are. -/
theorem linearIndependent_boxVec_iff {p : S × ℝ} (hp : p ∈ range φ)
    {v f : EuclideanSpace ℝ (Fin 2) × ℝ} :
    LinearIndependent ℝ ![boxVec φ ⟨p, v⟩, boxVec φ ⟨p, f⟩] ↔ LinearIndependent ℝ ![v, f] := by
  obtain ⟨q, rfl⟩ := hp
  rw [LinearIndependent.pair_iff, LinearIndependent.pair_iff]
  refine forall₂_congr fun a b => imp_congr_left ?_
  rw [← boxVec_add_smul]
  constructor
  · intro h
    have h1 := hφ.mfderiv_boxVec (q := q) (a • v + b • f)
    rw [h] at h1
    exact h1.symm.trans (map_zero (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ q))
  · intro h
    rw [h]
    exact map_zero (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (boxInv φ) (φ q))

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Combinations of vectors are independent if those of their coordinates are. -/
theorem linearIndependent_of_boxVec {p : S × ℝ} (hp : p ∈ range φ)
    {v f y : EuclideanSpace ℝ (Fin 2) × ℝ} {a b : ℝ} (h : LinearIndependent ℝ ![boxVec φ ⟨p, v⟩,
      a • boxVec φ ⟨p, f⟩ + b • boxVec φ ⟨p, y⟩]) : LinearIndependent ℝ ![v, a • f + b • y] := by
  rw [← boxVec_add_smul] at h
  exact (hφ.linearIndependent_boxVec_iff hp).1 h

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A relation between vectors follows from that between their coordinates. -/
theorem eq_of_boxVec_eq {p : S × ℝ} (hp : p ∈ range φ) {v f y : EuclideanSpace ℝ (Fin 2) × ℝ}
    {a b : ℝ} (h : boxVec φ ⟨p, f⟩ = a • boxVec φ ⟨p, y⟩ + b • boxVec φ ⟨p, v⟩) :
    f = a • y + b • v := by
  rw [← boxVec_add_smul] at h
  obtain ⟨q, rfl⟩ := hp
  exact (hφ.mfderiv_boxVec f).symm.trans
    ((congrArg (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ q) h).trans (hφ.mfderiv_boxVec _))

end IsBoxCoord

end FurtherTheorems.SLnInjective
