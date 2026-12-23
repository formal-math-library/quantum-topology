/-
Capped knots with a two-sided spanning surface that is flat near the cap.
-/
import Canon.Lemmas.Knot.CappedSum
import Canon.Lemmas.Knot.OrientedSpanImage
import Canon.Lemmas.Knot.SeifertCap
import Canon.Lemmas.Knot.SeifertMatrixDisc

/-!
# Capped knots with a flat spanning surface

A knot of `ℝ³` with a two-sided spanning surface `F` is isotopic to a right-capped knot, and to
a left-capped knot, with a two-sided spanning surface homeomorphic to `F` which near the plane
`x = 0` and on the side of the cap is the flat unit disc `Knot.planeDisc` of the plane `z = 0`:

* `Knot.IsOrientedSpan.exists_isRightCapped_flat`: the surface is the flat disc on a half-space
  `x > -η`;
* `Knot.IsOrientedSpan.exists_isLeftCapped_flat`: the mirror statement, the surface is the flat
  disc on a half-space `x < η`.  It is the image of the first one under the half turn
  `Knot.halfTurnZ` about the third coordinate axis.

Two surfaces in these positions can be cut along the plane `x = 0` and glued
(`Knot.IsSumPosition.exists_isOrientedSpan_glue`).
-/

open Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- A point of the plane `z = 0` is in the closed unit ball exactly when its first two
coordinates are in the closed unit disc. -/
theorem norm_le_one_iff_of_apply_two_eq_zero {q : EuclideanSpace ℝ (Fin 3)} (h : q 2 = 0) :
    ‖q‖ ≤ 1 ↔ q 0 ^ 2 + q 1 ^ 2 ≤ 1 := by
  have h1 := StandardCap.norm_sq_eq q
  rw [h] at h1
  have h2 : ‖q‖ ≤ 1 ↔ ‖q‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg q)).symm
  rw [h2, h1]
  constructor <;> intro h3 <;> linarith

/-- **A right-capped knot with a flat spanning surface.**  A knot of `ℝ³` with a two-sided
spanning surface `F` is isotopic to a right-capped knot with a two-sided spanning surface
homeomorphic to `F` which agrees with the flat unit disc of the plane `z = 0` on a half-space
`x > -η`. -/
theorem IsOrientedSpan.exists_isRightCapped_flat
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsOrientedSpan K F ν) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F' : Set (EuclideanSpace ℝ (Fin 3)))
      (ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η : ℝ),
      0 < η ∧ k.IsotopicB K ∧ IsOrientedSpan k F' ν' ∧ Nonempty (F' ≃ₜ F) ∧
      IsRightCapped (k 0) ∧ F' ∩ {q | -η < q 0} = planeDisc ∩ {q | -η < q 0} := by
  obtain ⟨k, φ, ε, η, hφ, hsrc, hcar, hε, hη, hiso, hcap, hrest, hflat⟩ :=
    exists_isotopic_flatCap_chart h.isSurfaceWithEdgeAt
  obtain ⟨⟨ν', hν'⟩, he⟩ :=
    h.image_chart (StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ hφ) hsrc hcar
  refine ⟨k, φ '' F, ν', η, hη, hiso, hν', he,
    isRightCapped_of_forall_abs_lt (k.periodic 0) hε (fun t ht => hcap t ht) hrest, ?_⟩
  rw [hflat]
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, mem_planeDisc]
  constructor
  · rintro ⟨h2, h1, h0⟩
    exact ⟨⟨h2, (norm_le_one_iff_of_apply_two_eq_zero h2).1 h1⟩, h0⟩
  · rintro ⟨⟨h2, h1⟩, h0⟩
    exact ⟨h2, (norm_le_one_iff_of_apply_two_eq_zero h2).2 h1, h0⟩

/-- The half turn of `ℝ³` about the third coordinate axis, as a homeomorphism. -/
def halfTurnZ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun := rotZ Real.pi
  invFun := rotZ (-Real.pi)
  left_inv := rotZ_neg_rotZ Real.pi
  right_inv p := by
    have h := rotZ_neg_rotZ (-Real.pi) p
    rwa [neg_neg] at h
  continuous_toFun := (rotZ Real.pi).continuous
  continuous_invFun := (rotZ (-Real.pi)).continuous

/-- The half turn about the third axis is `(x, y, z) ↦ (-x, -y, z)`. -/
theorem halfTurnZ_apply (p : EuclideanSpace ℝ (Fin 3)) : halfTurnZ p = !₂[-p 0, -p 1, p 2] :=
  rotZ_pi p

/-- **A left-capped knot with a flat spanning surface.**  A knot of `ℝ³` with a two-sided
spanning surface `F` is isotopic to a left-capped knot with a two-sided spanning surface
homeomorphic to `F` which agrees with the flat unit disc of the plane `z = 0` on a half-space
`x < η`. -/
theorem IsOrientedSpan.exists_isLeftCapped_flat
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsOrientedSpan K F ν) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F' : Set (EuclideanSpace ℝ (Fin 3)))
      (ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η : ℝ),
      0 < η ∧ k.IsotopicB K ∧ IsOrientedSpan k F' ν' ∧ Nonempty (F' ≃ₜ F) ∧
      IsLeftCapped (k 0) ∧ F' ∩ {q | q 0 < η} = planeDisc ∩ {q | q 0 < η} := by
  obtain ⟨k, F', ν', η, hη, hiso, hF', ⟨e⟩, hcap, hflat⟩ := h.exists_isRightCapped_flat
  have hf1 : ContDiff ℝ ∞ halfTurnZ := (rotZ Real.pi).contDiff
  have hf2 : ContDiff ℝ ∞ halfTurnZ.symm := (rotZ (-Real.pi)).contDiff
  have hcar : k.swapSides.carrier = halfTurnZ '' k.carrier := by
    have h1 : k.swapSides.carrier = (k.rotZ Real.pi).carrier := Link.carrier_reparam _ _ _ _ _
    rw [h1]
    exact Link.carrier_eq_image_of_forall fun t => rfl
  obtain ⟨⟨ν'', hν''⟩, ⟨e'⟩⟩ := hF'.image_chart
    (StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _
      (toOpenPartialHomeomorph_mem_contDiffGroupoid halfTurnZ hf1 hf2))
    (subset_univ F') hcar
  refine ⟨k.swapSides, halfTurnZ '' F', ν'', η, hη, k.isotopic_swapSides.trans hiso, hν'',
    ⟨e'.trans e⟩, hcap.swap, ?_⟩
  have hmem : ∀ v : EuclideanSpace ℝ (Fin 3), -η < v 0 → (v ∈ F' ↔ v ∈ planeDisc) := by
    intro v hv
    constructor
    · intro hvF
      have h : v ∈ F' ∩ {q | -η < q 0} := ⟨hvF, hv⟩
      rw [hflat] at h
      exact h.1
    · intro hvD
      have h : v ∈ F' ∩ {q | -η < q 0} := by
        rw [hflat]
        exact ⟨hvD, hv⟩
      exact h.1
  have h0 : ∀ v : EuclideanSpace ℝ (Fin 3), halfTurnZ v 0 = -v 0 := fun v => by
    rw [halfTurnZ_apply]
    rfl
  have h1 : ∀ v : EuclideanSpace ℝ (Fin 3), halfTurnZ v 1 = -v 1 := fun v => by
    rw [halfTurnZ_apply]
    rfl
  have h2 : ∀ v : EuclideanSpace ℝ (Fin 3), halfTurnZ v 2 = v 2 := fun v => by
    rw [halfTurnZ_apply]
    rfl
  ext q
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hq⟩
    have hq' : halfTurnZ v 0 < η := hq
    rw [h0] at hq'
    obtain ⟨hv2, hv1⟩ := (hmem v (by linarith)).1 hv
    refine ⟨⟨?_, ?_⟩, hq⟩
    · rw [h2]
      exact hv2
    · rw [h0, h1, neg_sq, neg_sq]
      exact hv1
  · rintro ⟨⟨hq2, hq1⟩, hq⟩
    have hq' : q 0 < η := hq
    have hv : halfTurnZ (halfTurnZ.symm q) = q := halfTurnZ.apply_symm_apply q
    rw [← hv, h0] at hq'
    rw [← hv, h2] at hq2
    rw [← hv, h0, h1, neg_sq, neg_sq] at hq1
    exact ⟨⟨halfTurnZ.symm q, (hmem _ (by linarith)).2 ⟨hq2, hq1⟩, hv⟩, hq⟩

end Knot
