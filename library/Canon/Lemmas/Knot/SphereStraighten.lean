/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Schoenflies.Straighten
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Straightening a ball chart of the 3-sphere

An open embedding `γ` of `ℝ³` into the 3-sphere can be moved, by a homeomorphism of the sphere,
onto the inverse stereographic projection on the closed unit ball
(`Knot.exists_homeomorph_sphere_straighten`).  The sphere is the one-point compactification of
`ℝ³` through `Knot.stereoInv` (`Knot.onePointHomeomorphSphere`), so the statement reduces to the
straightening of an open embedding of `ℝ³` into itself
(`Schoenflies.exists_homeomorph_straighten`).
-/

open Metric Set Topology

namespace Knot

/-- The pole is the only point of the 3-sphere whose last coordinate is `1`. -/
theorem eq_spherePole_iff (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    y = spherePole ↔ (y : EuclideanSpace ℝ (Fin 4)) 3 = 1 := by
  constructor
  · rintro rfl
    simp [spherePole]
  · intro h
    have hy : ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
    have h2 := norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4))
    rw [hy, h] at h2
    apply Subtype.ext
    generalize (y : EuclideanSpace ℝ (Fin 4)) = z at h h2 ⊢
    have h0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
    have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
    have h2' : z 2 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
    ext i
    fin_cases i
    · simpa [spherePole] using h0
    · simpa [spherePole] using h1
    · simpa [spherePole] using h2'
    · simpa [spherePole] using h

/-- For every point `q` of the 3-sphere some homeomorphism of the sphere sends `q` to the
pole. -/
theorem exists_homeomorph_sphere_apply_eq_spherePole
    (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ R : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      R q = spherePole := by
  have hn : ‖(q : EuclideanSpace ℝ (Fin 4))‖ = ‖(spherePole : EuclideanSpace ℝ (Fin 4))‖ := by
    simp
  let B := Submodule.reflection (ℝ ∙ ((q : EuclideanSpace ℝ (Fin 4)) - spherePole))ᗮ
  refine ⟨B.toHomeomorph.sets (by ext x; simp), Subtype.ext ?_⟩
  exact Submodule.reflection_sub hn

/-- An open embedding of `ℝ³` into the 3-sphere can be straightened on the closed unit ball: some
homeomorphism of the sphere carries it there to the inverse stereographic projection. -/
theorem exists_homeomorph_sphere_straighten
    {γ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hγ : IsOpenEmbedding γ) :
    ∃ Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, Θ (γ x) = stereoInv x := by
  obtain ⟨q, hq⟩ : ∃ q, q ∉ Set.range γ := by
    by_contra h
    have hsurj : Function.Surjective γ := fun y => by
      by_contra hy
      exact h ⟨y, hy⟩
    have : CompactSpace (EuclideanSpace ℝ (Fin 3)) :=
      (hγ.isEmbedding.toHomeomorphOfSurjective hsurj).symm.compactSpace
    exact not_compactSpace_iff.mpr inferInstance this
  obtain ⟨R, hR⟩ := exists_homeomorph_sphere_apply_eq_spherePole q
  have hne : ∀ x, R (γ x) ≠ spherePole := fun x h =>
    hq ⟨x, R.injective (h.trans hR.symm)⟩
  have hinv : ∀ x, stereoInv (stereoProj (R (γ x) : EuclideanSpace ℝ (Fin 4))) = R (γ x) :=
    fun x => Subtype.ext (stereoInv_stereoProj (by simp)
      (fun h => hne x ((eq_spherePole_iff _).2 h)))
  have hγ₂ : IsOpenEmbedding fun x => stereoProj (R (γ x) : EuclideanSpace ℝ (Fin 4)) := by
    refine IsOpenEmbedding.of_comp _ isOpenEmbedding_stereoInv ?_
    have : (stereoInv ∘ fun x => stereoProj (R (γ x) : EuclideanSpace ℝ (Fin 4))) = R ∘ γ :=
      funext hinv
    rw [this]
    exact R.isOpenEmbedding.comp hγ
  obtain ⟨Θ₂, hΘ₂⟩ := Schoenflies.exists_homeomorph_straighten hγ₂
  refine ⟨R.trans (onePointHomeomorphSphere.symm.trans
    (Θ₂.onePointCongr.trans onePointHomeomorphSphere)), fun x hx => ?_⟩
  have h1 : onePointHomeomorphSphere.symm (R (γ x)) =
      ((stereoProj (R (γ x) : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3)) :
        OnePoint (EuclideanSpace ℝ (Fin 3))) := by
    rw [Homeomorph.symm_apply_eq]
    exact (hinv x).symm
  simp only [Homeomorph.trans_apply, h1, Homeomorph.onePointCongr_apply, OnePoint.map_some,
    hΘ₂ x hx]
  rfl

end Knot
