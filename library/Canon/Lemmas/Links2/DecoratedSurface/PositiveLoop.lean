/-
Positive loops around a point of a surface with the opposite orientation.
-/
import Canon.CGP.DecoratedSurface
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Positive loops on a surface with the opposite orientation

* `CGP.IsPositiveLoopAround.symm`: a positive loop around a point of a surface, run backwards, is a
  positive loop around this point for the opposite orientation of the surface.
* `CGP.IsPositiveLoopAround.map_of_eq`: the notion depends on the set of points that the disc avoids
  only.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace CGP

/-- The reflection of the plane in its first axis. -/
private def planeFlip : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)})ᗮ.reflection

private theorem planeFlip_apply (a b : ℝ) : planeFlip !₂[a, b] = !₂[a, -b] := by
  rw [planeFlip, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  ext i
  fin_cases i <;> simp [two_smul, EuclideanSpace.inner_single_left]

/-- A positive loop around a point of a surface, run backwards, is a positive loop around this
point for the opposite orientation of the surface. -/
theorem IsPositiveLoopAround.symm {S : ClosedOrientedManifold 2} {P : Set S.carrier}
    {x : S.carrier} {y : ↥Pᶜ} {γ : Path y y} (h : IsPositiveLoopAround S P x γ) :
    IsPositiveLoopAround S.reverse P x γ.symm := by
  obtain ⟨e, he, hes, heo, he0, heP, heγ⟩ := h
  have h1 : (Manifold.Orientation.euclidean 2).Preserves (-S.orientation) (e ∘ planeFlip) := by
    have h1 := Manifold.Orientation.euclidean_reverses_reflection
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp)
    have h2 := Manifold.Orientation.preserves_neg_neg_iff.2 heo
    intro z
    exact (h2 (planeFlip z)).comp (h1 z) (hes.mdifferentiable (by simp) _)
      (planeFlip.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiable (n := 1) one_ne_zero _)
  have h2 : e ∘ planeFlip '' Metric.closedBall 0 1 ∩ P = {x} := by
    rw [Set.image_comp, planeFlip.image_closedBall, map_zero, heP]
  have h3 (t : unitInterval) : ((γ.symm t : ↥Pᶜ) : S.carrier) =
      (e ∘ planeFlip) !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by
    have h4 : 2 * Real.pi * (unitInterval.symm t : ℝ) = 2 * Real.pi - 2 * Real.pi * t := by
      rw [unitInterval.coe_symm_eq]
      ring
    rw [Path.symm_apply, Function.comp_apply, heγ, Function.comp_apply, planeFlip_apply, h4,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  exact ⟨e ∘ planeFlip, he.comp planeFlip.toHomeomorph.isOpenEmbedding,
    hes.comp planeFlip.toContinuousLinearEquiv.contDiff.contMDiff, h1,
    (congrArg e (map_zero planeFlip)).trans he0, h2, h3⟩

/-- A positive loop around a point of a surface, in the complement of a set `P`, is one in the
complement of every set that is equal to `P`. -/
theorem IsPositiveLoopAround.map_of_eq {S : ClosedOrientedManifold 2} {P Q : Set S.carrier}
    {x : S.carrier} {y : ↥Pᶜ} {γ : Path y y} (h : IsPositiveLoopAround S P x γ) (hPQ : P = Q)
    (i : C(↥Pᶜ, ↥Qᶜ)) (hi : ∀ z, (i z : S.carrier) = z) :
    IsPositiveLoopAround S Q x (γ.map i.continuous) := by
  obtain ⟨e, he, hes, heo, he0, heP, heγ⟩ := h
  exact ⟨e, he, hes, heo, he0, hPQ ▸ heP, fun t => (hi (γ t)).trans (heγ t)⟩

end CGP

end
