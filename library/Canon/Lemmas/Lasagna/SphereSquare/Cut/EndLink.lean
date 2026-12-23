/-
End links exist.
-/
import Canon.Lemmas.Lasagna.SphereSquare.EndLinkModel.EndPosition
import Canon.Lemmas.Lasagna.Transport.MappedLink

/-!
# Existence of end links

The rays through the curves of an end datum are carried by the tilt to the inverse stereographic
image of a framed link of `ℝ³`, so they form a link of the sphere.

## Main results

* `Lasagna.SphereSquare.EndData.exists_isEndLink`: every end datum has an end link.
-/

open scoped Manifold ContDiff
open Metric Set Function

noncomputable section

namespace Lasagna.SphereSquare.EndData

open EndLinkModel

variable {k₁ k₂ : ℕ} (D : EndData k₁ k₂)

/-- **Every end datum has an end link.** -/
theorem exists_isEndLink : ∃ K : SphereLink, D.IsEndLink K := by
  obtain ⟨t, t', h⟩ := D.exists_bends
  set G := D.movingFamily t t' h
  obtain ⟨T, hT⟩ := exists_isSphereImage (G.projected 0)
  obtain ⟨K, hK⟩ := T.exists_isMappedTo (tiltDiffeo 1).symm
  have hd : ∀ i, Differentiable ℝ (G.curve 0 i) := fun i =>
    ((G.contDiff_curve i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hv : ∀ i θ (a : ℝ), tangentMap (𝓡 3) (𝓡 3) (tiltDiffeo 1).symm
      (tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
        ⟨(G.projected 0).toFun i θ, a • deriv ((G.projected 0).toFun i) θ⟩) =
      ⟨unitPoint (G.curve 0 i θ),
        a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => unitPoint (G.curve 0 i s)) θ (1 : ℝ)⟩ :=
    fun i θ a => by
    rw [unitPoint_velocity (hd i θ) (G.off 0 i θ),
      show deriv ((G.projected 0).toFun i) θ = fderiv ℝ tiltProj (G.curve 0 i θ)
        (deriv (G.curve 0 i) θ) from (G.hasDerivAt_tiltProj 0 i θ).deriv,
      ← map_smul, show (G.projected 0).toFun i θ = tiltProj (G.curve 0 i θ) from rfl,
      ← tangentMap_tiltDiffeo (G.off 0 i θ), tangentMap_symm_tangentMap]
  have hf : ∀ i θ, tangentMap (𝓡 3) (𝓡 3) (tiltDiffeo 1).symm
      (tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
        ⟨(G.projected 0).toFun i θ, (G.projected 0).framing i θ⟩) =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint ⟨G.curve 0 i θ, G.field 0 i θ⟩ := fun i θ => by
    rw [show (⟨(G.projected 0).toFun i θ, (G.projected 0).framing i θ⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = ⟨tiltProj (G.curve 0 i θ),
          fderiv ℝ tiltProj (G.curve 0 i θ) (G.field 0 i θ)⟩ from rfl,
      ← tangentMap_tiltDiffeo (G.off 0 i θ), tangentMap_symm_tangentMap]
  have hG : ∀ i, G.curve 0 i = D.endCurve (finSumFinEquiv.symm i) ∧
      G.field 0 i = D.endVec (finSumFinEquiv.symm i) := fun i => by
    show D.movingCurve t t' (Real.smoothTransition 0) _ = _ ∧
      D.movingField t (Real.smoothTransition 0) _ = _
    rw [Real.smoothTransition.zero]
    exact D.movingCurve_zero t t' _
  refine ⟨K, ?_, ?_⟩
  · rw [← hK.1, hT.1]
    ext v
    constructor
    · rintro ⟨_, ⟨i, θ, a, ha, rfl⟩, rfl⟩
      refine ⟨finSumFinEquiv.symm i, θ, a, ha, ?_⟩
      rw [hv, (hG i).1]
    · rintro ⟨j, θ, a, ha, rfl⟩
      refine ⟨_, ⟨finSumFinEquiv j, θ, a, ha, rfl⟩, ?_⟩
      rw [hv, (hG _).1, Equiv.symm_apply_apply]
  · rw [← hK.2, hT.2]
    ext v
    constructor
    · rintro ⟨_, ⟨i, θ, rfl⟩, rfl⟩
      exact ⟨finSumFinEquiv.symm i, θ, by rw [hf, (hG i).1, (hG i).2]⟩
    · rintro ⟨j, θ, rfl⟩
      exact ⟨_, ⟨finSumFinEquiv j, θ, rfl⟩,
        by rw [hf, (hG _).1, (hG _).2, Equiv.symm_apply_apply]⟩

end Lasagna.SphereSquare.EndData

end
