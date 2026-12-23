/-
The plumbed manifold of a tree is unique.
-/
import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.Checks.Plumbing.Uniqueness
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgeryMoves
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.SlamDunk.Basic

/-!
# The plumbed manifold of a tree

Chained links of unknots along one tree are isotopic, so the surgeries on them with the weights as
framings are diffeomorphic.

## Main results

* `Plumbing.Graph.IsPlumbingPresentation.isOrientedDehnSurgery`: the weights as coefficients.
* `Plumbing.Graph.IsPlumbingPresentation.exists_diffeomorph`: the uniqueness.
-/

open Metric Knot Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace Plumbing.Graph

variable {s : ℕ} {Γ : Graph s} {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s}
  {T : Tube L} {T' : Tube L'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {o' : Manifold.Orientation (𝓡 3) M'}
  {φ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M'}

/-- A plumbed manifold is the surgery along zero-framed tubes with the weights as coefficients. -/
theorem IsPlumbingPresentation.isOrientedDehnSurgery (h : Γ.IsPlumbingPresentation T o φ) :
    (T.twist fun i => -Γ.weight i).IsZeroFramed ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (T.twist fun i => -Γ.weight i)
        Γ.weight 1 o := by
  refine ⟨(Tube.isZeroFramed_iff_sphereLinkingNumber_corePair _).2 fun i => ?_, ?_⟩
  · rw [Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation h.2.2.2.1, h.1.2,
      add_neg_cancel]
  · convert (h.2.2.twist fun i => -Γ.weight i).isOrientedDehnSurgery using 1
    funext i
    simp

/-- **The plumbed manifold of a tree is unique**: two manifolds with presentations as plumbed
manifolds of the same tree are related by a diffeomorphism that preserves the orientations. -/
theorem IsPlumbingPresentation.exists_diffeomorph (h : Γ.IsPlumbingPresentation T o φ)
    (h' : Γ.IsPlumbingPresentation T' o' φ') :
    ∃ ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', o.Preserves o' ψ := by
  have hlk : ∀ {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s},
      K.linkingMatrix Γ.weight = Γ.linkingMatrix → ∀ x y, Γ.graph.Adj x y →
        K.sphereLinkingNumber x y = 1 := fun hK x y hxy => by
    have e := congrFun (congrFun hK x) y
    rwa [Link.linkingMatrix_apply_of_ne _ _ hxy.ne, linkingMatrix, Matrix.of_apply,
      if_neg hxy.ne, if_pos hxy] at e
  have hL := Checks.Plumbing.isotopicB_of_eq_one h.1.1 h'.1.1 (hlk h.2.1) (hlk h'.2.1)
  obtain ⟨hT, hM⟩ := h.isOrientedDehnSurgery
  obtain ⟨hT', hM'⟩ := h'.isOrientedDehnSurgery
  obtain ⟨U, hU, hs⟩ := hM.exists_of_isotopicB hT hL
  exact (hs.of_isZeroFramed_sphere hU hT' hM'.2.1).exists_diffeomorph hM'

end Plumbing.Graph

end
