/-
The end torus of a link complement is a boundary torus of a tubular neighbourhood with a collar.
-/
import Canon.Bridge.Proofs.Knot.Menasco.LinkTorus

/-!
# The end tori of a link complement

The proof of Menasco's theorem cuts the complement of a link along one torus for each component,
`Knot.Tube.endCut`.  The torus is the boundary torus `Knot.Tube.boundaryTorus` of the component, and
its collar is the punctured solid torus, whose levels are the tori of the other radii.

## Main results

* `Published3.Links.EndTorus.endCut_agreement`
-/

open Knot Set
open scoped Manifold

namespace Published3.Links.EndTorus

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Link (𝓡 3) M n}

/-- The end torus of the `i`-th component is its boundary torus, and the collar at the height `t`
takes the point of the boundary torus with the angles `θ` and `w` to the point at the radius
`exp t` with the same angles. -/
theorem endCut_agreement (T : Tube L) (i : Fin n) :
    Subtype.val '' (T.endCut i).surface = T.boundaryTorus i ∧
      ∀ (p : (T.endCut i).surface) (t θ : ℝ) (w : ℂ), ‖w‖ = 1 →
        ((p : L.complement) : M) = T i (θ, w) →
        ((T.endCut i).collar (p, t) : M) = T i (θ, Real.exp t • w) := by
  constructor
  · refine (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 ?_)
    rintro _ ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩
    exact T.mem_complement i θ fun h => by simp [h] at hw
  · intro p t θ w hw hp
    have h : (T.endCoord i).symm p =
        ((θ : AddCircle (2 * Real.pi)), ⟨w, mem_sphere_zero_iff_norm.2 hw⟩) := by
      refine (T.endCoord i).symm_apply_eq.2 (Subtype.ext (Subtype.ext ?_))
      rw [hp, T.coe_endCoord, T.coe_endMap, Real.exp_zero, one_smul]
    show (T.endMap i ((T.endCoord i).symm p, t) : M) = _
    rw [h, T.coe_endMap]

end Published3.Links.EndTorus
