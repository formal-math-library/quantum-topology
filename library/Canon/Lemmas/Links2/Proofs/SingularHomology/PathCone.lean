import Canon.Lemmas.SingularHomology.Bounded.Straightening
import Canon.Published2.GeodesicCone.Basic

/-!
# Straight simplices with chosen cones

The proofs on bounded cochains build a straight simplex from any operator that makes a cone over a
singular simplex with a given apex.  The official straight simplices are built from the cones along
the paths of chosen contractions of the space, such as the geodesics of hyperbolic space.  The two
agree exactly when the given cones over the official straight simplices are those cones.
-/

noncomputable section

open SingularSubdivision

namespace Published2.Links.SingularHomology

open GeodesicCone

variable {E : Type*} [TopologicalSpace E]
  (γ : ∀ p : E, (ContinuousMap.const E p).Homotopy (.id E))

/-- The cone over a singular simplex `σ` with apex `p`, along the paths from `p` to the points of
`σ` that chosen contractions of the space give. -/
def pathCone (k : ℕ) (p : E) (σ : C(Splx k, E)) : C(Splx (k + 1), E) :=
  isQuotientMap_join.lift ((γ p).toContinuousMap.comp (.prodMap (.id _) σ))
    (factorsThrough_join _ _)

/-- **Straight simplices.**  For every operator `cone`, the straight simplices of the proofs,
`SingularSubdivision.straight`, are the official straight simplices of the contractions `γ` exactly
when `cone` gives the cones of `γ` over the official straight simplices. -/
theorem straight_eq_iff (cone : ∀ k, E → C(Splx k, E) → C(Splx (k + 1), E)) :
    (∀ (k : ℕ) (x : Fin (k + 1) → E), straight cone k x = straightSimplex γ x) ↔
      ∀ (k : ℕ) (p : E) (x : Fin (k + 1) → E),
        cone k p (straightSimplex γ x) = pathCone γ k p (straightSimplex γ x) := by
  constructor
  · intro h k p x
    rw [← h k x]
    exact (h (k + 1) (Fin.cons p x)).trans (by rw [h k x]; rfl)
  · intro h k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun x => (congrArg (cone k (x 0)) (ih _)).trans (h k (x 0) _)

/-- With the cones of the contractions `γ`, the straight simplices of the proofs are the official
ones. -/
theorem straight_pathCone (k : ℕ) (x : Fin (k + 1) → E) :
    straight (pathCone γ) k x = straightSimplex γ x :=
  (straight_eq_iff γ _).2 (fun _ _ _ => rfl) k x

end Published2.Links.SingularHomology
