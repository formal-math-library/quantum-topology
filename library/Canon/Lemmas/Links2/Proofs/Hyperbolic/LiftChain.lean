/-
The signed chain of the lifted tetrahedra of a hyperbolic manifold.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Value
import Canon.Topology.Triangulation.LocalClass

/-!
# The chain of the lifted tetrahedra

Admissible data on an oriented hyperbolic manifold triangulate its cusp compactification and lift
the tetrahedra to hyperbolic space with the parabolic fixed points. The proofs about the Bloch
invariant add the lifts with their signs: `Hyperbolic.CompleteStructure.IsCuspCoordinates.chain`.
Projected to the compactification this is the signed sum of the tetrahedra of the triangulation,
whose class at a point is the official `OrderedGluing.localClass`.

## Main results

* `Published2.Links.LiftChain.ofChain_chain_eq_localClass`: the chain of the lifts represents the
  official class.
-/

open Hyperbolic CompleteStructure Set AlgebraicTopology
open scoped MatrixGroups

namespace Published2.Links.LiftChain

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The chain of the lifts is a lift of the signed sum of the tetrahedra.** Let `D` be admissible
data on an oriented complete structure. The simplices of the chain of the proofs, projected to the
cusp compactification and added with their coefficients, represent at each point `y` the official
`OrderedGluing.localClass` of the triangulation with the signs of the lifted tetrahedra. -/
theorem ofChain_chain_eq_localClass (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (D : AdmissibleData S.Γ) (y : CuspCompactification S.Γ) :
    letI := cuspAction hΓ
    relativeHomology.ofChain ℤ univ {y}ᶜ (subset_univ _) 3
        ((h.chain hΓ D).sum fun σ n => n • singularChainComplexB.ofSimplex ℤ 3
          (((Homeomorph.Set.univ (CuspCompactification S.Γ)).symm : C(_, _)).comp
            ((h.hatProj hΓ).comp σ))) =
      D.gluing.localClass D.sign D.homeo y := by
  let _ := cuspAction hΓ
  refine congrArg _ ?_
  let P (σ : C(SingularSubdivision.Splx 3, (h.ballSystem hΓ).Hat)) :=
    singularChainComplexB.ofSimplex ℤ 3 (((Homeomorph.Set.univ (CuspCompactification S.Γ)).symm :
      C(_, (univ : Set (CuspCompactification S.Γ)))).comp ((h.hatProj hΓ).comp σ))
  refine (Finsupp.sum_finsetSum_index (h := fun σ n => n • P σ) (fun σ => zero_zsmul (P σ))
    fun σ n n' => add_zsmul (P σ) n n').symm.trans (Finset.sum_congr rfl fun t _ => ?_)
  refine (Finsupp.sum_single_index (zero_zsmul (P _))).trans ?_
  refine congrArg (fun s => D.sign t • singularChainComplexB.ofSimplex ℤ 3 s) ?_
  exact ContinuousMap.ext fun x => Subtype.ext
    (show CuspCompactification.mk (h.closedLift hΓ D.homeo.continuous D.idealization t x) =
      D.homeo (D.gluing.toSpace t x) by rw [h.mk_closedLift])

end Published2.Links.LiftChain
