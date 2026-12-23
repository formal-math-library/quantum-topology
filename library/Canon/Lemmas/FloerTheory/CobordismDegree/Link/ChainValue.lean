/-
The value of a class of the trace of a framed link on a chain that reaches the exterior of the link.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.FloerTheory.CobordismDegree.Link.Values

/-!
# Values of classes of the trace of a framed link

A two-chain of the cylinder whose boundary lies in the exterior of the link at the top has, under a
class of the trace, the value of the trace of the class on its boundary.

## Main results

* `FloerTheory.CobordismDegree.IsLinkBordism.IsTrace.linearCombination_eq`.
-/

open Set Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree.IsLinkBordism

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {n : ℕ}
  {S : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier}
  {h : Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → W.carrier}
  {R : Type} [CommRing R]

/-- **The value on a chain of the cylinder** with boundary in the exterior at the top. -/
theorem IsTrace.linearCombination_eq {hS : IsLinkBordism S W c h}
    {w : singularCochain W.carrier R 2} {g : singularCochain ↥(linkExterior S) R 1}
    (hg : hS.IsTrace w g) {Z : singularChain W.carrier 2}
    (hZ : Z ∈ singularChainsIn W.carrier (range c) 2) {γ : singularChain ↥(linkExterior S) 1}
    (hγ : singularChainBoundary W.carrier 2 Z = singularChainPush 1
      (((ContinuousMap.id W.carrier).restrict (range c)).comp hS.exteriorTop) γ) :
    Finsupp.linearCombination ℤ w Z = Finsupp.linearCombination ℤ g γ := by
  obtain ⟨K, -, hK, rfl⟩ := hg
  rw [singularChainsIn_eq_range_singularChainPush] at hZ
  obtain ⟨Y, rfl⟩ := hZ
  rw [singularChainBoundary_singularChainPush, singularChainPush_comp] at hγ
  have h1 := singularChainPush_injective 1 Subtype.val_injective hγ
  rw [linearCombination_singularChainPush]
  refine (congrArg (Finsupp.linearCombination ℤ · Y) hK).symm.trans
    ((linearCombination_singularCoboundaryTo (R := R) 2 K Y).trans ?_)
  rw [h1, linearCombination_singularChainPush]
  rfl

end FloerTheory.CobordismDegree.IsLinkBordism

end
