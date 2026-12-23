/-
The product of two states in the proofs, as the official product.
-/
import Canon.Lemmas.Links2.Proofs.FiniteGauge.ProductState
import Canon.Other.Proofs.Lemmas.FiniteGauge.DisjointUnion

/-!
# The values of the product of two states

The state of a disjoint union that the proofs build from a state of each part has the values of the
official product of the two states, for closed oriented manifolds of every dimension.

## Main results

* `Published2.Links.FiniteGauge.twistedStateEquiv_productState`: the products of two states agree.
-/

open AlgebraicTopology Canon Canon.FiniteGauge groupCohomology Topology
open BordismB.ClosedOrientedManifold (ofOther)

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge

variable {G : Type} [Group G] [Finite G] {d : ℕ} {X Y : Canon.ClosedOrientedManifold d}

/-- The state built from a state of each part is their product in the sense of the proofs. -/
theorem isProductState_productState {f : CircleCochain G (d + 1)}
    (v : (twistedStateSpace X.orientation f).1) (w : (twistedStateSpace Y.orientation f).1) :
    IsProductState f v w (productState v w) := by
  intro P Q R iQ iR t tQ tR hl hr hc
  obtain ⟨φ, hφ⟩ := PrincipalBundle.exists_iso_comapEmbedding P inlMap IsOpenEmbedding.inl iQ
    iQ.continuous' iQ.map_smul' iQ.proj_apply'
  obtain ⟨ψ, hψ⟩ := PrincipalBundle.exists_iso_comapEmbedding P inrMap IsOpenEmbedding.inr iR
    iR.continuous' iR.map_smul' iR.proj_apply'
  have eQ : tQ = (leftChoice t).comap φ := PrincipalBundle.LineChoice.ext'
    (funext fun q => (hl q).symm.trans (congrArg t.label (hφ q).symm))
    ((congrArg (fun c => leftPart c) hc).trans (leftPart_add _ _)).symm
  have eR : tR = (rightChoice t).comap ψ := PrincipalBundle.LineChoice.ext'
    (funext fun r => (hr r).symm.trans (congrArg t.label (hψ r).symm))
    ((congrArg (fun c => rightPart c) hc).trans (rightPart_add _ _)).symm
  rw [eQ, eR, productState_apply]
  exact (congrArg₂ (· * ·) (state_apply_comap v φ _) (state_apply_comap w ψ _)).symm

/-- **The products of two states agree**: the official state of the product in the proofs of a state
`v` of `X` and a state `w` of `Y` has the values of the official product of the official states of
`v` and `w`, for closed oriented manifolds `X`, `Y` of every dimension. -/
theorem twistedStateEquiv_productState {α : (Fin (d + 1) → G) → Circle}
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (v : (twistedStateSpace X.orientation fun g => Additive.ofMul (α g)).1)
    (w : (twistedStateSpace Y.orientation fun g => Additive.ofMul (α g)).1)
    (τ : PathTransport (X.carrier ⊕ Y.carrier) G) (y : singularChain (X.carrier ⊕ Y.carrier) d) :
    twistedStateEquiv hα (ofOther (X.disjointUnion Y)) (productState v w) τ y =
      Published2.FiniteGauge.productState (twistedStateEquiv hα (ofOther X) v)
        (twistedStateEquiv hα (ofOther Y) w) τ y :=
  (isProductState_iff hα v w _).1 (isProductState_productState v w) τ y

end Published2.Links.FiniteGauge
