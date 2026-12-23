/-
Developing maps composed with an isometry are transported developing maps.
-/
import Canon.Published2.DevelopingTransport
import Canon.Published3.Hyperbolic.ConjugateDevelopingPair

/-!
# Developing pairs composed with an isometry

`Published3.conjugateDevelopingPair_eq_transport`: composing a developing pair with an isometry is
its transport along the identity of the universal covering.
-/

open Hyperbolic

namespace Published3

variable {X E Γ : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- The developing pair composed with an isometry is its transport, followed by the isometry, along
the identity of the universal covering. -/
theorem conjugateDevelopingPair_eq_transport (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (P : DevelopingPair e) :
    conjugateDevelopingPair g P = Published2.DevelopingTransport.transport P e (.refl E) (.refl Γ)
      (fun _ _ => rfl) (fun _ => rfl) g :=
  rfl

end Published3
