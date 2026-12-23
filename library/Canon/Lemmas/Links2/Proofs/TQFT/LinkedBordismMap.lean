/-
The map of a linked bordism on the spaces of the universal construction.
-/
import Canon.Lemmas.Links2.Proofs.TQFT.UniversalConstruction
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Vectors

/-!
# The map of a linked bordism

For an invariant `θ` of closed linked bordisms the proofs attach the space `Canon.bhmvSpace θ S` to
a surface `S` and the map `Canon.bhmvSpace.map` to a linked bordism `M`.  They are the official
universal construction for the pairing `⟨y, x⟩ = θ (y ∘ x)` of the bordisms from `S` to the empty
surface with those from the empty surface to `S`: the official map `UniversalConstruction.map` of
`M` is induced by `x ↦ M ∘ x` and its adjoint `y ↦ y ∘ M`.

## Main definitions and results

* `Published2.Links.LinkedBordismMap.spaceEquiv`: the spaces agree.
* `Published2.Links.LinkedBordismMap.spaceEquiv_map`: the maps agree, for every linked bordism.
-/

noncomputable section

namespace Published2.Links.LinkedBordismMap

open Finsupp Canon

variable {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  {S T : ExtendedSurface}

variable (θ S) in
/-- The pairing `⟨y, x⟩ = θ (y ∘ x)` of the linked bordisms from `S` to the empty surface with those
from the empty surface to `S`. -/
def closedPairing (y : LinkedBordism S ExtendedSurface.empty)
    (x : LinkedBordism ExtendedSurface.empty S) : ℂ :=
  θ (x.comp y)

variable (θ S) in
/-- **The spaces agree**: the space of a surface in the proofs is the official space of the
universal construction for the pairing by `θ`. -/
def spaceEquiv : bhmvSpace θ S ≃ₗ[ℂ] _root_.UniversalConstruction.space (closedPairing θ S) :=
  UniversalConstruction.spaceEquiv (closedPairing θ S)

/-- The vector of a linked bordism is the class of its generator. -/
theorem spaceEquiv_vector (x : LinkedBordism ExtendedSurface.empty S) :
    spaceEquiv θ S (bhmvSpace.vector θ x) = Submodule.Quotient.mk (single x 1) :=
  rfl

variable (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
    W.IsEquivalent W' → θ W = θ W')

include hθ in
/-- Composing with a linked bordism on the two sides gives adjoint maps for the pairing by an
invariant of closed linked bordisms. -/
theorem pairing_comp (M : LinkedBordism S T) (x : LinkedBordism ExtendedSurface.empty S)
    (y : LinkedBordism T ExtendedSurface.empty) :
    _root_.UniversalConstruction.pairing (closedPairing θ T) (single y 1) (single (x.comp M) 1) =
      _root_.UniversalConstruction.pairing (closedPairing θ S) (single (M.comp y) 1)
        (single x 1) := by
  simpa [_root_.UniversalConstruction.pairing, closedPairing] using hθ (x.comp_assoc M y)

/-- **The maps agree.** The map of a linked bordism `M` in the proofs is the official map of the
universal construction that `x ↦ M ∘ x` and its adjoint `y ↦ y ∘ M` induce, for every invariant of
closed linked bordisms. -/
theorem spaceEquiv_map (M : LinkedBordism S T) (v : bhmvSpace θ S) :
    spaceEquiv θ T (bhmvSpace.map hθ M v) =
      _root_.UniversalConstruction.map (fun x => single (x.comp M) 1)
        (fun y => single (M.comp y) 1) (pairing_comp hθ M) (spaceEquiv θ S v) :=
  UniversalConstruction.spaceEquiv_map (Z := closedPairing θ S) (Z' := closedPairing θ T) _ _ _
    (pairing_comp hθ M) v

end Published2.Links.LinkedBordismMap
