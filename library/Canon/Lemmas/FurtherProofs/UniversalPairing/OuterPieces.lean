/-
The components of a surface in the pieces of a space.
-/
import Canon.Lemmas.Bordism.ClosedFundamentalGroup
import Canon.Lemmas.FurtherProofs.UniversalPairing.PieceArcs

/-!
# Boundary components of a piece

Let `f : S → M` be a map, for example the inclusion of the boundary of a manifold, and `P` a part of
`M` which contains the image of the component of a point `s` of `S`.  This component is then mapped
to `P`, and its peripheral homomorphism in `P`, followed by the homomorphism of an arc to `P`, is
that of `f`.

## Main definitions

* `UniversalPairing.componentMap`: the component of a point in the piece.
* `UniversalPairing.componentEquiv`: the fundamental group of the component.

## Main results

* `UniversalPairing.peripheral_componentMap`: the peripheral homomorphism in the piece.
-/

open Function Set Topology

noncomputable section

namespace UniversalPairing

variable {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]

/-- The component of a point as a map to a piece that contains its image. -/
def componentMap (f : C(S, M)) {s : S} {P : Set M} (h : ∀ t ∈ connectedComponent s, f t ∈ P) :
    C(connectedComponent s, P) :=
  ⟨fun t => ⟨f t, h t t.2⟩, by fun_prop⟩

/-- The point in its component. -/
abbrev componentPoint (s : S) : connectedComponent s := ⟨s, mem_connectedComponent⟩

/-- The fundamental group of the component of a point is that of the space. -/
def componentEquiv [LocallyConnectedSpace S] (s : S) :
    FundamentalGroup (connectedComponent s) (componentPoint s) ≃* FundamentalGroup S s :=
  MulEquiv.ofBijective _
    (FundamentalGroup.map_subtype_bijective_of_isClopen isClopen_connectedComponent _)

/-- **The peripheral homomorphism in a piece**, followed by that of the piece, is that of the
space. -/
theorem peripheral_componentMap [LocallyConnectedSpace S] (f : C(S, M)) {s : S} {P : Set M}
    (h : ∀ t ∈ connectedComponent s, f t ∈ P) {a : M} {x : P} (g : Path a (inclusionMap P x))
    (γ : Path x (componentMap f h (componentPoint s)))
    (c : FundamentalGroup (connectedComponent s) (componentPoint s)) :
    peripheral (inclusionMap P) g (peripheral (componentMap f h) γ c) =
      peripheral f (g.trans (γ.map (inclusionMap P).continuous)) (componentEquiv s c) := by
  rw [peripheral_peripheral]
  exact congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath _).symm
    (FundamentalGroup.map_comp_apply f ⟨Subtype.val, continuous_subtype_val⟩ (componentPoint s) c)

end UniversalPairing
