import Canon.Lemmas.SharedLemmasB.ConnectedMap
import Canon.Other.Proofs.Manifold.Surface.CombinatorialMap

/-!
# Two versions of combinatorial maps

`Canon.CombinatorialMap` and `CombinatorialMap` both record a graph on an oriented surface by its
darts, the rotation around the vertices and the involution that passes to the opposite dart. The
first asks in addition that the rotation and the involution act transitively on the darts, which
says that the surface is connected. So the first is the second restricted to connected surfaces.

Both have the same edges. The faces are the cycles of a permutation that passes to the opposite
dart and then turns around its vertex. `Canon.CombinatorialMap.facePerm` turns by the rotation and
keeps the face on one side of the darts, `CombinatorialMap.facePerm` turns by the inverse of the
rotation and keeps the face on the other side. So the two permutations run around the same faces,
in opposite directions and on opposite darts.

## Main definitions

* `Published.Links.CombinatorialMap.equiv`: the maps of the first kind are the maps of the second
  kind with a connected surface.
* `Published.Links.CombinatorialMap.edgeEquiv`: the edges.
* `Published.Links.CombinatorialMap.faceEquiv`: the faces.

## Main results

* `Published.Links.CombinatorialMap.edge_eq`: the types of edges are equal.
* `Published.Links.CombinatorialMap.facePerm_eq_conj`: the face permutation of one map is conjugate,
  by the involution, to the inverse of that of the other.
* `Published.Links.CombinatorialMap.facePerm_eq_facePerm_mirror`: it is the face permutation of the
  mirror image.
* `Published.Links.CombinatorialMap.facePerm_eq_facePerm_iff`: the maps for which the two
  permutations are equal.
-/

namespace Published.Links.CombinatorialMap

/-- A combinatorial map whose rotation and involution act transitively, with this condition left
out. -/
def toMap (m : Canon.CombinatorialMap) : CombinatorialMap where
  H := m.Dart
  rot := m.rotation
  opp := m.edgeFlip
  opp_opp := m.edgeFlip_edgeFlip
  opp_ne := m.edgeFlip_ne

/-- The combinatorial maps `Canon.CombinatorialMap` are the combinatorial maps `CombinatorialMap`
whose surface is connected, with the same darts, the same rotation and the same involution. -/
def equiv : Canon.CombinatorialMap ≃ {Γ : CombinatorialMap // PreconnectedSpace Γ.surface} where
  toFun m := ⟨toMap m, (SharedLemmasB.ConnectedMap.preconnectedSpace_surface_iff _).2 m.connected⟩
  invFun Γ :=
    { Dart := Γ.1.H
      rotation := Γ.1.rot
      edgeFlip := Γ.1.opp
      edgeFlip_edgeFlip := Γ.1.opp_opp
      edgeFlip_ne := Γ.1.opp_ne
      connected := (SharedLemmasB.ConnectedMap.preconnectedSpace_surface_iff _).1 Γ.2 }
  left_inv _ := rfl
  right_inv _ := rfl

variable (m : Canon.CombinatorialMap)

/-- The edges `Canon.CombinatorialMap.Edge` and the edges `CombinatorialMap.Edge` of one map are the
same: the orbits of the involution. -/
theorem edge_eq : m.Edge = (toMap m).Edge :=
  rfl

/-- The edges `Canon.CombinatorialMap.Edge` of a map are its edges `CombinatorialMap.Edge`. -/
def edgeEquiv : m.Edge ≃ (toMap m).Edge :=
  Equiv.refl _

/-- The edge of a dart is the same in both versions. -/
@[simp]
theorem edgeEquiv_edgeOf (d : m.Dart) : edgeEquiv m (m.edgeOf d) = (toMap m).edge d :=
  rfl

/-- The face permutations `Canon.CombinatorialMap.facePerm` and `CombinatorialMap.facePerm` of one
map run around the same faces in opposite directions: the involution conjugates one to the inverse
of the other. -/
theorem facePerm_eq_conj :
    m.facePerm = (toMap m).opp * (toMap m).facePerm⁻¹ * (toMap m).opp :=
  Equiv.ext fun d => (m.edgeFlip.apply_symm_apply (m.facePerm d)).symm

/-- The face permutation `Canon.CombinatorialMap.facePerm` of a map is the face permutation
`CombinatorialMap.facePerm` of its mirror image, in which the rotation is inverted. -/
theorem facePerm_eq_facePerm_mirror :
    m.facePerm = { toMap m with rot := (toMap m).rot.symm : CombinatorialMap }.facePerm :=
  rfl

/-- The face permutations `Canon.CombinatorialMap.facePerm` and `CombinatorialMap.facePerm` of a map
are equal exactly when no vertex has more than two darts. -/
theorem facePerm_eq_facePerm_iff : m.facePerm = (toMap m).facePerm ↔ m.rotation ^ 2 = 1 := by
  rw [pow_two, mul_eq_one_iff_eq_inv]
  exact mul_left_inj m.edgeFlip

/-- Two darts have the same face on one side, for `Canon.CombinatorialMap.facePerm`, exactly when
the opposite darts have the same face on the other side, for `CombinatorialMap.facePerm`. -/
theorem sameCycle_facePerm_iff (d e : m.Dart) :
    m.facePerm.SameCycle d e ↔
      (toMap m).facePerm.SameCycle ((toMap m).opp d) ((toMap m).opp e) :=
  (SharedLemmasB.ConnectedMap.sameCycle_facePerm_iff (toMap m) d e).symm

/-- The cycles of `Canon.CombinatorialMap.facePerm` are the cycles of `CombinatorialMap.facePerm`:
the face of a dart is the face of the opposite dart. -/
def faceEquiv : Quotient (Equiv.Perm.SameCycle.setoid m.facePerm) ≃
    Quotient (Equiv.Perm.SameCycle.setoid (toMap m).facePerm) :=
  Quotient.congr m.edgeFlip (sameCycle_facePerm_iff m)

@[simp]
theorem faceEquiv_mk (d : m.Dart) : faceEquiv m (Quotient.mk _ d) = Quotient.mk _ (m.edgeFlip d) :=
  rfl

end Published.Links.CombinatorialMap
