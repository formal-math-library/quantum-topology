/-
A complex with totally ordered vertices as an ordered complex.
-/
import Canon.Topology.PiecewiseLinear.SimplicialManifold

/-!
# Complexes with totally ordered vertices

A total order of all the vertices of a simplicial complex orders every simplex, compatibly with
passing to faces.  This file gives the resulting ordered simplicial complex.
-/

namespace Published2.OrderedComplex

variable {V : Type*} [LinearOrder V]

/-- The ordered complex of a simplicial complex on a totally ordered type: every simplex carries
the restriction of the order. -/
def ofLinearOrder (K : PreAbstractSimplicialComplex V) : OrderedSimplicialComplex V where
  toPreAbstractSimplicialComplex := K
  lt v w := v < w ∧ ∃ s ∈ K.faces, v ∈ s ∧ w ∈ s
  exists_mem_of_lt {_ _} h := h.2
  irrefl _ h := lt_irrefl _ h.1
  trans s hs _ hu _ _ _ hw h h' := ⟨h.1.trans h'.1, s, hs, hu, hw⟩
  total s hs _ hv _ hw hvw :=
    (lt_or_gt_of_ne hvw).imp (fun h => ⟨h, s, hs, hv, hw⟩) fun h => ⟨h, s, hs, hw, hv⟩

/-- The simplices of the ordered complex are those of the complex. -/
@[simp]
theorem ofLinearOrder_faces (K : PreAbstractSimplicialComplex V) :
    (ofLinearOrder K).faces = K.faces :=
  rfl

/-- On the vertices of a simplex the order is that of the type. -/
theorem ofLinearOrder_lt_iff (K : PreAbstractSimplicialComplex V) {s : Finset V}
    (hs : s ∈ K.faces) {v w : V} (hv : v ∈ s) (hw : w ∈ s) :
    (ofLinearOrder K).lt v w ↔ v < w :=
  ⟨fun h => h.1, fun h => ⟨h, s, hs, hv, hw⟩⟩

end Published2.OrderedComplex
