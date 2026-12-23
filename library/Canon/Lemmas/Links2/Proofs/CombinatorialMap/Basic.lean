/-
Combinatorial maps of the proofs and of the library.
-/
import Canon.CombinatorialMap.Homology
import Canon.Lemmas.CombinatorialMap.Homology
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialMap
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# Combinatorial maps of the proofs and the official ones

`Canon.CombinatorialMap` has the same data as the official ribbon graph `CombinatorialMap` and is
connected. With at least one dart it is also an official `CombinatorialMapB`, whose cells are those
of the given map, and every connected `CombinatorialMapB` with a dart arises in this way.

## Main statements

* `Published2.Links.CombinatorialMap.equivRibbonGraph`: connected ribbon graphs.
* `Published2.Links.CombinatorialMap.edgeOf_eq_edge`: the edge of a dart.
* `Published2.Links.CombinatorialMap.exists_toMap_equiv`: all connected maps arise.
* `Published2.Links.CombinatorialMap.edgeBoundary_eq_boundary`,
  `Published2.Links.CombinatorialMap.boundary₁_eq_boundary`: the boundary modulo 2.
-/

open Equiv.Perm

namespace Published2.Links.CombinatorialMap

/-- The official ribbon graph of a combinatorial map of the proofs: the same darts with the same
rotation and the same involution. -/
def toRibbonGraph (m : Canon.CombinatorialMap) : CombinatorialMap where
  H := m.Dart
  rot := m.rotation
  opp := m.edgeFlip
  opp_opp := m.edgeFlip_edgeFlip
  opp_ne := m.edgeFlip_ne

/-- The combinatorial maps of the proofs are the official ribbon graphs that are connected. -/
def equivRibbonGraph : Canon.CombinatorialMap ≃ {Γ : CombinatorialMap //
    ∀ d e : Γ.H, ∃ g ∈ Subgroup.closure ({Γ.rot, Γ.opp} : Set (Equiv.Perm Γ.H)), g d = e} where
  toFun m := ⟨toRibbonGraph m, m.connected⟩
  invFun Γ :=
    { Dart := Γ.1.H
      rotation := Γ.1.rot
      edgeFlip := Γ.1.opp
      edgeFlip_edgeFlip := Γ.1.opp_opp
      edgeFlip_ne := Γ.1.opp_ne
      connected := Γ.2 }
  left_inv _ := rfl
  right_inv _ := rfl

variable (m : Canon.CombinatorialMap)

/-- A dart of a combinatorial map of the proofs has the same edge in the official ribbon graph. -/
theorem edgeOf_eq_edge (d : m.Dart) : m.edgeOf d = (toRibbonGraph m).edge d := rfl

/-- A combinatorial map of the proofs with at least one dart, as an official combinatorial map with
the same darts, vertices, edges and faces. The face of a dart lies to its left in the official
notion and to its right in that of the proofs, so a dart gets the face of the opposite dart. -/
def toMap [Nonempty m.Dart] : CombinatorialMapB m.Dart m.Vertex m.Edge m.Face where
  rot := m.rotation
  flip := m.edgeFlip
  vert := m.vertexOf
  edge := m.edgeOf
  face d := m.faceOf (m.edgeFlip d)
  flip_flip := m.edgeFlip_edgeFlip
  flip_ne := m.edgeFlip_ne
  vert_surjective := by
    rintro (q | ⟨⟨h⟩⟩)
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      exact ⟨d, rfl⟩
    · exact (h.false (Classical.arbitrary _)).elim
  edge_surjective := Quotient.exists_rep
  face_surjective := by
    rintro (q | ⟨⟨h⟩⟩)
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      exact ⟨m.edgeFlip d, congrArg m.faceOf (m.edgeFlip_edgeFlip d)⟩
    · exact (h.false (Classical.arbitrary _)).elim
  vert_eq_iff d d' := Sum.inl_injective.eq_iff.trans Quotient.eq
  edge_eq_iff d d' := by
    rw [eq_comm, m.edgeOf_eq_iff]
  face_eq_iff d d' := by
    have h : m.rotation⁻¹ * m.edgeFlip = (m.edgeFlip⁻¹ * m.facePerm * m.edgeFlip⁻¹⁻¹)⁻¹ := by
      rw [Canon.CombinatorialMap.facePerm, inv_inv, mul_assoc, mul_assoc, m.edgeFlip_sq, mul_one,
        mul_inv_rev, inv_inv]
    rw [h, sameCycle_inv, sameCycle_conj, inv_inv]
    exact Sum.inl_injective.eq_iff.trans Quotient.eq

/-- The boundary modulo 2 of a chain of edges is the same in both notions. -/
theorem edgeBoundary_eq_boundary [Nonempty m.Dart] [DecidableEq m.Vertex] (x : m.Edge → ZMod 2) :
    m.edgeBoundary x = (toMap m).boundary x := by
  funext v
  have h := (toMap m).star_dotProduct v x
  rw [Finset.sum_filter] at h
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun d _ => by congr

/-- The boundary maps modulo 2 from chains of edges to chains of vertices are the same. -/
theorem boundary₁_eq_boundary [Nonempty m.Dart] [DecidableEq m.Vertex] :
    m.boundary₁ = (toMap m).boundary :=
  LinearMap.ext (edgeBoundary_eq_boundary m)

/-- Without darts there are no edges, and the boundary map of the proofs is zero. Official
combinatorial maps without darts have no vertices. -/
theorem boundary₁_eq_zero [IsEmpty m.Dart] : m.boundary₁ = 0 :=
  LinearMap.ext fun _ => funext fun _ => Finset.sum_of_isEmpty _

/-- Two quotients of a set by the same relation are in bijection. -/
theorem exists_equiv_of_eq_iff {D V W : Type*} {f : D → V} {g : D → W}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ d d', f d = f d' ↔ g d = g d') : ∃ e : V ≃ W, ∀ d, e (f d) = g d := by
  have he : ∀ d, g (Function.surjInv hf (f d)) = g d := fun d =>
    (h _ _).1 (Function.surjInv_eq hf (f d))
  refine ⟨Equiv.ofBijective (fun v => g (Function.surjInv hf v)) ⟨fun v w hvw => ?_, fun w => ?_⟩,
    he⟩
  · rw [← Function.surjInv_eq hf v, ← Function.surjInv_eq hf w]
    exact (h _ _).2 hvw
  · obtain ⟨d, rfl⟩ := hg w
    exact ⟨f d, he d⟩

/-- Every official combinatorial map that is connected and has a dart comes from a combinatorial map
of the proofs, up to the names of the vertices, edges and faces. -/
theorem exists_toMap_equiv {D : Type} {V E F : Type*} [Fintype D] [Nonempty D]
    (M : CombinatorialMapB D V E F)
    (hM : ∀ d e, ∃ g ∈ Subgroup.closure ({M.rot, M.flip} : Set (Equiv.Perm D)), g d = e) :
    ∃ (m : Canon.CombinatorialMap) (_ : Nonempty m.Dart) (δ : D ≃ m.Dart) (ν : V ≃ m.Vertex)
      (ε : E ≃ m.Edge) (φ : F ≃ m.Face), (∀ d, δ (M.rot d) = (toMap m).rot (δ d)) ∧
        (∀ d, δ (M.flip d) = (toMap m).flip (δ d)) ∧ (∀ d, ν (M.vert d) = (toMap m).vert (δ d)) ∧
        (∀ d, ε (M.edge d) = (toMap m).edge (δ d)) ∧ ∀ d, φ (M.face d) = (toMap m).face (δ d) := by
  classical
  let m : Canon.CombinatorialMap :=
    { Dart := D
      rotation := M.rot
      edgeFlip := M.flip
      edgeFlip_edgeFlip := M.flip_flip
      edgeFlip_ne := M.flip_ne
      connected := hM }
  have : Nonempty m.Dart := ‹Nonempty D›
  obtain ⟨ν, hν⟩ := exists_equiv_of_eq_iff M.vert_surjective (toMap m).vert_surjective
    fun d d' => (M.vert_eq_iff d d').trans ((toMap m).vert_eq_iff d d').symm
  obtain ⟨ε, hε⟩ := exists_equiv_of_eq_iff M.edge_surjective (toMap m).edge_surjective
    fun d d' => (M.edge_eq_iff d d').trans ((toMap m).edge_eq_iff d d').symm
  obtain ⟨φ, hφ⟩ := exists_equiv_of_eq_iff M.face_surjective (toMap m).face_surjective
    fun d d' => (M.face_eq_iff d d').trans ((toMap m).face_eq_iff d d').symm
  exact ⟨m, this, Equiv.refl D, ν, ε, φ, fun _ => rfl, fun _ => rfl, hν, hε, hφ⟩

end Published2.Links.CombinatorialMap
