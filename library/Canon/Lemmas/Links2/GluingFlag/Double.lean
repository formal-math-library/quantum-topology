/-
Two tetrahedra that are glued along their boundaries, in every universe.
-/
import Canon.Topology.ThreeManifold.IdealTriangulation
import Canon.Topology.ThreeManifold.TuraevViro.Basic

/-!
# The double of a tetrahedron

Two tetrahedra are glued along their boundaries by the identity.  The glued complex has different
vertices, different edges and different triangles.
-/

namespace Published2.GluingFlag

universe u

/-- Two tetrahedra glued along their boundaries by the identity. -/
def double : TetrahedralGluing (ULift.{u} Bool) where
  partner f := (⟨!f.1.down⟩, f.2)
  vertexMap _ := 1
  partner_partner f := by simp
  partner_ne f h := Bool.not_ne_self _ (congrArg (fun f => f.1.down) h)
  vertexMap_self _ := rfl
  vertexMap_partner _ := inv_one.symm

/-- When the triangles are glued by the identity of the labels, two edges of a tetrahedron are
different. -/
theorem edge_ne_of_vertexMap {τ : Type u} {g : TetrahedralGluing τ} (h : ∀ f, g.vertexMap f = 1)
    (t : τ) : g.edge t 0 1 ≠ g.edge t 0 2 := fun he => by
  let f : g.Edge → Sym2 (Fin 4) := Quot.lift (fun x => x.2.1) fun x y ⟨_, _, _, hy⟩ =>
    (hy.trans (by rw [h]; exact congrFun Sym2.map_id _)).symm
  have : s((0 : Fin 4), 1) = s(0, 2) := congrArg f he
  exact absurd this (by decide)

/-- When the triangles are glued by the identity of the labels, the vertices of a tetrahedron are
different. -/
theorem vertex_ne_of_vertexMap {τ : Type u} {g : TetrahedralGluing τ} (h : ∀ f, g.vertexMap f = 1)
    (t : τ) : g.vertex t 0 ≠ g.vertex t 1 := fun he => by
  have := congrArg (Quot.lift (fun x : Σ _ : τ, stdSimplex ℝ (Fin 4) => x.2.1 0)
    fun x y ⟨a, _, _, hy⟩ => (hy 0).symm.trans (by rw [h]; rfl)) he
  simp [TetrahedralGluing.vertex] at this

/-- The double has different vertices. -/
theorem exists_vertex_ne_double : ∃ v w : double.{u}.idealVertices, v ≠ w :=
  ⟨⟨_, (⟨true⟩, 0), rfl⟩, ⟨_, (⟨true⟩, 1), rfl⟩, fun h =>
    vertex_ne_of_vertexMap (fun _ => rfl) _ (congrArg Subtype.val h)⟩

/-- Two edges of a tetrahedron are different in the double. -/
theorem double_edge_ne : double.{u}.edge ⟨true⟩ 0 1 ≠ double.edge ⟨true⟩ 0 2 :=
  edge_ne_of_vertexMap (fun _ => rfl) _

/-- The double has different edges. -/
theorem exists_edge_ne_double : ∃ a b : double.{u}.Edge, a ≠ b := ⟨_, _, double_edge_ne⟩

/-- Two triangles of a tetrahedron are different in the double. -/
theorem exists_face_ne_double : ∃ a b : double.{u}.Face, a ≠ b := by
  refine ⟨Quot.mk _ (⟨true⟩, 0), Quot.mk _ (⟨true⟩, 1), fun h => ?_⟩
  let f : double.{u}.Face → Fin 4 := Quot.lift (fun x => x.2) fun x y h => by rw [← h]; rfl
  have : (0 : Fin 4) = 1 := congrArg f h
  exact absurd this (by decide)

end Published2.GluingFlag
