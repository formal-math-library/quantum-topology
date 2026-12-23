import Canon.Published3.BruhatTits.Action
import Canon.Bridge.Proofs.CharacterVariety.Tree

/-!
# The tree of classes of lattices

`Canon.BassSerreTree` has the homothety classes of lattices in the plane over any valuation subring
`O` of a field `F`.  The official Bruhat–Tits tree asks for a discrete valuation ring.  For such `O`
the two have the same lattices, classes, edges and actions of `SL₂(F)`.

## Main results

* `homothetySetoid_iff`, `vertexEquiv`, `vertexEquiv_of`: the homothety classes.
* `vertexEquiv_image`, `vertexEquiv_adj_iff`: the images of classes under `SL₂(F)` and the edges.
* `fixesVertex_iff`, `fixesEdge_iff`, `isNontrivialAction_iff`: fixed vertices and edges.
-/

noncomputable section

open scoped MatrixGroups

namespace Published3.Links.LatticeTree

open Canon.BassSerreTree (PlaneLattice)
open BruhatTitsB

variable {F : Type*} [Field F] {O : ValuationSubring F} [IsDiscreteValuationRing O]

/-- A lattice of the proofs as an official one: the same submodule of the plane. -/
def lattice (L : PlaneLattice O) : Lattice O F := ⟨L.1, L.2⟩

/-- **Homothety.**  Two lattices are homothetic exactly if their official classes are equal. -/
theorem homothetySetoid_iff (L L' : PlaneLattice O) :
    Canon.BassSerreTree.homothetySetoid O L L' ↔
      Vertex.mk (lattice L) = Vertex.mk (lattice L') := by
  rw [eq_comm, Vertex.mk_eq_mk_iff]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, a.ne_zero, ha.symm⟩, fun ⟨c, hc, h⟩ => ⟨Units.mk0 c hc, h.symm⟩⟩

/-- The bijection of vertices that takes the class of a lattice to its official class. -/
def vertexEquiv : Canon.BassSerreTree.Vertex O ≃ Vertex O F :=
  Quotient.congr ⟨lattice, fun L => ⟨L.1, L.2⟩, fun _ => rfl, fun _ => rfl⟩ fun L L' =>
    (homothetySetoid_iff L L').trans Quotient.eq''

/-- **The class of a lattice.**  The bijection of vertices takes it to the official class. -/
theorem vertexEquiv_of (L : PlaneLattice O) :
    vertexEquiv (Canon.BassSerreTree.Vertex.of L) = Vertex.mk (lattice L) :=
  rfl

/-- **The image of a vertex under a matrix.**  The bijection of vertices takes it to the image under
the official action. -/
theorem vertexEquiv_image (g : SL(2, F)) (v : Canon.BassSerreTree.Vertex O) :
    vertexEquiv (v.image g) = g • vertexEquiv v := by
  obtain ⟨L, rfl⟩ := v.exists_of
  exact congrArg Vertex.mk (Subtype.ext (Submodule.ext fun x =>
    ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, h⟩⟩))

/-- The bijection of vertices takes edges to edges. -/
theorem vertexEquiv_adj_iff {v w : Canon.BassSerreTree.Vertex O} :
    (tree O F).Adj (vertexEquiv v) (vertexEquiv w) ↔ (Canon.BassSerreTree.graph O).Adj v w := by
  rw [tree, Canon.BassSerreTree.graph, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj,
    vertexEquiv.injective.ne_iff]
  have key : ∀ v w : Canon.BassSerreTree.Vertex O,
      (∃ L L' : Lattice O F, Vertex.mk L = vertexEquiv v ∧ Vertex.mk L' = vertexEquiv w ∧
        IsLocalRing.maximalIdeal O • L'.1 < L.1 ∧ L.1 < L'.1) ↔
      ∃ L L' : PlaneLattice O, Canon.BassSerreTree.Vertex.of L = v ∧
        Canon.BassSerreTree.Vertex.of L' = w ∧
        IsLocalRing.maximalIdeal O • L'.1 < L.1 ∧ L.1 < L'.1 := fun v w =>
    ⟨fun ⟨L, L', h, h', hL⟩ => ⟨⟨L.1, L.2⟩, ⟨L'.1, L'.2⟩, vertexEquiv.injective h,
        vertexEquiv.injective h', hL⟩,
      fun ⟨L, L', h, h', hL⟩ => ⟨lattice L, lattice L', congrArg vertexEquiv h,
        congrArg vertexEquiv h', hL⟩⟩
  rw [key, key]

variable {Γ : Type*} [Group Γ] (ρ : Γ →* SL(2, F))

/-- An element fixes a vertex exactly if it fixes the official vertex. -/
theorem smul_vertexEquiv_eq_iff (γ : Γ) (v : Canon.BassSerreTree.Vertex O) :
    ρ γ • vertexEquiv v = vertexEquiv v ↔ ρ γ • v = v := by
  rw [← vertexEquiv_image, vertexEquiv.apply_eq_iff_eq]
  rfl

variable (O)

/-- **Fixed vertices.**  A subgroup fixes a vertex exactly if it fixes an official vertex. -/
theorem fixesVertex_iff (H : Subgroup Γ) :
    Canon.BassSerreTree.FixesVertex O ρ H ↔ BruhatTits.FixesVertex O ρ H := by
  rw [BruhatTits.FixesVertex, vertexEquiv.surjective.exists]
  simp only [smul_vertexEquiv_eq_iff]
  rfl

/-- **Fixed edges.**  A subgroup fixes an edge exactly if it fixes an official edge. -/
theorem fixesEdge_iff (H : Subgroup Γ) :
    Canon.BassSerreTree.FixesEdge O ρ H ↔ BruhatTits.FixesEdge O ρ H := by
  rw [BruhatTits.FixesEdge, vertexEquiv.surjective.exists₂]
  simp only [smul_vertexEquiv_eq_iff, vertexEquiv_adj_iff]
  rfl

/-- **Nontrivial actions.**  No vertex is fixed by the whole group exactly if the isotropy group of
every official vertex is a proper subgroup. -/
theorem isNontrivialAction_iff :
    Canon.BassSerreTree.IsNontrivialAction O ρ ↔ BruhatTits.IsNontrivialAction O ρ := by
  rw [BruhatTits.IsNontrivialAction, vertexEquiv.surjective.forall]
  refine forall_congr' fun v => ?_
  rw [Ne, Subgroup.eq_top_iff', not_forall]
  simp only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, smul_vertexEquiv_eq_iff]

end Published3.Links.LatticeTree
