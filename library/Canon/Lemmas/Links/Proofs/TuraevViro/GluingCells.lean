import Canon.Lemmas.SharedLemmasB.Proofs.GluingEdges
import Canon.Topology.ThreeManifold.TuraevViro.Basic

/-!
# Faces and edges of glued tetrahedra

A gluing of finitely many tetrahedra, some of whose corners may be marked for truncation, is
`Canon.TetrahedralGluing`. A gluing of tetrahedra without marks, indexed by any type, is
`TetrahedralGluing`. So the first is the second together with marks that the gluing respects, and
`Canon.TetrahedralGluing.plain` forgets the marks. The faces and the edges of the glued complex do
not depend on the marks, and the two descriptions give the same ones.

## Main results

* `Published.Links.GluedTetrahedra.gluingEquiv`: the gluings with marked corners are the gluings
  of finitely many tetrahedra with a set of corners that the gluing respects.
* `Published.Links.GluedTetrahedra.faceEquiv`, `Published.Links.GluedTetrahedra.existsUnique_face`:
  the faces of the two gluings correspond, in exactly one way that keeps the faces of tetrahedra.
* `Published.Links.GluedTetrahedra.edgeEquiv_edge`: the edge between two vertices of a tetrahedron
  is the same in both; by `Published.Links.GluedTetrahedra.existsUnique_edge` this determines the
  correspondence of the edges.
-/

namespace Published.Links.GluedTetrahedra

/-- A gluing `Canon.TetrahedralGluing` is a gluing `TetrahedralGluing` of finitely many tetrahedra
with a set of marked corners that the gluing respects. -/
def gluingEquiv : Canon.TetrahedralGluing ≃
    Σ (τ : Type) (_ : Fintype τ) (g : TetrahedralGluing τ),
      {m : τ × Fin 4 → Prop // g.RespectsGluing m} where
  toFun T := ⟨T.Tetrahedron, T.fintype, T.plain, _, T.respectsGluing_plain⟩
  invFun x :=
    { Tetrahedron := x.1
      fintype := x.2.1
      partner := x.2.2.1.partner
      vertexMap := x.2.2.1.vertexMap
      partner_partner := x.2.2.1.partner_partner
      partner_ne := x.2.2.1.partner_ne
      vertexMap_opposite := x.2.2.1.vertexMap_self
      vertexMap_partner := x.2.2.1.vertexMap_partner
      IsIdealCorner := fun t v => x.2.2.2.1 (t, v)
      isIdealCorner_glue := fun f v h => (x.2.2.2.2 f.1 f.2 v h.symm).symm }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every gluing `TetrahedralGluing` of finitely many tetrahedra arises from one with marks by
forgetting the marks. -/
theorem plain_gluingEquiv_symm {τ : Type} [Fintype τ] (g : TetrahedralGluing τ)
    (m : {m : τ × Fin 4 → Prop // g.RespectsGluing m}) :
    (gluingEquiv.symm ⟨τ, ‹_›, g, m⟩).plain = g :=
  rfl

variable (T : Canon.TetrahedralGluing)

/-- The faces `TetrahedralGluing.Face` of a gluing without its marks are the faces
`Canon.TetrahedralGluing.Face` of the gluing: both are pairs of faces of tetrahedra that are glued
to each other. -/
def faceEquiv : T.plain.Face ≃ T.Face where
  toFun := Quot.map id fun _ _ h => h.symm
  invFun := Quot.map id fun _ _ h => h.symm
  left_inv x := by induction x using Quot.ind with | mk f => rfl
  right_inv x := by induction x using Quot.ind with | mk f => rfl

/-- The correspondence of faces keeps the face that each face of a tetrahedron gives. -/
theorem faceEquiv_mk (f : T.Tetrahedron × Fin 4) : faceEquiv T (Quot.mk _ f) = T.face f :=
  rfl

/-- `Canon.TetrahedralGluing.Face` agrees with `TetrahedralGluing.Face`: exactly one bijection of
the two sets of faces takes the class of every face of a tetrahedron to its class. -/
theorem existsUnique_face :
    ∃! e : T.plain.Face ≃ T.Face, ∀ f : T.Tetrahedron × Fin 4, e (Quot.mk _ f) = T.face f :=
  ⟨faceEquiv T, faceEquiv_mk T, fun e he => Equiv.ext fun x => by
    induction x using Quot.ind with | mk f => exact he f⟩

/-- `Canon.TetrahedralGluing.edge` agrees with `TetrahedralGluing.edge`: the bijection of the edges
of a gluing without its marks and of the gluing takes the edge between two vertices of a
tetrahedron to the edge between them. -/
theorem edgeEquiv_edge (t : T.Tetrahedron) (a b : Fin 4) (h : a ≠ b) :
    SharedLemmasB.GluingEdges.edgeEquiv T (T.plain.edge t a b h) = T.edge t a b h :=
  SharedLemmasB.GluingEdges.edgeEquiv_edge T t a b h

/-- The bijection of the edges is the only one under which `Canon.TetrahedralGluing.edge` agrees
with `TetrahedralGluing.edge`. -/
theorem existsUnique_edge :
    ∃! e : T.plain.Edge ≃ T.Edge, ∀ (t : T.Tetrahedron) (a b : Fin 4) (h : a ≠ b),
      e (T.plain.edge t a b h) = T.edge t a b h := by
  refine ⟨_, edgeEquiv_edge T, fun e he => Equiv.ext fun x => ?_⟩
  induction x using Quot.ind with
  | mk x =>
    obtain ⟨t, z, hz⟩ := x
    induction z using Sym2.ind with
    | h a b => exact he t a b fun h => hz (Sym2.mk_isDiag_iff.2 h)

end Published.Links.GluedTetrahedra
