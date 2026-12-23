/-
Simplices of a gluing of tetrahedra as cells of flags in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.Complex
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.Flags
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.BarycentricCells
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Iso
import Canon.Published2.GluingFlag.SubdivisionVertices
import Canon.Published2.GluingIso

/-!
# Simplices as cells of flags

For every gluing of tetrahedra the bijections of the proofs from the cells of flags to the edges,
and from the vertices of the barycentric subdivision to the cells of flags, are the official ones,
and so are the bijections of the vertices that an isomorphism of gluings induces.

## Main results

* `Published2.Links.GluedTriangulation.edgeEquiv_cellEquivEdge`: the cells of dimension one and the
  edges.
* `Published2.Links.GluedTriangulation.subdivisionVertexEquiv_barycentricVertexEquiv`: the vertices
  of the subdivision.
* `Published2.Links.GluedTriangulation.vertexEquiv_iso`: isomorphisms and vertices.
-/

noncomputable section

namespace Published2.Links.GluedTriangulation

variable (G : Canon.TetrahedralGluing)

/-- The edges of a gluing in the proofs are the official edges. -/
def edgeEquiv : G.Edge ≃ (pairing G).Edge :=
  Quot.congrRight fun _ _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => eq_comm

/-- The cells of flags under the moves with numbers in `J` are the official cells for the set `S`
with the same elements. -/
def cellEquivSet {J : Finset (Fin 4)} {S : Set (Fin 4)} (h : (J : Set (Fin 4)) = S) :
    G.Cell J ≃ GluingFlag.Cell (pairing G) S :=
  (cellEquiv G J).trans (Equiv.cast (congrArg (GluingFlag.Cell (pairing G)) h))

/-- The bijection takes the cell of a flag to the official cell of the flag. -/
theorem cellEquivSet_cell {J : Finset (Fin 4)} {S : Set (Fin 4)} (h : (J : Set (Fin 4)) = S)
    (x : G.Flag) : cellEquivSet G h (G.cell J x) = GluingFlag.Cell.mk (pairing G) S x := by
  subst h
  rfl

/-- The numbers other than one. -/
theorem coe_ne_one : (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) = {1}ᶜ := by
  ext j
  fin_cases j <;> simp

/-- **The bijections from the cells of dimension one to the edges agree**, for every gluing. -/
theorem edgeEquiv_cellEquivEdge (c : G.Cell {0, 2, 3}) :
    edgeEquiv G (G.cellEquivEdge c) =
      GluingFlag.edgeEquiv (pairing G) (cellEquivSet G coe_ne_one c) := by
  induction c using Quot.ind with | mk x => ?_
  refine Eq.trans ?_ (congrArg (GluingFlag.edgeEquiv (pairing G))
    (cellEquivSet_cell G coe_ne_one x)).symm
  rfl

/-- The vertices of a gluing in the proofs are the official vertices. -/
def vertexEquiv : G.Vertex ≃ (pairing G).idealVertices :=
  (exists_equiv_vertex G).choose.trans <| Equiv.subtypeEquivRight fun x =>
    (Prod.exists (p := fun p => (pairing G).vertex p.1 p.2 = x)).symm

/-- The bijection takes the vertex at a corner of a tetrahedron to the official vertex there. -/
theorem vertexEquiv_vertex (t : G.Tetrahedron) (a : Fin 4) :
    vertexEquiv G (G.vertex t a) = ⟨(pairing G).vertex t a, (t, a), rfl⟩ := by
  have h := congrArg Subtype.val ((exists_equiv_vertex G).choose_spec.1 t a)
  exact Subtype.ext h

/-- The numbers other than `j`. -/
theorem coe_erase (j : Fin 4) : ((Finset.univ.erase j : Finset (Fin 4)) : Set (Fin 4)) = {j}ᶜ := by
  ext i
  simp

/-- **The bijections between the vertices of the barycentric subdivision and the cells of flags
agree**, for every gluing. -/
theorem subdivisionVertexEquiv_barycentricVertexEquiv (v : G.barycentric.Vertex) :
    GluingFlag.subdivisionVertexEquiv (pairing G)
        (Equiv.sigmaCongrRight (fun j => cellEquivSet G (coe_erase j))
          (G.barycentricVertexEquiv v)) =
      vertexEquiv G.barycentric v := by
  induction v using Quot.ind with | mk x => ?_
  refine Eq.trans ?_ (vertexEquiv_vertex G.barycentric x.1 x.2).symm
  refine (congrArg (fun c => GluingFlag.subdivisionVertexEquiv (pairing G) ⟨x.2, c⟩)
    (cellEquivSet_cell G (coe_erase x.2) x.1)).trans ?_
  rfl

variable {G} {G' : Canon.TetrahedralGluing}

/-- An isomorphism of gluings in the proofs as an official isomorphism that keeps the numbers of the
vertices. -/
def officialIso (f : G.Iso G') : GluingIso.Iso (pairing G) (pairing G') where
  tetrahedron := f.tetrahedron
  relabel _ := 1
  partner_eq x := f.partner_apply x.1 x.2
  vertexMap_eq x := by simpa using f.vertexMap_apply x.1 x.2

/-- The isomorphisms of the proofs are the official isomorphisms that keep the numbers of the
vertices and the truncated corners. -/
theorem exists_officialIso_eq_iff (e : GluingIso.Iso (pairing G) (pairing G')) :
    (∃ f : G.Iso G', officialIso f = e) ↔ e.relabel = 1 ∧
      ∀ t a, G'.IsIdealCorner (e.tetrahedron t) a ↔ G.IsIdealCorner t a := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨rfl, f.isIdealCorner_apply⟩
  · rintro ⟨h, h'⟩
    obtain ⟨t, r, hp, hv⟩ := e
    subst h
    exact ⟨⟨t, fun t i => hp (t, i), fun t i => by simpa using hv (t, i), h'⟩, rfl⟩

/-- The bijection of the vertices that an official isomorphism induces. -/
theorem vertexEquiv_apply {τ τ' : Type*} {K : TetrahedralGluing τ} {L : TetrahedralGluing τ'}
    (e : GluingIso.Iso K L) (t : τ) (a : Fin 4) :
    e.vertexEquiv ⟨K.vertex t a, (t, a), rfl⟩ =
      ⟨L.vertex (e.tetrahedron t) (e.relabel t a), (e.tetrahedron t, e.relabel t a), rfl⟩ := by
  obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = a := ⟨Equiv.swap 0 a, Equiv.swap_apply_left _ _⟩
  change e.vertexEquiv (GluingFlag.vertexEquiv K (GluingFlag.Cell.mk K _ (t, σ))) = _
  rw [GluingIso.Iso.vertexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- **The bijections of the vertices that an isomorphism of gluings induces agree.** -/
theorem vertexEquiv_iso (f : G.Iso G') (v : G.Vertex) :
    vertexEquiv G' (f.vertexEquiv v) = (officialIso f).vertexEquiv (vertexEquiv G v) := by
  induction v using Quot.ind with | mk x => ?_
  refine (vertexEquiv_vertex G' (f.tetrahedron x.1) x.2).trans ?_
  refine Eq.trans ?_ (congrArg (officialIso f).vertexEquiv (vertexEquiv_vertex G x.1 x.2)).symm
  exact (vertexEquiv_apply (officialIso f) x.1 x.2).symm

end Published2.Links.GluedTriangulation
