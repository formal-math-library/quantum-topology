/-
The gluing of an ordered complex with ideal vertices and its space.
-/
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.PartiallyIdeal
import Canon.Lemmas.Links2.Proofs.SimplicialComplex.GeometricRealization
import Canon.Lemmas.Topology.TetrahedralGluing.Patch
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.OfComplex
import Canon.Published2.ComplexGluing.Truncated
import Canon.Published2.TruncatedComplex.Basic

/-!
# The gluing of an ordered complex with ideal vertices

In an oriented singular manifold of dimension three every triangle lies in two tetrahedra. The
proofs read such an ordered complex, with a set of ideal vertices, as a gluing of truncated
tetrahedra. This is the official gluing given by the tetrahedra, and the truncated realisation is
the official one.

## Main statements

* `Published2.Links.GluedTriangulation.coface_eq`: the tetrahedron across a face.
* `Published2.Links.GluedTriangulation.cofacePerm_eq`: the map of the vertices across a face.
* `Published2.Links.GluedTriangulation.truncatedGluing_gluingOfComplex`: the gluing.
* `Published2.Links.GluedTriangulation.image_truncation`: the truncated realisation.
* `Published2.Links.GluedTriangulation.image_truncationFaces`: the triangles left by the cuts.
-/

noncomputable section

open Canon Canon.TruncatedGluing Finset Published2.ComplexGluing

namespace Published2.Links.GluedTriangulation

variable {V : Type} [DecidableEq V] [Fintype V] (S : OrientedSingularManifold V) (I : Set V)

/-- The tetrahedra of an ordered complex, with their vertices in order. -/
def tetrahedron (t : S.Simplex 3) : Fin 4 ↪ V :=
  ⟨t.1, t.injective⟩

/-- The vertices of a face. -/
theorem map_tetrahedron (f : S.Simplex 3 × Fin 4) :
    ({f.2}ᶜ : Finset (Fin 4)).map (tetrahedron S f.1) = (f.1.face f.2).vertices := by
  rw [OrderedSimplicialComplex.Simplex.vertices_face]
  ext v
  simp only [tetrahedron, OrderedSimplicialComplex.Simplex.vertices, mem_map, mem_compl,
    mem_singleton, mem_erase, mem_image, mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f.1.injective.ne ha, a, rfl⟩
  · rintro ⟨h, a, rfl⟩
    exact ⟨a, fun e => h (e ▸ rfl), rfl⟩

/-- In an oriented singular manifold every triangle lies in exactly two tetrahedra. -/
theorem isClosed_tetrahedron : IsClosed (tetrahedron S) := fun f => by
  refine ⟨coface S f, ⟨coface_ne f, ?_⟩, fun g ⟨hne, hg⟩ => ?_⟩
  · rw [map_tetrahedron, map_tetrahedron, face_coface]
  · rw [map_tetrahedron, map_tetrahedron] at hg
    have hg := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq hg
    refine eq_coface hg (Int.units_ne_iff_eq_neg.1 fun hs => hne ?_)
    exact (S.existsUnique_coface (f.1.face f.2) (S.inducedSign f)).unique ⟨hg, hs⟩ ⟨rfl, rfl⟩

variable {S}

/-- **The tetrahedron across a face** in the proofs is the official one: the partner of the face in
the gluing given by the tetrahedra. -/
theorem coface_eq (f : S.Simplex 3 × Fin 4) :
    coface S f = (gluing (isClosed_tetrahedron S)).partner f :=
  (isClosed_tetrahedron S f).unique
    ⟨coface_ne f, by rw [map_tetrahedron, map_tetrahedron, face_coface]⟩
    (isClosed_tetrahedron S f).choose_spec.1

/-- **The map of the vertices across a face** in the proofs is that of the official gluing. -/
theorem cofacePerm_eq (f : S.Simplex 3 × Fin 4) :
    cofacePerm S f = (gluing (isClosed_tetrahedron S)).vertexMap f := by
  have hp : (isClosed_tetrahedron S f).choose = coface S f := (coface_eq f).symm
  ext1 a
  rw [gluing, Equiv.ofBijective_apply, hp]
  split_ifs with ha
  · rw [ha, cofacePerm_opposite]
  · exact (congrArg _ (coface_vertex f ha).symm).trans
      (Function.leftInverse_invFun (tetrahedron S _).injective _) |>.symm

variable (S)

/-- **The gluing of an ordered complex** with the ideal vertices `I` in the proofs is the official
gluing of truncated tetrahedra given by its tetrahedra, for every oriented singular manifold. -/
theorem truncatedGluing_gluingOfComplex :
    truncatedGluing (gluingOfComplex S I) =
      ComplexGluing.truncatedGluing (isClosed_tetrahedron S) I := by
  have h : pairing (gluingOfComplex S I) = gluing (isClosed_tetrahedron S) :=
    TetrahedralGluing.Patch.gluing_ext coface_eq cofacePerm_eq
  rw [truncatedGluing, ComplexGluing.truncatedGluing, TruncatedTetrahedralGluing.mk.injEq]
  exact ⟨rfl, heq_of_eq h, HEq.rfl⟩

/-- **The truncated realisation** of the proofs is the official one, the functions on the finite set
of vertices being read as finitely supported functions. -/
theorem image_truncation :
    Finsupp.linearEquivFunOnFinite ℝ ℝ V ''
        TruncatedComplex.truncation S.toPreAbstractSimplicialComplex I =
      (↑) '' idealSpace S I := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hI⟩, rfl⟩
    exact ⟨⟨_, (SimplicialComplex.image_realization_space S.toAbstractSimplicialComplex).subset
      (Set.mem_image_of_mem _ hy)⟩, hI, rfl⟩
  · rintro ⟨⟨x, hx⟩, hI, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (SimplicialComplex.image_realization_space
      S.toAbstractSimplicialComplex).superset hx
    exact ⟨y, ⟨hy, hI⟩, rfl⟩

/-- **The triangles left by the cuts** in the proofs are the official truncation faces. -/
theorem image_truncationFaces :
    Finsupp.linearEquivFunOnFinite ℝ ℝ V ''
        TruncatedComplex.truncationFaces S.toPreAbstractSimplicialComplex I =
      (↑) '' truncationSet S I := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, v, hv, h⟩, rfl⟩
    have hz := (SimplicialComplex.image_realization_space S.toAbstractSimplicialComplex).subset
      (Set.mem_image_of_mem _ hy)
    refine ⟨⟨_, hz⟩, ⟨fun w _ => ?_, v, hv, h⟩, rfl⟩
    obtain ⟨s, -, ⟨h0, h1⟩, -⟩ := Set.mem_iUnion₂.1 hz
    rcases eq_or_ne w v with rfl | hne
    · exact h.le
    · have := add_le_sum (fun i _ => h0 i) (mem_univ v) (mem_univ w) hne.symm
      have h : (Finsupp.linearEquivFunOnFinite ℝ ℝ V y) v = 2 / 3 := h
      linarith
  · rintro ⟨⟨x, hx⟩, ⟨-, v, hv, h⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (SimplicialComplex.image_realization_space
      S.toAbstractSimplicialComplex).superset hx
    exact ⟨y, ⟨hy, v, hv, h⟩, rfl⟩

end Published2.Links.GluedTriangulation
