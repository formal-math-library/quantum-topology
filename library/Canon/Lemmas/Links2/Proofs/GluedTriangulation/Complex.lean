/-
The glued space of a triangulation, its truncation triangles, vertices and faces: those of the
proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.Vertices
import Canon.Published2.Triangulation.Face
import Canon.Published2.Triangulation.TruncatedGluing

/-!
# The complex of a gluing

A gluing `Canon.TetrahedralGluing` of the proofs and the official gluing with the same tetrahedra
have the same glued space, the same truncation triangles, the same ideal vertices, the same faces
and the same number of interior vertices.

## Main results

* `Published2.Links.GluedTriangulation.exists_homeomorph_gluedSpace`: the glued spaces agree, and so
  do the truncation triangles in them.
* `Published2.Links.GluedTriangulation.exists_equiv_vertex`: the vertices agree, and so do the ideal
  ones among them.
* `Published2.Links.GluedTriangulation.numInteriorVertices_eq`: the numbers of interior vertices
  agree.
* `Published2.Links.GluedTriangulation.exists_equiv_face_eq`: the faces agree.
-/

noncomputable section

open Set

namespace Published2.Links.GluedTriangulation

variable (G : Canon.TetrahedralGluing)

/-- **The glued space `Canon.TetrahedralGluing.GluedSpace` is the official
`Published2.Triangulation.GluedSpace`**, for every gluing: the homeomorphism takes the point given
by a point of a truncated tetrahedron to the point given by it. It also takes the truncation
triangles `Canon.TetrahedralGluing.truncationTriangles` to the official
`Published2.Triangulation.truncationTriangles`. -/
theorem exists_homeomorph_gluedSpace :
    ∃ e : G.GluedSpace ≃ₜ Triangulation.GluedSpace (truncatedGluing G),
      (∀ p : G.TruncatedPieces,
        e (Quot.mk _ p) = Triangulation.GluedSpace.mk (truncatedGluing G) ((pieces G).symm p)) ∧
      e '' G.truncationTriangles = Triangulation.truncationTriangles (truncatedGluing G) := by
  refine ⟨(space G).symm, fun p => rfl, ?_⟩
  rw [← image_truncationTriangles, ← image_comp]
  exact image_congr fun p _ => (space G).symm_apply_apply _

/-- **The faces of the proofs are the official ones**: the face `Canon.TetrahedralGluing.face` given
by a side of a tetrahedron goes to the face `Published2.Triangulation.face` given by that side. -/
theorem exists_equiv_face_eq :
    ∃ e : G.Face ≃ (pairing G).Face, ∀ f, e (G.face f) = Triangulation.face (pairing G) f.1 f.2 :=
  ⟨Quot.congrRight fun _ _ => eq_comm, fun _ => rfl⟩

/-- The vertices at which a point of a tetrahedron has a positive coordinate. -/
def support (x : Σ _ : G.Tetrahedron, stdSimplex ℝ (Fin 4)) : Set G.Vertex :=
  G.vertex x.1 '' {v | (x.2 : Fin 4 → ℝ) v ≠ 0}

/-- Glued points have the same vertices with positive coordinates. -/
theorem support_eq_of_glued {x y : Σ _ : G.Tetrahedron, stdSimplex ℝ (Fin 4)}
    (h : (pairing G).Glued x y) : support G x = support G y := by
  obtain ⟨i, hi, hq, hv⟩ := h
  have key : ∀ v, (x.2 : Fin 4 → ℝ) v ≠ 0 →
      G.vertex x.1 v = G.vertex y.1 (G.vertexMap (x.1, i) v) := fun v hp =>
    Quot.sound ⟨i, fun h => hp (by rw [← hi]; exact congrArg _ h.symm), Prod.ext hq.symm rfl⟩
  ext z
  constructor
  · rintro ⟨v, hp, rfl⟩
    exact ⟨_, (hv v).trans_ne hp, (key v hp).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, rfl⟩ := (G.vertexMap (x.1, i)).surjective w
    have hv' := (hv v).symm.trans_ne hw
    exact ⟨v, hv', key v hv'⟩

/-- **The vertices `Canon.TetrahedralGluing.Vertex` are the official ones**: the class of a corner
goes to the vertex of the official complex at that corner. A vertex is ideal in the sense of
`Canon.TetrahedralGluing.Vertex.IsIdeal` exactly when it is ideal in the official sense
`Published2.Triangulation.IsIdealVertex`. -/
theorem exists_equiv_vertex :
    ∃ e : G.Vertex ≃ {x : (pairing G).space // ∃ t a, (pairing G).vertex t a = x},
      (∀ t a, e (G.vertex t a) = ⟨(pairing G).vertex t a, t, a, rfl⟩) ∧
      ∀ x, x.IsIdeal ↔ Triangulation.IsIdealVertex (truncatedGluing G) (e x).1 := by
  have hsound : ∀ x y, G.VertexRel x y →
      (pairing G).vertex x.1 x.2 = (pairing G).vertex y.1 y.2 := by
    rintro x _ ⟨i, hi, rfl⟩
    have h0 : (Pi.single x.2 1 : Fin 4 → ℝ) i = 0 := Pi.single_eq_of_ne hi _
    refine Quot.sound ⟨i, h0, rfl, fun v => ?_⟩
    change (Pi.single (G.vertexMap (x.1, i) x.2) (1 : ℝ) : Fin 4 → ℝ) (G.vertexMap (x.1, i) v) =
      (Pi.single x.2 (1 : ℝ) : Fin 4 → ℝ) v
    simp only [Pi.single_apply, EmbeddingLike.apply_eq_iff_eq]
  have hinj : ∀ t a t' a', (pairing G).vertex t a = (pairing G).vertex t' a' →
      G.vertex t a = G.vertex t' a' := by
    intro t a t' a' h
    have hs : ∀ b : Fin 4, {w | (Pi.single b 1 : Fin 4 → ℝ) w ≠ 0} = {b} := by
      intro b
      ext w
      by_cases e : w = b <;> simp [e]
    have h' := congrArg (Quot.lift (support G) fun _ _ => support_eq_of_glued G) h
    have h1 : ∀ t a, support G ⟨t, Pi.single a 1, single_mem_stdSimplex ℝ a⟩ = {G.vertex t a} :=
      fun t a => (congrArg (G.vertex t '' ·) (hs a)).trans image_singleton
    exact singleton_eq_singleton_iff.1 (((h1 t a).symm.trans h').trans (h1 t' a'))
  let f : G.Vertex → {x : (pairing G).space // ∃ t a, (pairing G).vertex t a = x} :=
    Quot.lift (fun x => ⟨(pairing G).vertex x.1 x.2, x.1, x.2, rfl⟩)
      fun x y h => Subtype.ext (hsound x y h)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun t a => rfl, ?_⟩
  · intro x y h
    induction x using Quot.ind with | mk x => ?_
    induction y using Quot.ind with | mk y => ?_
    exact hinj _ _ _ _ (congrArg Subtype.val h)
  · rintro ⟨_, t, a, rfl⟩
    exact ⟨G.vertex t a, rfl⟩
  · intro x
    induction x using Quot.ind with | mk x => ?_
    constructor
    · rintro ⟨t, a, h, ha⟩
      exact ⟨t, a, ha, congrArg (fun x => (f x).1) h⟩
    · rintro ⟨t, a, ha, h⟩
      exact ⟨t, a, hinj _ _ _ _ h, ha⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **The number of interior vertices `Canon.GluedTriangulation.numInteriorVertices` is the official
one**, `Published2.Triangulation.interiorVertexCount`, for every triangulation of `M`. -/
theorem numInteriorVertices_eq (T : Canon.GluedTriangulation M) :
    T.numInteriorVertices = Triangulation.interiorVertexCount (toPartiallyIdeal T) := by
  obtain ⟨e, -⟩ := exists_equiv_interiorVertex T
  exact (Nat.card_congr e).trans (Nat.card_coe_set_eq _)

end Published2.Links.GluedTriangulation

end
