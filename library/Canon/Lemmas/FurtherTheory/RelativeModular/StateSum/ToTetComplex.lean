/-
The complex of tetrahedra of an H-triangulation with a positive numbering.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Complex
import Canon.RelativeModular.Spherical.StateSum
import Canon.Lemmas.SpineCalculus.QuasiRegular.Corners
import Canon.Lemmas.SpineCalculus.QuasiRegular.OrientedGluing

/-!
# The complex of an H-triangulation

A positive numbering lists the vertices of every tetrahedron of an H-triangulation positively, so
the triangulation is a `SpineCalculus.TetComplex`: its vertices are the points at the corners, its
edges those of the triangulation and its link the edges of the link. A colouring gives each edge
its degree seen from each end.

## Main definitions

* `SpineCalculus.toTetComplex`: the complex.
* `SpineCalculus.toColouring`: the colouring of the complex.

## Main results

* `SpineCalculus.toColouring_value`, `SpineCalculus.toColouring_isAdmissible`.
-/

open TuraevViro
open scoped Manifold

universe w₁

noncomputable section

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] {L : Set M} (H : HTriangulation M L)

/-- The points at the corners of the tetrahedra. -/
def cornerSet : Set M :=
  Set.range fun p : H.tri.Tet × Fin 4 => cornerPoint H.quasiRegular p.1 p.2

/-- A corner as one of the points at the corners. -/
def cornerVertex (t : H.tri.Tet) (a : Fin 4) : cornerSet H :=
  ⟨cornerPoint H.quasiRegular t a, (t, a), rfl⟩

/-- There are finitely many points at the corners. -/
instance fintypeCornerSet : Fintype (cornerSet H) :=
  (Set.finite_range _).fintype

/-- The two ends of an edge among the points at the corners. -/
def vertexEnds (e : H.tri.Edge) : Sym2 (cornerSet H) :=
  s(cornerVertex H (exists_edgeOf_eq e).choose (exists_edgeOf_eq e).choose_spec.choose,
    cornerVertex H (exists_edgeOf_eq e).choose
      (exists_edgeOf_eq e).choose_spec.choose_spec.choose)

/-- The ends are the ends of the edge. -/
theorem map_vertexEnds (e : H.tri.Edge) :
    (vertexEnds H e).map Subtype.val = edgeEnds H.quasiRegular e := by
  obtain ⟨h, he⟩ := (exists_edgeOf_eq e).choose_spec.choose_spec.choose_spec
  conv_rhs => rw [← he]
  rw [edgeEnds_edgeOf H.quasiRegular h]
  rfl

/-- The ends of the edge between two corners. -/
theorem vertexEnds_edgeOf {t : H.tri.Tet} {a b : Fin 4} (h : a ≠ b) :
    vertexEnds H (edgeOf H.tri t a b) = s(cornerVertex H t a, cornerVertex H t b) :=
  Sym2.map.injective Subtype.val_injective ((map_vertexEnds H _).trans
    (edgeEnds_edgeOf H.quasiRegular h))

/-- The sides of the tetrahedra by the position of the opposite vertex. -/
def numberedSide (π : H.tri.Tet → Equiv.Perm (Fin 4)) :
    H.tri.Face × Bool ≃ H.tri.Tet × Fin 4 :=
  H.tri.side.trans
    { toFun := fun p => (p.1, (π p.1).symm p.2)
      invFun := fun p => (p.1, π p.1 p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

variable {G : Type w₁} [AddCommGroup G] (Φ : H.Colouring G)

open Classical in
/-- The degrees that one representative of an edge gives to it, seen from a point. -/
def degreeAt (p : H.tri.Tet × TetEdge) (v : cornerSet H) : G :=
  ∑ a ∈ p.2.1, ∑ b ∈ p.2.1,
    if a ≠ b ∧ cornerPoint H.quasiRegular p.1 a = v then Φ.value p.1 a b else 0

/-- Glued representatives give the same degrees. -/
theorem degreeAt_eq {p q : H.tri.Tet × TetEdge} (h : H.tri.EdgeStep p q) :
    degreeAt H Φ p = degreeAt H Φ q := by
  classical
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  funext v
  simp only [degreeAt]
  rw [h4, Finset.sum_image (H.tri.perm f).injective.injOn, h3, h1]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_image (H.tri.perm f).injective.injOn]
  refine Finset.sum_congr rfl fun b hb => ?_
  have ha' := ne_of_mem_of_not_mem ha h2
  have hb' := ne_of_mem_of_not_mem hb h2
  simp only [(H.tri.perm f).injective.ne_iff, cornerPoint_perm H.quasiRegular f ha',
    Φ.value_perm f a b ha' hb']

/-- The degree of an edge seen from a point, read on any representative. -/
theorem quotLift_degreeAt {t : H.tri.Tet} {a b : Fin 4} (h : a ≠ b) :
    Quot.lift (degreeAt H Φ) (fun _ _ => degreeAt_eq H Φ) (edgeOf H.tri t a b)
        (cornerVertex H t a) = Φ.value t a b := by
  classical
  rw [edgeOf_eq h]
  change degreeAt H Φ (t, ⟨{a, b}, Finset.card_pair h⟩) (cornerVertex H t a) = _
  have hne : cornerPoint H.quasiRegular t b ≠ cornerPoint H.quasiRegular t a :=
    (cornerPoint_injective H.quasiRegular t).ne h.symm
  simp [degreeAt, cornerVertex, Finset.sum_pair h, h, h.symm, hne]

/-- A colouring changes its sign with the orientation of an edge. -/
theorem colouring_value_swap (t : H.tri.Tet) (a b : Fin 4) : Φ.value t b a = -Φ.value t a b := by
  have h0 : Φ.value t b b = 0 := by simpa using Φ.value_add t b b b
  exact eq_neg_of_add_eq_zero_left (by rw [← Φ.value_add t b a b, h0])

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}

/-- The complex of an H-triangulation with a positive numbering: the vertex of a tetrahedron in a
position is the corner with that number. -/
@[reducible] def toTetComplex (hπ : H.tri.IsPositiveNumbering o π) : TetComplex where
  Tet := H.tri.Tet
  Face := H.tri.Face
  Edge := H.tri.Edge
  Vertex := cornerSet H
  side := numberedSide H π
  perm f := (π (H.tri.side (f, true)).1).symm * H.tri.perm f * π (H.tri.side (f, false)).1
  perm_apex f := by simp [numberedSide, Equiv.Perm.mul_def, H.tri.perm_apex]
  sign_perm f := sign_perm_eq_neg_one H.quasiRegular hπ f
  vertex t i := cornerVertex H t (π t i)
  vertex_injective t := fun i j h => (π t).injective
    (cornerPoint_injective H.quasiRegular t (congrArg Subtype.val h))
  vertex_perm f b hb := by
    refine Subtype.ext ?_
    change cornerPoint _ (H.tri.side (f, true)).1 _ = cornerPoint _ (H.tri.side (f, false)).1 _
    simp only [numberedSide, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.Perm.mul_def,
      Equiv.apply_symm_apply]
    refine cornerPoint_perm H.quasiRegular f fun h => hb ?_
    simp [numberedSide, ← h]
  edge t i j := edgeOf H.tri t (π t i) (π t j)
  edge_symm t i j := edgeOf_swap t (π t i) (π t j)
  edge_perm f a b hab ha hb := by
    simp only [numberedSide, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.Perm.mul_def,
      Equiv.apply_symm_apply]
    refine edgeOf_perm f ((π _).injective.ne hab) (fun h => ha ?_) fun h => hb ?_
    all_goals simp [numberedSide, ← h]
  ends := vertexEnds H
  ends_edge t a b hab := vertexEnds_edgeOf H ((π t).injective.ne hab)
  exists_edge_eq e := by
    obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
    exact ⟨t, (π t).symm a, (π t).symm b, (π t).symm.injective.ne hab, by simp⟩
  link := H.linkEdges

variable (hπ : H.tri.IsPositiveNumbering o π)

/-- The colouring of the complex of an H-triangulation. -/
def toColouring : (toTetComplex H hπ).Colouring G where
  value e v := Quot.lift (degreeAt H Φ) (fun _ _ => degreeAt_eq H Φ) e v
  value_neg e u v he := by
    obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
    rw [show (toTetComplex H hπ).ends (edgeOf H.tri t a b) = _ from vertexEnds_edgeOf H hab,
      Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [quotLift_degreeAt H Φ hab, ← edgeOf_swap, quotLift_degreeAt H Φ hab.symm,
        colouring_value_swap]
    · rw [quotLift_degreeAt H Φ hab, ← edgeOf_swap, quotLift_degreeAt H Φ hab.symm,
        colouring_value_swap]
  value_add t a b c hab hbc hac := by
    have h := fun i j (hij : i ≠ j) => quotLift_degreeAt H Φ (t := t) ((π t).injective.ne hij)
    exact ((h a c hac).trans (Φ.value_add t _ (π t b) _)).trans
      (congrArg₂ (· + ·) (h a b hab) (h b c hbc)).symm

/-- The degree of an edge of a tetrahedron seen from the first of its vertices. -/
theorem toColouring_value (t : H.tri.Tet) {a b : Fin 4} (h : a ≠ b) :
    (toColouring H Φ hπ).value (edgeOf H.tri t a b) (cornerVertex H t a) = Φ.value t a b :=
  quotLift_degreeAt H Φ h

/-- An admissible colouring gives an admissible colouring of the complex. -/
theorem toColouring_isAdmissible {X : Set G} (hΦ : Φ.IsAdmissible X) :
    (toColouring H Φ hπ).IsAdmissible X := by
  intro e v hv
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  rw [show (toTetComplex H hπ).ends (edgeOf H.tri t a b) = _ from vertexEnds_edgeOf H hab,
    Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · rw [toColouring_value H Φ hπ t hab]
    exact hΦ t a b hab
  · rw [← edgeOf_swap, toColouring_value H Φ hπ t hab.symm]
    exact hΦ t b a hab.symm

end SpineCalculus

end
