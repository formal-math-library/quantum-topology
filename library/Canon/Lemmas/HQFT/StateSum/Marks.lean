/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Lemmas.HQFT.StateSum.Homeomorphs
import Canon.Lemmas.StateSum.Graded.Glue
import Canon.Lemmas.Triangulation.SmoothImage

/-!
# Transport of marks and colourings

An X-homeomorphism carries every mark to a mark of the image (`HQFT.StateSum.Mark.push`), and
isomorphisms of marks have identities, inverses and composites.  An embedding of marks that keeps
the order and the degrees of the edges restricts colourings, and an isomorphism of marks gives a
bijection of the colourings (`HQFT.StateSum.Mark.Iso.colEquiv`) that keeps labels and states and
is functorial.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold ContDiff

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The relation of two paths at corresponding vertices is symmetric. -/
theorem homotopic_cast_symm {a b : X} {h : a = b} {p : Path b x} {q : Path a x}
    (hp : (p.cast h rfl).Homotopic q) : (q.cast h.symm rfl).Homotopic p := by
  subst h
  exact hp.symm

/-- The relation of two paths at corresponding vertices is transitive. -/
theorem homotopic_cast_trans {a b c : X} {h : a = b} {h' : b = c} {r : Path c x} {p : Path b x}
    {q : Path a x} (hr : (r.cast h' rfl).Homotopic p) (hp : (p.cast h rfl).Homotopic q) :
    (r.cast (h.trans h') rfl).Homotopic q := by
  subst h
  exact hr.trans hp

variable {M N L : XManifold.{u} X x 2}

namespace Mark

/-- The mark carried along an X-homeomorphism. -/
def push (f : M.XHomeomorph N) (m : Mark x M) : Mark x N where
  T := { m.T with toHomeomorph := m.T.toHomeomorph.trans f.toDiffeomorph.toHomeomorph }
  isOfClass := m.isOfClass.map_diffeomorph f.toDiffeomorph
  path v := (m.path v).cast (f.charMap_comp (m.T.vertex v)) rfl

namespace Iso

/-- A mark is isomorphic to itself over the identity. -/
protected def refl (m : Mark x M) : Mark.Iso (XManifold.XHomeomorph.refl M) m m where
  e := Equiv.refl _
  lt _ _ h _ := h
  mem_iff s := by simp
  apply y y' h := by
    obtain rfl : y' = y := Subtype.ext (funext h)
    rfl
  path v := ⟨rfl, Path.Homotopic.refl _⟩

variable {f : M.XHomeomorph N} {g : N.XHomeomorph L} {m : Mark x M} {m' : Mark x N}
  {m'' : Mark x L}

/-- An isomorphism of marks embeds the one complex in the other with its order. -/
theorem isOrdEmbedding (i : Mark.Iso f m m') :
    IsOrdEmbedding i.e m.T.complex.toPreAbstractSimplicialComplex
      m'.T.complex.toPreAbstractSimplicialComplex :=
  ⟨i.e.injective, i.lt, fun s hs => (i.mem_iff s).2 hs⟩

/-- An isomorphism of marks over an X-homeomorphism is one over any other with the same map. -/
def ofEq {f' : M.XHomeomorph N} (i : Mark.Iso f m m')
    (h : ∀ y, f'.toDiffeomorph y = f.toDiffeomorph y) : Mark.Iso f' m m' where
  e := i.e
  lt := i.lt
  mem_iff := i.mem_iff
  apply y y' hy := (i.apply y y' hy).trans (h _).symm
  path := i.path

/-- The inverse of an isomorphism of marks. -/
protected def symm (i : Mark.Iso f m m') : Mark.Iso f.symm m' m where
  e := i.e.symm
  lt u v huv h := by
    obtain ⟨a, rfl⟩ := i.e.surjective u
    obtain ⟨b, rfl⟩ := i.e.surjective v
    rw [i.e.symm_apply_apply, i.e.symm_apply_apply]
    have hm : {a, b} ∈ m.T.faces := (i.mem_iff _).1 (by simpa using h)
    exact i.isOrdEmbedding.lt_of_map_lt hm (by simp) (by simp) huv
  mem_iff s := by
    rw [← i.mem_iff, Finset.image_image, i.e.self_comp_symm, Finset.image_id]
  apply y y' h := by
    rw [i.apply y' y fun v => by simpa using (h (i.e v)).symm]
    exact (f.toDiffeomorph.symm_apply_apply _).symm
  path v := by
    obtain ⟨a, rfl⟩ := i.e.surjective v
    rw [i.e.symm_apply_apply]
    obtain ⟨h, hp⟩ := i.path a
    exact ⟨h.symm, homotopic_cast_symm hp⟩

/-- The composite of two isomorphisms of marks. -/
protected def trans (i : Mark.Iso f m m') (j : Mark.Iso g m' m'') :
    Mark.Iso (f.trans g) m m'' where
  e := i.e.trans j.e
  lt u v huv h := j.lt _ _ (i.lt u v huv h) (by simpa using (i.mem_iff _).2 h)
  mem_iff s := by
    rw [Equiv.coe_trans, ← Finset.image_image, j.mem_iff, i.mem_iff]
  apply y y'' h := by
    obtain ⟨y', hy'⟩ := exists_extend_mem_stdRealization i.e.injective
      (fun s hs => (i.mem_iff s).2 hs) y
    have h₁ : ∀ v, (y' : Fin m'.T.numVertices → ℝ) (i.e v) =
        (y : Fin m.T.numVertices → ℝ) v := fun v => by
      rw [hy']
      exact i.e.injective.extend_apply _ _ v
    rw [j.apply y' y'' fun w => ?_, i.apply y y' h₁]
    · rfl
    · obtain ⟨v, rfl⟩ := i.e.surjective w
      exact (h v).trans (h₁ v).symm
  path v := by
    obtain ⟨h, hp⟩ := i.path v
    obtain ⟨h', hq⟩ := j.path (i.e v)
    exact ⟨h.trans h', homotopic_cast_trans hq hp⟩

end Iso

/-- A mark is isomorphic to its image over the X-homeomorphism. -/
def pushIso (f : M.XHomeomorph N) (m : Mark x M) : Mark.Iso f m (m.push f) where
  e := Equiv.refl _
  lt _ _ h _ := h
  mem_iff s := by
    change Finset.image id s ∈ m.T.faces ↔ _
    rw [Finset.image_id]
  apply y y' h := by
    obtain rfl : y' = y := Subtype.ext (funext h)
    rfl
  path v := ⟨(f.charMap_comp _).symm, Path.Homotopic.refl _⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {R : Reps k γ}

/-- A change of the degree does not change a label. -/
theorem label_cast {a b : G} (h : a = b) (i : Fin (R.n a)) :
    (⟨b, Fin.cast (congrArg R.n h) i⟩ : R.Label) = ⟨a, i⟩ := by
  subst h
  rfl

/-- Two colourings with the same labels and states, as numbers, are equal. -/
theorem col_ext {m : Mark x M} {c c' : m.Col φ R} (he : ∀ e, (c.1 e : ℕ) = c'.1 e)
    (ht : ∀ t, (c.2 t : ℕ) = c'.2 t) : c = c' := by
  obtain ⟨ℓ, s⟩ := c
  obtain ⟨ℓ', s'⟩ := c'
  obtain rfl : ℓ = ℓ' := funext fun e => Fin.ext (he e)
  obtain rfl : s = s' := funext fun t => Fin.ext (ht t)
  rfl

/-- Edges with the same ends have the same label. -/
theorem col_edge_congr {m : Mark x M} (c : m.Col φ R)
    {e e' : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge} (h : e.1 = e'.1) :
    (c.1 e : ℕ) = c.1 e' := by
  obtain rfl : e = e' := Subtype.ext h
  rfl

/-- Triangles with the same vertices have the same state. -/
theorem col_triangle_congr {m : Mark x M} (c : m.Col φ R)
    {t t' : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle} (h : t.1 = t'.1) :
    (c.2 t : ℕ) = c.2 t' := by
  obtain rfl : t = t' := Subtype.ext h
  rfl

section Restrict

variable {m : Mark x M} {m' : Mark x N} {ι : Fin m.T.numVertices → Fin m'.T.numVertices}
  (hι : IsOrdEmbedding ι m.T.complex.toPreAbstractSimplicialComplex
    m'.T.complex.toPreAbstractSimplicialComplex)
  (hdeg : ∀ e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
    m'.deg φ (ι e.1.1) (ι e.1.2) = m.deg φ e.1.1 e.1.2)

/-- The labelling restricted along an embedding of marks that keeps the degrees. -/
def restrictLabelling (ℓ : m'.EdgeColouring φ R) : m.EdgeColouring φ R := fun e =>
  Fin.cast (congrArg R.n (hdeg e)) (ℓ (OrdEdge.push hι e))

/-- Restriction keeps the labels. -/
theorem label_restrictLabelling (ℓ : m'.EdgeColouring φ R)
    (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    m.label φ R (restrictLabelling hι hdeg ℓ) e = m'.label φ R ℓ (OrdEdge.push hι e) :=
  label_cast (hdeg e) _

/-- The colouring restricted along an embedding of marks that keeps the degrees. -/
def restrictCol (c : m'.Col φ R) : m.Col φ R :=
  ⟨restrictLabelling hι hdeg c.1, fun t => Fin.cast
    (by
      rw [label_restrictLabelling, label_restrictLabelling, label_restrictLabelling]
      rfl)
    (c.2 (OrdTriangle.push hι t))⟩

/-- The restricted colouring has the labels of the images of the edges. -/
theorem restrictCol_label (c : m'.Col φ R)
    (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    m.label φ R (restrictCol hι hdeg c).1 e = m'.label φ R c.1 (OrdEdge.push hι e) :=
  label_cast (hdeg e) _

/-- The restricted colouring has the labels of the images of the edges, as numbers. -/
@[simp]
theorem restrictCol_edge (c : m'.Col φ R)
    (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    ((restrictCol hι hdeg c).1 e : ℕ) = c.1 (OrdEdge.push hι e) :=
  rfl

/-- The restricted colouring has the states of the images of the triangles. -/
@[simp]
theorem restrictCol_triangle (c : m'.Col φ R)
    (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ((restrictCol hι hdeg c).2 t : ℕ) = c.2 (OrdTriangle.push hι t) :=
  rfl

end Restrict

namespace Iso

variable {f : M.XHomeomorph N} {g : N.XHomeomorph L} {m : Mark x M} {m' : Mark x N}
  {m'' : Mark x L}

variable (φ R) in
/-- The bijection of the colourings of two isomorphic marks. -/
def colEquiv (i : Mark.Iso f m m') : m.Col φ R ≃ m'.Col φ R where
  toFun := restrictCol i.symm.isOrdEmbedding fun e => i.symm.deg_eq φ e.2.2
  invFun := restrictCol i.isOrdEmbedding fun e => i.deg_eq φ e.2.2
  left_inv c := by
    refine col_ext (fun e => ?_) fun t => ?_
    · rw [restrictCol_edge, restrictCol_edge]
      exact col_edge_congr c (Prod.ext (i.e.symm_apply_apply _) (i.e.symm_apply_apply _))
    · rw [restrictCol_triangle, restrictCol_triangle]
      exact col_triangle_congr c (Prod.ext (i.e.symm_apply_apply _)
        (Prod.ext (i.e.symm_apply_apply _) (i.e.symm_apply_apply _)))
  right_inv c := by
    refine col_ext (fun e => ?_) fun t => ?_
    · rw [restrictCol_edge, restrictCol_edge]
      exact col_edge_congr c (Prod.ext (i.e.apply_symm_apply _) (i.e.apply_symm_apply _))
    · rw [restrictCol_triangle, restrictCol_triangle]
      exact col_triangle_congr c (Prod.ext (i.e.apply_symm_apply _)
        (Prod.ext (i.e.apply_symm_apply _) (i.e.apply_symm_apply _)))

/-- The bijection of colourings takes the label of the preimage, as a number. -/
@[simp]
theorem colEquiv_edge (i : Mark.Iso f m m') (c : m.Col φ R)
    (e : m'.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    ((i.colEquiv φ R c).1 e : ℕ) = c.1 (OrdEdge.push i.symm.isOrdEmbedding e) :=
  rfl

/-- The bijection of colourings takes the state of the preimage, as a number. -/
@[simp]
theorem colEquiv_state (i : Mark.Iso f m m') (c : m.Col φ R)
    (t : m'.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ((i.colEquiv φ R c).2 t : ℕ) = c.2 (OrdTriangle.push i.symm.isOrdEmbedding t) :=
  restrictCol_triangle i.symm.isOrdEmbedding (fun e => i.symm.deg_eq φ e.2.2) c t

/-- The bijection of colourings keeps the labels. -/
theorem colEquiv_label (i : Mark.Iso f m m') (c : m.Col φ R)
    (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    m'.label φ R (i.colEquiv φ R c).1 (OrdEdge.push i.isOrdEmbedding e) = m.label φ R c.1 e := by
  refine (restrictCol_label i.symm.isOrdEmbedding (fun e => i.symm.deg_eq φ e.2.2) c _).trans
    (congrArg (m.label φ R c.1) ?_)
  exact Subtype.ext (Prod.ext (i.e.symm_apply_apply _) (i.e.symm_apply_apply _))

/-- The bijection of colourings keeps the states. -/
theorem colEquiv_triangle (i : Mark.Iso f m m') (c : m.Col φ R)
    (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ((i.colEquiv φ R c).2 (OrdTriangle.push i.isOrdEmbedding t) : ℕ) = c.2 t := by
  rw [colEquiv_state]
  exact col_triangle_congr c (Prod.ext (i.e.symm_apply_apply _)
    (Prod.ext (i.e.symm_apply_apply _) (i.e.symm_apply_apply _)))

/-- Isomorphisms of marks with the same renaming give the same bijection of colourings. -/
theorem colEquiv_congr {f' : M.XHomeomorph N} (i : Mark.Iso f m m') (j : Mark.Iso f' m m')
    (h : i.e = j.e) : i.colEquiv φ R = j.colEquiv φ R := by
  have hs : ∀ u, i.symm.e u = j.symm.e u := fun u => by
    show i.e.symm u = j.e.symm u
    rw [h]
  refine Equiv.ext fun c => col_ext (fun e => ?_) fun t => ?_
  · rw [colEquiv_edge, colEquiv_edge]
    exact col_edge_congr c (Prod.ext (hs _) (hs _))
  · rw [colEquiv_state, colEquiv_state]
    exact col_triangle_congr c (Prod.ext (hs _) (Prod.ext (hs _) (hs _)))

/-- The identity of a mark gives the identity of its colourings. -/
@[simp]
theorem colEquiv_refl (m : Mark x M) :
    (Iso.refl m).colEquiv φ R = Equiv.refl (m.Col φ R) :=
  Equiv.ext fun c => col_ext (fun _ => col_edge_congr c rfl)
    fun t => (colEquiv_state _ c t).trans (col_triangle_congr c rfl)

/-- A composite isomorphism gives the composite bijection. -/
theorem colEquiv_trans (i : Mark.Iso f m m') (j : Mark.Iso g m' m'') :
    (i.trans j).colEquiv φ R = (i.colEquiv φ R).trans (j.colEquiv φ R) := by
  refine Equiv.ext fun c => col_ext (fun e => ?_) fun t => ?_
  · rw [Equiv.trans_apply, colEquiv_edge, colEquiv_edge, colEquiv_edge]
    exact col_edge_congr c rfl
  · rw [Equiv.trans_apply, colEquiv_state, colEquiv_state, colEquiv_state]
    exact col_triangle_congr c rfl

end Iso

end Mark

end HQFT.StateSum

end
