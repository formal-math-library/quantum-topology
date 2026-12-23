import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.MTriangulation

/-!
# Renaming the faces and turning their corners

The exchange matrix of an `m`-triangulation is the restriction to the inner vertices of a matrix
on all vertices, a sum of the arrows inside the faces. Two triangulations with the same gluing up
to a renaming of faces and edges and a turn of the corners of each face have the same inner
vertices and the same matrix.

* `GarsideBaxter.DonaldsonThomas.vertexExchange`: the matrix on all vertices.
* `GarsideBaxter.DonaldsonThomas.rotate`: the turn of a face on its vertices.
* `GarsideBaxter.DonaldsonThomas.SideIso`: the same gluing up to names and turns.
-/

open Cluster

namespace GarsideBaxter.DonaldsonThomas

variable {m : ℕ}

/-- The arrows inside a triangle, with sign. -/
def innerArrows (m : ℕ) : Matrix (TriangleVertex m) (TriangleVertex m) ℤ :=
  Matrix.of fun p r => Surface.triangleExchange p.toSmallVertex r.toSmallVertex

/-- The turn by `d` of the vertices of a triangle: the weight at the corner `k` moves to the
corner `k + d`. -/
def turnVertex : Fin 3 → TriangleVertex m → TriangleVertex m
  | 0 => id
  | 1 => TriangleVertex.fromCAB
  | 2 => TriangleVertex.fromBCA

/-- The weights after a turn. -/
theorem faceWeight_turnVertex (d : Fin 3) (p : TriangleVertex m) (k : Fin 3) :
    faceWeight (turnVertex d p) (k + d) = faceWeight p k := by
  fin_cases d <;> fin_cases k <;> rfl

/-- The turn of a triangle as a bijection of its vertices. -/
def rotate (d : Fin 3) : TriangleVertex m ≃ TriangleVertex m where
  toFun := turnVertex d
  invFun := turnVertex (-d)
  left_inv p := ext_faceWeight fun k => by
    have := faceWeight_turnVertex (-d) (turnVertex d p) (k + d)
    rwa [add_neg_cancel_right, faceWeight_turnVertex] at this
  right_inv p := ext_faceWeight fun k => by
    have := faceWeight_turnVertex d (turnVertex (-d) p) (k + -d)
    rwa [neg_add_cancel_right, faceWeight_turnVertex] at this

/-- The weights after a turn. -/
@[simp] theorem faceWeight_rotate (d : Fin 3) (p : TriangleVertex m) (k : Fin 3) :
    faceWeight (rotate d p) (k + d) = faceWeight p k :=
  faceWeight_turnVertex d p k

/-- A turn keeps the arrows inside a triangle. -/
theorem innerArrows_rotate (d : Fin 3) (p r : TriangleVertex m) :
    innerArrows m (rotate d p) (rotate d r) = innerArrows m p r := by
  have hw : ∀ (q : TriangleVertex m) (k : Fin 3), (q.toSmallVertex.1 k : ℕ) = faceWeight q k :=
    fun q k => by fin_cases k <;> rfl
  simp only [innerArrows, Matrix.of_apply, Surface.triangleExchange, Surface.SmallVertex.IsArrow,
    hw]
  refine (Fintype.sum_equiv (Equiv.addRight d) _ _ fun k => ?_).symm
  simp only [Equiv.coe_addRight, add_right_comm k d, faceWeight_rotate]

section Exchange

variable {F E : Type*} [Fintype F]

open Classical in
/-- The exchange matrix on all vertices of the `m`-triangulation of glued triangles: the arrows
inside the triangles. -/
noncomputable def vertexExchange (side : F → Fin 3 → E) (m : ℕ) :
    Matrix (Quot (VertexGlued side m)) (Quot (VertexGlued side m)) ℤ :=
  ∑ f, amalgamate (fun p => Quot.mk (VertexGlued side m) (f, p)) (innerArrows m)

open Classical in
/-- The matrix on all vertices, face by face. -/
theorem vertexExchange_apply (side : F → Fin 3 → E) (a b : Quot (VertexGlued side m)) :
    vertexExchange side m a b = ∑ f, ∑ p : TriangleVertex m, ∑ r : TriangleVertex m,
      if Quot.mk _ (f, p) = a ∧ Quot.mk _ (f, r) = b then innerArrows m p r else 0 := by
  simp only [vertexExchange, Matrix.sum_apply, amalgamate, Matrix.of_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h <;> simp [h]

/-- The exchange matrix is the part of it on the inner vertices. -/
theorem mTriangulationExchange_eq_submatrix {S : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S F E) :
    mTriangulationExchange T m =
      (vertexExchange T.side m).submatrix (fun u : InnerVertex T.side m => u.1)
        (fun u : InnerVertex T.side m => u.1) :=
  Matrix.ext fun u w => (mTriangulationExchange_apply T u w).trans
    (vertexExchange_apply T.side u.1 w.1).symm

end Exchange

variable {F F' E E' : Type*}

/-- The labellings `side` and `side'` glue the same sides after renaming the faces by `face` and
turning the corners of each face `f` by `turn f`. -/
structure SideIso (side : F → Fin 3 → E) (side' : F' → Fin 3 → E') where
  /-- The names of the faces. -/
  face : F ≃ F'
  /-- The turns of the faces. -/
  turn : F → Fin 3
  /-- Two sides are glued exactly when their images are. -/
  side_eq_iff : ∀ f k g l,
    side' (face f) (k + turn f) = side' (face g) (l + turn g) ↔ side f k = side g l

namespace SideIso

variable {side : F → Fin 3 → E} {side' : F' → Fin 3 → E'} (e : SideIso side side')

/-- The vertices of the faces, renamed and turned. -/
def faceVertexEquiv : F × TriangleVertex m ≃ F' × TriangleVertex m :=
  (Equiv.prodShear (Equiv.refl F) fun f => rotate (e.turn f)).trans
    (Equiv.prodCongr e.face (Equiv.refl _))

/-- The image of a vertex of a face. -/
theorem faceVertexEquiv_apply (f : F) (p : TriangleVertex m) :
    e.faceVertexEquiv (f, p) = (e.face f, rotate (e.turn f) p) := rfl

/-- Two sides are one side exactly when their images are. -/
theorem side_index_eq_iff {f g : F} {k l : Fin 3} :
    (e.face f, k + e.turn f) = (e.face g, l + e.turn g) ↔ (f, k) = (g, l) := by
  constructor
  · intro h
    obtain rfl := e.face.injective (congrArg Prod.fst h)
    rw [add_right_cancel (congrArg Prod.snd h)]
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rfl

/-- Gluing is preserved. -/
theorem vertexGlued_iff (a b : F × TriangleVertex m) :
    VertexGlued side m a b ↔
      VertexGlued side' m (e.faceVertexEquiv a) (e.faceVertexEquiv b) := by
  obtain ⟨f, p⟩ := a
  obtain ⟨g, r⟩ := b
  simp only [VertexGlued, faceVertexEquiv_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, l, hne, hs, h₁, h₂, h₃, h₄⟩
    refine ⟨k + e.turn f, l + e.turn g, fun h => hne (e.side_index_eq_iff.1 h),
      (e.side_eq_iff f k g l).2 hs, ?_⟩
    simp only [add_right_comm _ (e.turn f), add_right_comm _ (e.turn g), faceWeight_rotate]
    exact ⟨h₁, h₂, h₃, h₄⟩
  · rintro ⟨k', l', h⟩
    obtain ⟨k, rfl⟩ : ∃ k, k + e.turn f = k' := ⟨k' - e.turn f, sub_add_cancel _ _⟩
    obtain ⟨l, rfl⟩ : ∃ l, l + e.turn g = l' := ⟨l' - e.turn g, sub_add_cancel _ _⟩
    simp only [ne_eq, e.side_index_eq_iff, e.side_eq_iff, add_right_comm _ (e.turn f),
      add_right_comm _ (e.turn g), faceWeight_rotate] at h
    exact ⟨k, l, h⟩

/-- The vertices of the two `m`-triangulations. -/
def vertexEquiv : Quot (VertexGlued side m) ≃ Quot (VertexGlued side' m) :=
  Quot.congr e.faceVertexEquiv e.vertexGlued_iff

/-- The image of the class of a vertex of a face. -/
@[simp] theorem vertexEquiv_mk (a : F × TriangleVertex m) :
    e.vertexEquiv (Quot.mk _ a) = Quot.mk _ (e.faceVertexEquiv a) := rfl

/-- Inner vertices go to inner vertices. -/
theorem isInner_iff (v : Quot (VertexGlued side m)) :
    (∀ a, Quot.mk _ a = v → ∀ k : Fin 3, faceWeight a.2 (k + 2) = 0 →
        ∃ q : F × Fin 3, q ≠ (a.1, k) ∧ side q.1 q.2 = side a.1 k) ↔
      ∀ a, Quot.mk _ a = e.vertexEquiv v → ∀ k : Fin 3, faceWeight a.2 (k + 2) = 0 →
        ∃ q : F' × Fin 3, q ≠ (a.1, k) ∧ side' q.1 q.2 = side' a.1 k := by
  constructor
  · intro h a ha k hk
    obtain ⟨⟨f, p⟩, rfl⟩ := e.faceVertexEquiv.surjective a
    rw [← e.vertexEquiv_mk, e.vertexEquiv.apply_eq_iff_eq] at ha
    obtain ⟨j, rfl⟩ : ∃ j, j + e.turn f = k := ⟨k - e.turn f, sub_add_cancel _ _⟩
    simp only [faceVertexEquiv_apply, add_right_comm _ (e.turn f), faceWeight_rotate] at hk
    obtain ⟨⟨g, l⟩, hne, hs⟩ := h (f, p) ha j hk
    exact ⟨(e.face g, l + e.turn g), fun h => hne (e.side_index_eq_iff.1 h),
      (e.side_eq_iff g l f j).2 hs⟩
  · rintro h ⟨f, p⟩ ha k hk
    obtain ⟨⟨g', l'⟩, hne, hs⟩ := h _ (by rw [← ha, vertexEquiv_mk]) (k + e.turn f)
      (by simpa only [faceVertexEquiv_apply, add_right_comm _ (e.turn f), faceWeight_rotate]
        using hk)
    obtain ⟨g, rfl⟩ := e.face.surjective g'
    obtain ⟨l, rfl⟩ : ∃ l, l + e.turn g = l' := ⟨l' - e.turn g, sub_add_cancel _ _⟩
    exact ⟨(g, l), fun h => hne (e.side_index_eq_iff.2 h), (e.side_eq_iff g l f k).1 hs⟩

/-- The inner vertices of the two `m`-triangulations. -/
def innerVertexEquiv : InnerVertex side m ≃ InnerVertex side' m :=
  e.vertexEquiv.subtypeEquiv e.isInner_iff

/-- The matrix on all vertices is the same. -/
theorem vertexExchange_eq [Fintype F] [Fintype F'] (a b : Quot (VertexGlued side m)) :
    vertexExchange side' m (e.vertexEquiv a) (e.vertexEquiv b) = vertexExchange side m a b := by
  classical
  rw [vertexExchange_apply, vertexExchange_apply, ← e.face.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← (rotate (e.turn f)).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (rotate (e.turn f)).sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [← faceVertexEquiv_apply, ← vertexEquiv_mk, Equiv.apply_eq_iff_eq, innerArrows_rotate]

end SideIso

end GarsideBaxter.DonaldsonThomas
