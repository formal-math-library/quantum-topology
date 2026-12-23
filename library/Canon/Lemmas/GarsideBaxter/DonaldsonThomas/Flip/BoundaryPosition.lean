import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.InnerVertices
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideFlip
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.SeedRun
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents

/-!
# The frozen vertices along a change of seed

A frozen vertex of an `m`-triangulation lies at one position of one boundary interval: the
interval as a set of points of the surface, and the weight of the vertex at the second end of the
interval.  These two do not depend on the triangulation, so a bijection between the vertices of
two triangulations of one surface can be asked to follow a given map of positions.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.IsBoundaryPosition`: a vertex lies at a position of an interval.
* `GarsideBaxter.DonaldsonThomas.IsBoundaryTracked`: a bijection of vertices follows a map of
  positions.

## Main statements

* `GarsideBaxter.DonaldsonThomas.IsBoundaryPosition.unique`: a vertex has at most one position.
* `GarsideBaxter.DonaldsonThomas.IsBoundaryTracked.comp`,
  `GarsideBaxter.DonaldsonThomas.IsBoundaryTracked.symm`: composition and inverse.
* `GarsideBaxter.DonaldsonThomas.SideIso.isBoundaryTracked`,
  `GarsideBaxter.DonaldsonThomas.SideFlip.isBoundaryTracked`: a renaming and a diagonal exchange.
* `GarsideBaxter.DonaldsonThomas.exists_edgeSet_eq`: two triangulations have one set of intervals.
-/

open Cluster FockGoncharov Surface

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M} {F F' F'' E E' E'' : Type*}
  {T : IdealTriangulation ↥((P : Set M)ᶜ) F E} {T' : IdealTriangulation ↥((P : Set M)ᶜ) F' E'}
  {T'' : IdealTriangulation ↥((P : Set M)ᶜ) F'' E''}

variable (T) in
/-- The vertex `v` is at the position `key.2` of the boundary interval `key.1`: it is a vertex on
a boundary side of a face, and its weight at the second corner of the side is `key.2`. -/
def IsBoundaryPosition (v : Quot (VertexGlued T.side m)) (key : Set M × ℕ) : Prop :=
  ∃ f k p, T.IsBoundaryEdge (T.side f k) ∧ Quot.mk _ (f, p) = v ∧
    faceWeight p (k + 2) = 0 ∧ faceWeight p (k + 1) = key.2 ∧
    Subtype.val '' T.edgeSet (T.side f k) = key.1

variable (T T') in
/-- The bijection of vertices carries a vertex at a position `key` to one at the position
`r key`. -/
def IsBoundaryTracked (r : Set M × ℕ → Set M × ℕ)
    (τ : Quot (VertexGlued T'.side m) ≃ Quot (VertexGlued T.side m)) : Prop :=
  ∀ v key, IsBoundaryPosition T' v key → IsBoundaryPosition T (τ v) (r key)

/-- A vertex on a boundary side is no other vertex of a face. -/
theorem eq_of_mk_eq_of_isBoundaryEdge {f : F} {k : Fin 3} {p : TriangleVertex m}
    (hb : T.IsBoundaryEdge (T.side f k)) (hk : faceWeight p (k + 2) = 0)
    {a : F × TriangleVertex m} (h : Quot.mk (VertexGlued T.side m) a = Quot.mk _ (f, p)) :
    a = (f, p) := by
  rcases (mk_eq_mk_iff T).1 h with h | ⟨i, l, hne, hs, -, hl, -⟩
  · exact h
  obtain rfl : l = k := by simpa using eq_of_faceWeight_eq_zero hl hk
  exact absurd (hb.unique (y₁ := (a.1, i)) (y₂ := (f, l)) hs rfl) hne

/-- **A vertex has at most one position.** -/
theorem IsBoundaryPosition.unique {v : Quot (VertexGlued T.side m)} {key key' : Set M × ℕ}
    (h : IsBoundaryPosition T v key) (h' : IsBoundaryPosition T v key') : key = key' := by
  obtain ⟨f, k, p, hb, rfl, hk, hpos, hset⟩ := h
  obtain ⟨g, l, q, -, hv, hl, hpos', hset'⟩ := h'
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (eq_of_mk_eq_of_isBoundaryEdge hb hk hv)
  obtain rfl : l = k := by simpa using eq_of_faceWeight_eq_zero hl hk
  exact Prod.ext (hset.symm.trans hset') (hpos.symm.trans hpos')

/-- A vertex with a position is frozen. -/
theorem IsBoundaryPosition.notMem_innerVertices {v : Quot (VertexGlued T.side m)}
    {key : Set M × ℕ} (h : IsBoundaryPosition T v key) : v ∉ innerVertices T.side m := by
  rintro ⟨u, rfl⟩
  obtain ⟨f, k, p, hb, hv, hk, -⟩ := h
  obtain ⟨q, hne, hq⟩ := u.2 (f, p) hv k hk
  exact hne (hb.unique (y₁ := q) (y₂ := (f, k)) hq rfl)

/-- A frozen vertex has a position. -/
theorem exists_isBoundaryPosition {v : Quot (VertexGlued T.side m)}
    (hv : v ∉ innerVertices T.side m) : ∃ key, IsBoundaryPosition T v key := by
  obtain ⟨⟨f, p⟩, rfl⟩ := Quot.exists_rep v
  by_contra hno
  refine hv ⟨⟨Quot.mk _ (f, p), fun a ha k hk => ?_⟩, rfl⟩
  by_contra hq
  exact hno ⟨(_, faceWeight a.2 (k + 1)), a.1, k, a.2,
    ⟨(a.1, k), rfl, fun q hs => by_contra fun hne => hq ⟨q, hne, hs⟩⟩, ha, hk, rfl, rfl⟩

/-- The identity follows the identity. -/
theorem isBoundaryTracked_refl :
    IsBoundaryTracked T T id (Equiv.refl (Quot (VertexGlued T.side m))) :=
  fun _ _ h => h

/-- Composition. -/
theorem IsBoundaryTracked.comp {r r' : Set M × ℕ → Set M × ℕ}
    {τ : Quot (VertexGlued T'.side m) ≃ Quot (VertexGlued T.side m)}
    {τ' : Quot (VertexGlued T''.side m) ≃ Quot (VertexGlued T'.side m)}
    (h : IsBoundaryTracked T T' r τ) (h' : IsBoundaryTracked T' T'' r' τ') :
    IsBoundaryTracked T T'' (r ∘ r') (τ'.trans τ) :=
  fun v key hv => h _ _ (h' v key hv)

/-- The inverse of a bijection that keeps the positions and the inner vertices keeps the
positions. -/
theorem IsBoundaryTracked.symm {τ : Quot (VertexGlued T'.side m) ≃ Quot (VertexGlued T.side m)}
    (hτ : ∀ a, τ a ∈ innerVertices T.side m ↔ a ∈ innerVertices T'.side m)
    (h : IsBoundaryTracked T T' id τ) : IsBoundaryTracked T' T id τ.symm := fun v key hv => by
  obtain ⟨key', hkey⟩ := exists_isBoundaryPosition (T := T') (v := τ.symm v) fun hmem =>
    hv.notMem_innerVertices (by simpa using (hτ _).2 hmem)
  obtain rfl := (h _ _ hkey).unique (by simpa using hv)
  exact hkey

/-- A renaming and turn of the faces that keeps the boundary intervals keeps the positions. -/
theorem SideIso.isBoundaryTracked (e : SideIso T.side T'.side)
    (hedge : ∀ f k, T.IsBoundaryEdge (T.side f k) →
      T'.edgeSet (T'.side (e.face f) (k + e.turn f)) = T.edgeSet (T.side f k)) :
    IsBoundaryTracked T' T id (e.vertexEquiv : Quot (VertexGlued T.side m) ≃ _) := by
  rintro _ key ⟨f, k, p, hb, rfl, hk, hpos, hset⟩
  refine ⟨e.face f, k + e.turn f, rotate (e.turn f) p,
    ⟨(e.face f, k + e.turn f), rfl, ?_⟩, rfl, ?_, ?_, by rw [hedge f k hb]; exact hset⟩
  · rintro ⟨g', l'⟩ hq
    obtain ⟨g, rfl⟩ := e.face.surjective g'
    obtain ⟨l, rfl⟩ : ∃ l, l + e.turn g = l' := ⟨l' - e.turn g, sub_add_cancel _ _⟩
    exact e.side_index_eq_iff.2
      (hb.unique (y₁ := (g, l)) (y₂ := (f, k)) ((e.side_eq_iff g l f k).1 hq) rfl)
  · rwa [add_right_comm, faceWeight_rotate]
  · rwa [add_right_comm, faceWeight_rotate]

/-- A diagonal exchange keeps the positions. -/
theorem SideFlip.isBoundaryTracked [DecidableEq F] {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂)
    (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    IsBoundaryTracked T (T.diagonalExchange hf hd) id
      (SideFlip.vertexEquiv hf hd T.side_le_two :
        Quot (VertexGlued (T.diagonalExchange hf hd).side m) ≃ _) := by
  rintro _ key ⟨f, k, p, hb, rfl, hk, hpos, hset⟩
  have hmap : IsSideMap (flipSide T.side f₁ k₁ f₂ k₂) T.side
      (SideFlip.toOld f₁ k₁ f₂ k₂ (m := m)) _ (f₁, k₁) (f₂, k₂) :=
    SideFlip.isSideMap_toOld hf hd T.side_le_two
  have hne : ∀ q, q = (f₁, k₁) ∨ q = (f₂, k₂) →
      (T.diagonalExchange hf hd).side q.1 q.2 ≠ (T.diagonalExchange hf hd).side f k :=
      fun q hq e => by
    have hdiag : (T.diagonalExchange hf hd).side f₁ k₁ = (T.diagonalExchange hf hd).side f₂ k₂ :=
      hmap.diag
    rcases hq with rfl | rfl
    · exact hf (congrArg Prod.fst (hb.unique (y₁ := (f₁, k₁)) (y₂ := (f₂, k₂)) e
        (hdiag.symm.trans e)))
    · exact hf (congrArg Prod.fst (hb.unique (y₁ := (f₁, k₁)) (y₂ := (f₂, k₂)) (hdiag.trans e) e))
  set π := DiagonalExchange.perm f₁ k₁ f₂ k₂
  obtain ⟨hface, h0, hpk⟩ := hmap.map_side (f, k) (fun e => hne _ (.inl e) rfl)
    (fun e => hne _ (.inr e) rfl) p hk
  have hside : ∀ q : F × Fin 3, T.side (π q).1 (π q).2 =
      (T.diagonalExchange hf hd).side q.1 q.2 := hmap.side_eq
  refine ⟨(π (f, k)).1, (π (f, k)).2, (SideFlip.toOld f₁ k₁ f₂ k₂ (f, p)).2, ?_,
    congrArg (Quot.mk _) (Prod.ext hface.symm rfl), h0, ?_, ?_⟩
  · refine ⟨π (f, k), rfl, fun q hq => ?_⟩
    obtain ⟨q, rfl⟩ := π.surjective q
    simp only [hside] at hq
    exact congrArg π (hb.unique hq rfl)
  · refine Eq.trans ?_ hpos
    have := sum_faceWeight p k
    have := sum_faceWeight (SideFlip.toOld f₁ k₁ f₂ k₂ (f, p)).2 (π (f, k)).2
    simp only at *
    omega
  · rw [hside]
    refine Eq.trans (congrArg (Subtype.val '' ·) ?_) hset
    refine ((T.isDiagonalExchange_diagonalExchange hf hd).2.2.2.1 _ fun e => ?_).symm
    exact hne _ (.inl rfl) ((flipSide_fst T.side f₁ k₁ f₂ k₂ hf).trans e.symm)

/-- A renaming of the vertices that moves inner vertices alone keeps the positions. -/
theorem isBoundaryTracked_of_forall {τ : Equiv.Perm (Quot (VertexGlued T.side m))}
    (h : ∀ v, v ∉ innerVertices T.side m → τ v = v) : IsBoundaryTracked T T id τ :=
  fun v key hv => by rwa [h v hv.notMem_innerVertices]

/-- The positions of the transported triangulation are the images of the old ones. -/
theorem isBoundaryTracked_mappedTriangulation (h : M ≃ₜ M) (hh : ∀ p, h p ∈ P ↔ p ∈ P) :
    IsBoundaryTracked T (mappedTriangulation h hh T) (fun key => (h ⁻¹' key.1, key.2))
      (Equiv.refl (Quot (VertexGlued T.side m))) := by
  rintro _ ⟨I, a⟩ ⟨f, k, p, hb, rfl, hk, hpos, hset⟩
  refine ⟨f, k, p, hb, rfl, hk, hpos, ?_⟩
  rw [← (show _ = I from hset), mappedTriangulation, IdealTriangulation.congr_edgeSet]
  ext x
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
    exact ⟨y, hy, h.injective he⟩

variable (T') in
/-- **Two triangulations of a surface have one set of boundary intervals.** -/
theorem exists_edgeSet_eq {e : E} (hb : T.IsBoundaryEdge e) :
    ∃ e' : E', T.edgeSet e = T'.edgeSet e' := by
  have := T.finite_edges
  have := T'.finite_edges
  obtain ⟨τ, hτ⟩ := FinitePieces.exists_equiv
    (C := fun e : {e : E // T.IsBoundaryEdge e} => T.edgeSet e)
    (D := fun e : {e : E' // T'.IsBoundaryEdge e} => T'.edgeSet e)
    (fun e => T.isConnected_edgeSet e.1) (fun e => T.isClosed_edgeSet e.1)
    (fun _ _ hne => T.edgeSet_disjoint fun h => hne (Subtype.ext h))
    (fun e => T'.isConnected_edgeSet e.1) (fun e => T'.isClosed_edgeSet e.1)
    (fun _ _ hne => T'.edgeSet_disjoint fun h => hne (Subtype.ext h))
    (T.topBoundary_eq_iUnion_edgeSet.symm.trans T'.topBoundary_eq_iUnion_edgeSet)
  exact ⟨(τ ⟨e, hb⟩).1, hτ ⟨e, hb⟩⟩

end GarsideBaxter.DonaldsonThomas
