/-
Invariance of the scalar state sum under 2–3 moves.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedLocality
import Mathlib.Algebra.BigOperators.Fin

/-!
# The 2–3 move on complexes

The five vertices of the bipyramid are `0, 1, 2, 3, 4` with apexes `1` and `3`. Listed
increasingly, the tetrahedra `0234` and `0124` are exchanged for `0123`, `0134` and `1234` around
the new edge `13`, all five positive. For such an order of the vertices the equality of the state
sums is the five-term identity.

## Main results

* `SpineCalculus.TetComplex.TwoThree`: a 2–3 move.
* `SpineCalculus.TetComplex.TwoThree.rankedSum_eq`: it keeps the state sum.
-/

open scoped Classical

namespace SpineCalculus

universe w₁ w v

namespace TetComplex

/-- The vertices of the two tetrahedra `0234` and `0124`. -/
def oldPoint : Fin 2 → Fin 4 → Fin 5 :=
  ![![0, 2, 3, 4], ![0, 1, 2, 4]]

/-- The vertices of the three tetrahedra `0123`, `0134` and `1234`. -/
def newPoint : Fin 3 → Fin 4 → Fin 5 :=
  ![![0, 1, 2, 3], ![0, 1, 3, 4], ![1, 2, 3, 4]]

/-- The faces of the two tetrahedra, opposite to their vertices: six outer ones, named by an apex
and a vertex of the base, and the one they share. -/
def oldFace {F : Type} (o : Fin 2 → Fin 3 → F) : Fin 2 → Fin 4 → F ⊕ Unit :=
  ![![.inl (o 0 0), .inl (o 0 1), .inr (), .inl (o 0 2)],
    ![.inl (o 1 0), .inr (), .inl (o 1 1), .inl (o 1 2)]]

/-- The faces of the three tetrahedra, opposite to their vertices. -/
def newFace {F : Type} (o : Fin 2 → Fin 3 → F) : Fin 3 → Fin 4 → F ⊕ Fin 3 :=
  ![![.inr 1, .inl (o 0 2), .inr 0, .inl (o 1 2)],
    ![.inr 2, .inl (o 0 1), .inl (o 1 1), .inr 0],
    ![.inl (o 0 0), .inr 2, .inl (o 1 0), .inr 1]]

/-- The names of the faces of the two tetrahedra are images of the six abstract ones. -/
theorem oldFace_eq_map {F : Type} (o : Fin 2 → Fin 3 → F) (j : Fin 2) (a : Fin 4) :
    oldFace o j a = (oldFace Prod.mk j a).map (Function.uncurry o) id := by
  fin_cases j <;> fin_cases a <;> rfl

/-- The names of the faces of the three tetrahedra are images of the six abstract ones. -/
theorem newFace_eq_map {F : Type} (o : Fin 2 → Fin 3 → F) (j : Fin 3) (a : Fin 4) :
    newFace o j a = (newFace Prod.mk j a).map (Function.uncurry o) id := by
  fin_cases j <;> fin_cases a <;> rfl

/-- A 2–3 move from `K` to `K'`: two tetrahedra of `K` with a common face are exchanged for three
around a new edge, everything else is kept. -/
structure TwoThree (K K' : TetComplex) where
  /-- The vertices are kept. -/
  vertexMap : K.Vertex ↪ K'.Vertex
  /-- The edges are kept and one is added. -/
  edgeMap : K.Edge ⊕ Unit ≃ K'.Edge
  /-- The faces that are kept. -/
  OuterFace : Type
  /-- Finitely many faces are kept. -/
  [fintypeOuterFace : Fintype OuterFace]
  /-- The faces before the move. -/
  face : OuterFace ⊕ Unit ≃ K.Face
  /-- The faces after the move. -/
  face' : OuterFace ⊕ Fin 3 ≃ K'.Face
  /-- The tetrahedra that are kept. -/
  Kept : Type
  /-- Finitely many tetrahedra are kept. -/
  [fintypeKept : Fintype Kept]
  /-- The tetrahedra before the move. -/
  tet : Kept ⊕ Fin 2 ≃ K.Tet
  /-- The tetrahedra after the move. -/
  tet' : Kept ⊕ Fin 3 ≃ K'.Tet
  /-- Kept tetrahedra keep their vertices. -/
  vertex_kept : ∀ t a,
    K'.vertex (tet' (.inl t)) a = vertexMap (K.vertex (tet (.inl t)) a)
  /-- Kept tetrahedra keep their edges. -/
  edge_kept : ∀ t a b, a ≠ b →
    K'.edge (tet' (.inl t)) a b = edgeMap (.inl (K.edge (tet (.inl t)) a b))
  /-- Kept tetrahedra keep their faces, which are kept. -/
  face_kept : ∀ t a, ∃ y,
    K.faceOf (tet (.inl t)) a = face (.inl y) ∧ K'.faceOf (tet' (.inl t)) a = face' (.inl y)
  /-- The five vertices of the bipyramid. -/
  point : Fin 5 → K.Vertex
  /-- They are distinct. -/
  point_injective : Function.Injective point
  /-- The increasing listing of the two tetrahedra. -/
  order : Fin 2 → Equiv.Perm (Fin 4)
  /-- It is positive. -/
  sign_order : ∀ j, Equiv.Perm.sign (order j) = 1
  /-- The increasing listing of the three tetrahedra. -/
  order' : Fin 3 → Equiv.Perm (Fin 4)
  /-- It is positive. -/
  sign_order' : ∀ j, Equiv.Perm.sign (order' j) = 1
  /-- The vertices of the two tetrahedra. -/
  vertex_old : ∀ j a, K.vertex (tet (.inr j)) (order j a) = point (oldPoint j a)
  /-- The vertices of the three tetrahedra. -/
  vertex_new : ∀ j a,
    K'.vertex (tet' (.inr j)) (order' j a) = vertexMap (point (newPoint j a))
  /-- The ten edges of the bipyramid. -/
  span : Fin 5 → Fin 5 → K'.Edge
  /-- The edges of the two tetrahedra. -/
  edge_old : ∀ j a b, a < b →
    edgeMap (.inl (K.edge (tet (.inr j)) (order j a) (order j b))) =
      span (oldPoint j a) (oldPoint j b)
  /-- The edges of the three tetrahedra. -/
  edge_new : ∀ j a b, a < b →
    K'.edge (tet' (.inr j)) (order' j a) (order' j b) = span (newPoint j a) (newPoint j b)
  /-- The new edge joins the apexes. -/
  span_axis : span 1 3 = edgeMap (.inr ())
  /-- The names of the six outer faces. -/
  outer : Fin 2 → Fin 3 → OuterFace
  /-- The faces of the two tetrahedra. -/
  face_old : ∀ j a, K.faceOf (tet (.inr j)) (order j a) = face (oldFace outer j a)
  /-- The faces of the three tetrahedra. -/
  face_new : ∀ j a, K'.faceOf (tet' (.inr j)) (order' j a) = face' (newFace outer j a)
  /-- The edges of the link are kept. -/
  link_kept : ∀ e, edgeMap (.inl e) ∈ K'.link ↔ e ∈ K.link
  /-- The new edge is not in the link. -/
  axis_notMem : edgeMap (.inr ()) ∉ K'.link

namespace TwoThree

attribute [local instance] fintypeOuterFace fintypeKept

variable {K K' : TetComplex} (m : K.TwoThree K')

/-- Kept edges keep their ends. -/
theorem ends_edgeMap (e : K.Edge) :
    K'.ends (m.edgeMap (.inl e)) = (K.ends e).map m.vertexMap := by
  obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
  obtain ⟨t | j, rfl⟩ := m.tet.surjective t
  · rw [← m.edge_kept t a b hab, K'.ends_edge _ _ _ hab, K.ends_edge _ _ _ hab, m.vertex_kept,
      m.vertex_kept, Sym2.map_mk]
  · obtain ⟨a, rfl⟩ := (m.order j).surjective a
    obtain ⟨b, rfl⟩ := (m.order j).surjective b
    wlog h : a < b generalizing a b
    · have hne : a ≠ b := fun he => hab (by rw [he])
      rw [K.edge_symm, this b a (fun he => hab he.symm) (lt_of_le_of_ne (not_lt.1 h) hne.symm)]
    rw [K.ends_edge _ _ _ hab, m.vertex_old, m.vertex_old, Sym2.map_mk, m.edge_old j a b h]
    have key : ∀ j : Fin 2, ∀ a b : Fin 4, a < b → ∃ i : Fin 3, ∃ a' b' : Fin 4,
        a' < b' ∧ newPoint i a' = oldPoint j a ∧ newPoint i b' = oldPoint j b := by
      decide
    obtain ⟨i, a', b', h', ha, hb⟩ := key j a b h
    rw [← ha, ← hb, ← m.edge_new i a' b' h', K'.ends_edge _ _ _ ((m.order' i).injective.ne h'.ne),
      m.vertex_new, m.vertex_new]

/-- The ends of an edge of the bipyramid. -/
theorem ends_span (j : Fin 3) (a b : Fin 4) (h : a < b) :
    K'.ends (m.span (newPoint j a) (newPoint j b)) =
      s(m.vertexMap (m.point (newPoint j a)), m.vertexMap (m.point (newPoint j b))) := by
  rw [← m.edge_new j a b h, K'.ends_edge _ _ _ ((m.order' j).injective.ne h.ne), m.vertex_new,
    m.vertex_new]

variable {G : Type w₁} [AddCommGroup G]

/-- A colouring of `K'` extends one of `K`. -/
def Extends (Φ : K.Colouring G) (Φ' : K'.Colouring G) : Prop :=
  ∀ e, ∀ v ∈ K.ends e, Φ'.value (m.edgeMap (.inl e)) (m.vertexMap v) = Φ.value e v

/-- The degree of an edge of the bipyramid seen from its higher end. -/
def degree (Φ' : K'.Colouring G) (p q : Fin 5) : G :=
  Φ'.value (m.span p q) (m.vertexMap (m.point q))

/-- Degrees add up along a triangle of the three tetrahedra. -/
theorem degree_add (Φ' : K'.Colouring G) (j : Fin 3) {a b c : Fin 4} (hab : a < b) (hbc : b < c) :
    m.degree Φ' (newPoint j a) (newPoint j c) =
      m.degree Φ' (newPoint j a) (newPoint j b) + m.degree Φ' (newPoint j b) (newPoint j c) := by
  have h := Φ'.value_add (m.tet' (.inr j)) (m.order' j c) (m.order' j b) (m.order' j a)
    ((m.order' j).injective.ne hbc.ne') ((m.order' j).injective.ne hab.ne')
    ((m.order' j).injective.ne (hab.trans hbc).ne')
  rw [m.vertex_new, m.vertex_new, K'.edge_symm _ (m.order' j a) (m.order' j c),
    K'.edge_symm _ (m.order' j b) (m.order' j c), K'.edge_symm _ (m.order' j a) (m.order' j b),
    m.edge_new j a b hab, m.edge_new j b c hbc, m.edge_new j a c (hab.trans hbc)] at h
  rw [degree, degree, degree, h, add_comm]

variable {X : Set G} {k : Type w} [Field k] {Λ : Type v} [DecidableEq Λ]
  {S : SymbolSystem G X k Λ} {Φ : K.Colouring G} {Φ' : K'.Colouring G}

/-- Admissibility restricts. -/
theorem isAdmissible_of_extends (hΦ : m.Extends Φ Φ') (h : Φ'.IsAdmissible X) :
    Φ.IsAdmissible X := fun e v hv => by
  rw [← hΦ e v hv]
  exact h _ _ (by rw [m.ends_edgeMap]; exact Sym2.mem_map.2 ⟨v, hv, rfl⟩)

section Ranked

variable {rk' : K'.Vertex ↪ ℕ} (hrk : StrictMono (rk' ∘ m.vertexMap ∘ m.point))

include hrk

/-- For an order that lists the five vertices increasingly the two tetrahedra have their given
listings. -/
theorem rankOrder_old (j : Fin 2) :
    K.rankOrder (m.vertexMap.trans rk') (m.tet (.inr j)) = m.order j :=
  K.rankOrder_eq _ fun a b hab => by
    simp only [Function.comp_apply, Function.Embedding.trans_apply, m.vertex_old]
    refine hrk ?_
    revert hab
    revert a b
    revert j
    decide

/-- For an order that lists the five vertices increasingly the three tetrahedra have their given
listings. -/
theorem rankOrder_new (j : Fin 3) : K'.rankOrder rk' (m.tet' (.inr j)) = m.order' j :=
  K'.rankOrder_eq _ fun a b hab => by
    simp only [Function.comp_apply, m.vertex_new]
    refine hrk ?_
    revert hab
    revert a b
    revert j
    decide

/-- The labels of an edge of the bipyramid. -/
theorem edgeLabels_span (j : Fin 3) (a b : Fin 4) (h : a < b) :
    K'.edgeLabels rk' S Φ' (m.span (newPoint j a) (newPoint j b)) =
      S.label (m.degree Φ' (newPoint j a) (newPoint j b)) := by
  rw [edgeLabels, K'.topEnd_eq rk' (m.ends_span j a b h), degree]
  refine hrk.monotone ?_
  revert h
  revert a b
  revert j
  decide

/-- The state sums agree for an order that lists the five vertices increasingly. -/
theorem rankedSum_eq_of_strictMono (hΦ : m.Extends Φ Φ') (hadm : Φ'.IsAdmissible X) :
    K.rankedSum (m.vertexMap.trans rk') S Φ = K'.rankedSum rk' S Φ' := by
  set rk := m.vertexMap.trans rk' with hrk_def
  have hmono : ∀ t a b, rk (K.vertex (m.tet (.inl t)) a) < rk (K.vertex (m.tet (.inl t)) b) →
      rk' (K'.vertex (m.tet' (.inl t)) ((1 : Equiv.Perm (Fin 4)) a)) <
        rk' (K'.vertex (m.tet' (.inl t)) ((1 : Equiv.Perm (Fin 4)) b)) := fun t a b h => by
    simpa [m.vertex_kept, rk] using h
  -- labels of the kept edges
  have hlab : ∀ e, K'.edgeLabels rk' S Φ' (m.edgeMap (.inl e)) = K.edgeLabels rk S Φ e := by
    intro e
    obtain ⟨⟨u, v⟩, huv⟩ : ∃ p : K.Vertex × K.Vertex, K.ends e = s(p.1, p.2) :=
      (Sym2.ind (fun u v => ⟨(u, v), rfl⟩) (K.ends e))
    wlog h : rk u ≤ rk v generalizing u v
    · exact this v u (huv.trans Sym2.eq_swap) (le_of_not_ge h)
    have h1 := K.topEnd_eq rk huv h
    have h2 : K'.topEnd rk' (m.edgeMap (.inl e)) = m.vertexMap v :=
      K'.topEnd_eq rk' (by rw [m.ends_edgeMap, huv, Sym2.map_mk]) h
    rw [edgeLabels, edgeLabels, h1, h2, hΦ e v (by rw [huv]; exact Sym2.mem_mk_right u v)]
  -- edges of the bipyramid, by rank
  have hold : ∀ j a b, a < b →
      m.edgeMap (.inl (K.rankEdge rk (m.tet (.inr j)) a b)) =
        m.span (oldPoint j a) (oldPoint j b) :=
    fun j a b h => by rw [rankEdge, m.rankOrder_old hrk, m.edge_old j a b h]
  have hnew : ∀ j a b, a < b →
      K'.rankEdge rk' (m.tet' (.inr j)) a b = m.span (newPoint j a) (newPoint j b) :=
    fun j a b h => by rw [rankEdge, m.rankOrder_new hrk, m.edge_new j a b h]
  have fold : ∀ j a, K.rankFace rk (m.tet (.inr j)) a = m.face (oldFace m.outer j a) :=
    fun j a => by rw [rankFace, m.rankOrder_old hrk, m.face_old]
  have fnew : ∀ j a, K'.rankFace rk' (m.tet' (.inr j)) a = m.face' (newFace m.outer j a) :=
    fun j a => by rw [rankFace, m.rankOrder_new hrk, m.face_new]
  -- the names of the edges before the move
  let old : (K.Edge → Λ) → (Unit → Λ) → Fin 5 → Fin 5 → Λ := fun co ca p q =>
    (Sum.elim co ca ∘ m.edgeMap.symm) (m.span p q)
  have cold : ∀ co ca j a b, a < b →
      co (K.rankEdge rk (m.tet (.inr j)) a b) = old co ca (oldPoint j a) (oldPoint j b) :=
    fun co ca j a b h => by simp [old, ← hold j a b h]
  have cnew : ∀ co ca j a b, a < b →
      (Sum.elim co ca ∘ m.edgeMap.symm) (K'.rankEdge rk' (m.tet' (.inr j)) a b) =
        old co ca (newPoint j a) (newPoint j b) :=
    fun co ca j a b h => by simp [old, hnew j a b h]
  -- the six outer faces
  have hface : ∀ co ca j q,
      K'.faceMult rk' S (Sum.elim co ca ∘ m.edgeMap.symm) (m.face' (.inl (m.outer j q))) =
        K.faceMult rk S co (m.face (.inl (m.outer j q))) := by
    intro co ca j q
    have key : ∀ (j : Fin 2) (q : Fin 3), ∃ a : Fin 4, ∃ i : Fin 3, ∃ b : Fin 4,
        oldFace Prod.mk j a = .inl (j, q) ∧ newFace Prod.mk i b = .inl (j, q) ∧
          ∀ x, oldPoint j (a.succAbove x) = newPoint i (b.succAbove x) := by
      decide
    obtain ⟨a, i, b, ha, hb, hp⟩ := key j q
    have ha' : oldFace m.outer j a = .inl (m.outer j q) := by rw [oldFace_eq_map, ha]; rfl
    have hb' : newFace m.outer i b = .inl (m.outer j q) := by rw [newFace_eq_map, hb]; rfl
    have hlt := Fin.strictMono_succAbove a
    have hlt' := Fin.strictMono_succAbove b
    rw [← ha', ← hb', ← fold, ← fnew, faceMult_rankFace, faceMult_rankFace]
    simp only [cold co ca j _ _ (hlt (by decide : (0 : Fin 3) < 2)),
      cold co ca j _ _ (hlt (by decide : (0 : Fin 3) < 1)),
      cold co ca j _ _ (hlt (by decide : (1 : Fin 3) < 2)),
      cnew co ca i _ _ (hlt' (by decide : (0 : Fin 3) < 2)),
      cnew co ca i _ _ (hlt' (by decide : (0 : Fin 3) < 1)),
      cnew co ca i _ _ (hlt' (by decide : (1 : Fin 3) < 2)), hp]
  have hkept : ∀ (co : K.Edge → Λ) (ca : Unit → Λ) t a b, a ≠ b →
      (Sum.elim co ca ∘ m.edgeMap.symm)
          (K'.edge (m.tet' (.inl t)) ((1 : Equiv.Perm (Fin 4)) a) ((1 : Equiv.Perm (Fin 4)) b)) =
        co (K.edge (m.tet (.inl t)) a b) := fun co ca t a b h => by
    simp [m.edge_kept t a b h]
  rw [K.rankedSum_split rk S Φ (Equiv.sumEmpty K.Edge (Fin 0)) m.face m.tet
      (fun co y => K.faceMult rk S co (m.face (.inl y)))
      (fun co ro t => K.tetSymbol rk S co (Sum.elim ro 0 ∘ m.face.symm) (m.tet (.inl t)))
      (fun co ca y => rfl) ?hW,
    K'.rankedSum_split rk' S Φ' m.edgeMap m.face' m.tet'
      (fun co y => K.faceMult rk S co (m.face (.inl y)))
      (fun co ro t => K.tetSymbol rk S co (Sum.elim ro 0 ∘ m.face.symm) (m.tet (.inl t)))
      ?hM' ?hW']
  case hW =>
    intro co ca ro ra t
    refine tetSymbol_congr rk rk S (π := 1) (by simp) (fun _ _ h => h) (fun a b _ => rfl)
      fun a => ?_
    obtain ⟨y, hy, -⟩ := m.face_kept t a
    simp [hy]
  case hW' =>
    intro co ca ro ra t
    refine tetSymbol_congr rk rk' S (by simp) (hmono t) (hkept co ca t) fun a => ?_
    obtain ⟨y, hy, hy'⟩ := m.face_kept t a
    simp [hy, hy']
  case hM' =>
    intro co ca y
    obtain ⟨⟨t', a⟩, hta⟩ : ∃ x : K.Tet × Fin 4, K.side (m.face (.inl y), false) = x := ⟨_, rfl⟩
    have hf : K.faceOf t' a = m.face (.inl y) := by simp [faceOf, ← hta]
    obtain ⟨t | j, rfl⟩ := m.tet.surjective t'
    · obtain ⟨y', hy, hy'⟩ := m.face_kept t a
      obtain rfl : y' = y := by simpa [hf, eq_comm] using hy
      rw [← hy', ← hy, ← sideMult_eq_faceMult, ← sideMult_eq_faceMult]
      exact sideMult_congr rk rk' S (π := 1) (hmono t) a fun _ _ _ _ h => hkept co ca t _ _ h
    · obtain ⟨a, rfl⟩ := (m.order j).surjective a
      rw [m.face_old, m.face.apply_eq_iff_eq] at hf
      rw [oldFace_eq_map] at hf
      rcases hj : oldFace Prod.mk j a with ⟨i, q⟩ | u
      · simp only [hj, Sum.map_inl, Sum.inl.injEq] at hf
        rw [← hf]
        exact hface co ca i q
      · simp [hj] at hf
  refine Finset.sum_congr (by simp [hlab]) fun co hco => ?_
  refine Finset.sum_congr rfl fun ro hro => ?_
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ K.link <;> simp [labelWeight, m.link_kept, he]
  simp only [Fintype.piFinset_of_isEmpty, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    sum_piFinset_unit, Fintype.prod_unique, Fin.prod_univ_two,
    Fin.prod_univ_three, sum_piFinset_fin_three]
  have hcore : ∀ ca : Fin 0 → Λ,
      Sum.elim co ca ∘ (Equiv.sumEmpty K.Edge (Fin 0)).symm = co := fun _ => rfl
  simp only [hcore]
  -- memberships
  have hco' : ∀ e, co e ∈ K.edgeLabels rk S Φ e := fun e => hlab e ▸ Fintype.mem_piFinset.1 hco e
  have hro' : ∀ y, ro y < K.faceMult rk S co (m.face (.inl y)) := fun y => by
    simpa using Fintype.mem_piFinset.1 hro y
  have hmem : ∀ (ca : Unit → Λ) j a b (i : Fin 3) (a' b' : Fin 4), a < b → a' < b' →
      newPoint i a' = oldPoint j a → newPoint i b' = oldPoint j b →
        old co ca (oldPoint j a) (oldPoint j b) ∈
          S.label (m.degree Φ' (oldPoint j a) (oldPoint j b)) := by
    intro ca j a b i a' b' h h' ha hb
    rw [← cold co ca j a b h, ← ha, ← hb, ← m.edgeLabels_span hrk i a' b' h', ha, hb,
      ← hold j a b h, hlab]
    exact hco' _
  have haxis : K'.edgeLabels rk' S Φ' (m.edgeMap (.inr ())) = S.label (m.degree Φ' 1 3) := by
    rw [← m.span_axis]
    exact m.edgeLabels_span hrk 0 1 3 (by decide)
  have hgen : ∀ (i : Fin 3) (a b : Fin 4), a < b →
      m.degree Φ' (newPoint i a) (newPoint i b) ∉ X := fun i a b h => by
    refine hadm _ _ ?_
    rw [m.ends_span i a b h]
    exact Sym2.mem_mk_right _ _
  have d02 := m.degree_add Φ' 0 (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  have d03 := m.degree_add Φ' 0 (a := 0) (b := 2) (c := 3) (by decide) (by decide)
  have d04 := m.degree_add Φ' 1 (a := 0) (b := 2) (c := 3) (by decide) (by decide)
  have d13 := m.degree_add Φ' 2 (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  have d14 := m.degree_add Φ' 2 (a := 0) (b := 2) (c := 3) (by decide) (by decide)
  have d24 := m.degree_add Φ' 2 (a := 1) (b := 2) (c := 3) (by decide) (by decide)
  simp only [newPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at d02 d03 d04 d13 d14 d24
  set g₁ := m.degree Φ' 0 1
  set g₂ := m.degree Φ' 1 2
  set g₃ := m.degree Φ' 2 3
  set g₄ := m.degree Φ' 3 4
  rw [d02] at d03
  rw [d03] at d04
  rw [d13] at d14
  let ca₀ : Unit → Λ := fun _ => co (K.rankEdge rk (m.tet (.inr 0)) 0 1)
  have e02 := hmem ca₀ 0 0 1 0 0 2 (by decide) (by decide) rfl rfl
  have e03 := hmem ca₀ 0 0 2 0 0 3 (by decide) (by decide) rfl rfl
  have e04 := hmem ca₀ 0 0 3 1 0 3 (by decide) (by decide) rfl rfl
  have e23 := hmem ca₀ 0 1 2 0 2 3 (by decide) (by decide) rfl rfl
  have e24 := hmem ca₀ 0 1 3 2 1 3 (by decide) (by decide) rfl rfl
  have e34 := hmem ca₀ 0 2 3 1 2 3 (by decide) (by decide) rfl rfl
  have e01 := hmem ca₀ 1 0 1 0 0 1 (by decide) (by decide) rfl rfl
  have e12 := hmem ca₀ 1 1 2 0 1 2 (by decide) (by decide) rfl rfl
  have e14 := hmem ca₀ 1 1 3 1 1 3 (by decide) (by decide) rfl rfl
  have hk : ∀ (ca : Unit → Λ) p q, m.span p q ≠ m.edgeMap (.inr ()) →
      old co ca p q = old co ca₀ p q := by
    intro ca p q hpq
    obtain ⟨e | _, he⟩ := m.edgeMap.surjective (m.span p q)
    · simp [old, ← he]
    · exact absurd he.symm hpq
  have hne : ∀ j a b, a < b → m.span (oldPoint j a) (oldPoint j b) ≠ m.edgeMap (.inr ()) :=
    fun j a b h he => by simpa using (hold j a b h).trans he
  simp only [oldPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at e02 e03 e04 e23 e24 e34 e01 e12 e14
  rw [d02] at e02
  rw [d03] at e03
  rw [d04] at e04
  rw [d14] at e14
  rw [d24] at e24
  have b1 := hro' (m.outer 0 0)
  have b2 := hro' (m.outer 0 1)
  have b3 := hro' (m.outer 0 2)
  have b4 := hro' (m.outer 1 0)
  have b5 := hro' (m.outer 1 1)
  have b6 := hro' (m.outer 1 2)
  rw [show m.face (.inl (m.outer 0 0)) = m.face (oldFace m.outer 0 0) from rfl] at b1
  rw [show m.face (.inl (m.outer 0 1)) = m.face (oldFace m.outer 0 1) from rfl] at b2
  rw [show m.face (.inl (m.outer 0 2)) = m.face (oldFace m.outer 0 3) from rfl] at b3
  rw [show m.face (.inl (m.outer 1 0)) = m.face (oldFace m.outer 1 0) from rfl] at b4
  rw [show m.face (.inl (m.outer 1 1)) = m.face (oldFace m.outer 1 2) from rfl] at b5
  rw [show m.face (.inl (m.outer 1 2)) = m.face (oldFace m.outer 1 3) from rfl] at b6
  obtain ⟨a0, a1, a2, a3⟩ := succAbove_fin_four
  simp only [← fold, faceMult_rankFace, a0, a1, a2, a3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at b1 b2 b3 b4 b5 b6
  simp (disch := decide) only [cold co ca₀] at b1 b2 b3 b4 b5 b6
  simp only [oldPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at b1 b2 b3 b4 b5 b6
  have h5 := S.five_term g₁ g₂ g₃ g₄ (hgen 0 0 1 (by decide)) (hgen 0 1 2 (by decide))
    (hgen 0 2 3 (by decide)) (hgen 1 2 3 (by decide)) (d02 ▸ hgen 0 0 2 (by decide))
    (d13 ▸ hgen 0 1 3 (by decide)) (d24 ▸ hgen 2 1 3 (by decide))
    (d03 ▸ hgen 0 0 3 (by decide)) (d14 ▸ hgen 1 1 3 (by decide))
    (d04 ▸ hgen 1 0 3 (by decide)) _ e01 _ e12 _ e23 _ e34 _ e02 _ e03 _ e04 _ e24 _ e14
    (ro (m.outer 0 1)) b2 (ro (m.outer 0 2)) b3 (ro (m.outer 1 2)) b6 (ro (m.outer 0 0)) b1
    (ro (m.outer 1 0)) b4 (ro (m.outer 1 1)) b5
  have hT : ∀ r j, K.tetSymbol rk S co r (m.tet (.inr j)) = S.sixJ true
      (old co ca₀ (oldPoint j 0) (oldPoint j 1)) (old co ca₀ (oldPoint j 1) (oldPoint j 2))
      (old co ca₀ (oldPoint j 0) (oldPoint j 2)) (old co ca₀ (oldPoint j 2) (oldPoint j 3))
      (old co ca₀ (oldPoint j 0) (oldPoint j 3)) (old co ca₀ (oldPoint j 1) (oldPoint j 3))
      (r (m.face (oldFace m.outer j 1))) (r (m.face (oldFace m.outer j 3)))
      (r (m.face (oldFace m.outer j 0))) (r (m.face (oldFace m.outer j 2))) := by
    intro r j
    simp (disch := decide) only [tetSymbol, fold, cold co ca₀]
    simp [rk, m.rankOrder_old hrk, m.sign_order]
  have hT' : ∀ c r j, K'.tetSymbol rk' S (Sum.elim co c ∘ m.edgeMap.symm) r (m.tet' (.inr j)) =
      S.sixJ true
      (old co c (newPoint j 0) (newPoint j 1)) (old co c (newPoint j 1) (newPoint j 2))
      (old co c (newPoint j 0) (newPoint j 2)) (old co c (newPoint j 2) (newPoint j 3))
      (old co c (newPoint j 0) (newPoint j 3)) (old co c (newPoint j 1) (newPoint j 3))
      (r (m.face' (newFace m.outer j 1))) (r (m.face' (newFace m.outer j 3)))
      (r (m.face' (newFace m.outer j 0))) (r (m.face' (newFace m.outer j 2))) := by
    intro c r j
    simp (disch := decide) only [tetSymbol, fnew, cnew co c]
    simp [m.rankOrder_new hrk, m.sign_order']
  have hax : ∀ c : Unit → Λ, old co c 1 3 = c () := fun c => by simp [old, m.span_axis]
  have hin : K.faceMult rk S co (m.face (.inr ())) =
      S.mult (old co ca₀ 0 4) (old co ca₀ 0 2) (old co ca₀ 2 4) := by
    rw [show m.face (.inr ()) = m.face (oldFace m.outer 0 2) from rfl, ← fold, faceMult_rankFace]
    simp (disch := decide) only [cold co ca₀, a2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rfl
  have hin' : ∀ (c : Unit → Λ) i a,
      K'.faceMult rk' S (Sum.elim co c ∘ m.edgeMap.symm) (m.face' (newFace m.outer i a)) =
        S.mult (old co c (newPoint i (a.succAbove 0)) (newPoint i (a.succAbove 2)))
          (old co c (newPoint i (a.succAbove 0)) (newPoint i (a.succAbove 1)))
          (old co c (newPoint i (a.succAbove 1)) (newPoint i (a.succAbove 2))) := fun c i a => by
    have hlt := Fin.strictMono_succAbove a
    rw [← fnew, faceMult_rankFace, cnew co c i _ _ (hlt (by decide : (0 : Fin 3) < 2)),
      cnew co c i _ _ (hlt (by decide : (0 : Fin 3) < 1)),
      cnew co c i _ _ (hlt (by decide : (1 : Fin 3) < 2))]
  rw [Fintype.sum_unique, hin, haxis, d13]
  refine (Eq.trans ?_ (h5.trans ?_))
  · simp only [hT, oldPoint, oldFace, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun x _ => ?_
  have k01 := hk (fun _ => x) _ _ (hne 1 0 1 (by decide))
  have k12 := hk (fun _ => x) _ _ (hne 1 1 2 (by decide))
  have k02 := hk (fun _ => x) _ _ (hne 1 0 2 (by decide))
  have k14 := hk (fun _ => x) _ _ (hne 1 1 3 (by decide))
  have k23 := hk (fun _ => x) _ _ (hne 0 1 2 (by decide))
  have k03 := hk (fun _ => x) _ _ (hne 0 0 2 (by decide))
  have k04 := hk (fun _ => x) _ _ (hne 0 0 3 (by decide))
  have k24 := hk (fun _ => x) _ _ (hne 0 1 3 (by decide))
  have k34 := hk (fun _ => x) _ _ (hne 0 2 3 (by decide))
  simp only [oldPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at k01 k12 k02 k14 k23 k03 k04 k24 k34
  rw [show m.face' (.inr 0) = m.face' (newFace m.outer 0 2) from rfl,
    show m.face' (.inr 1) = m.face' (newFace m.outer 0 0) from rfl,
    show m.face' (.inr 2) = m.face' (newFace m.outer 2 1) from rfl, hin', hin', hin', a0, a1, a2]
  simp only [labelWeight, if_neg m.axis_notMem, hT', newPoint, newFace, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, hax, k01, k12, k02, k14, k23, k03, k04, k24, k34]
  exact congrArg _ Finset.sum_comm

end Ranked

/-- **Invariance under 2–3 moves.** When the state sums do not depend on the order of the
vertices, a 2–3 move keeps them. -/
theorem rankedSum_eq (hS : S.IsRankFree) (hΦ : m.Extends Φ Φ') (hadm : Φ'.IsAdmissible X)
    (rk : K.Vertex ↪ ℕ) (rk' : K'.Vertex ↪ ℕ) :
    K.rankedSum rk S Φ = K'.rankedSum rk' S Φ' := by
  obtain ⟨rk₀, h₀⟩ :=
    exists_rank_strictMono (m.vertexMap ∘ m.point) (m.vertexMap.injective.comp m.point_injective)
  rw [hS K Φ (m.isAdmissible_of_extends hΦ hadm) rk (m.vertexMap.trans rk₀),
    hS K' Φ' hadm rk' rk₀]
  exact m.rankedSum_eq_of_strictMono h₀ hΦ hadm

end TwoThree

end TetComplex

end SpineCalculus
