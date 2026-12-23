/-
Invariance of the scalar state sum under lune moves.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedLocality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The lune move on complexes

Two tetrahedra with vertices `0 < 1 < 2 < 3`, the first positive and the second negative, share
the edge `13` and their two faces at it; the edges `02` are distinct and at most one of them is in
the link. The move removes the two tetrahedra with the edge `13` and identifies the edges `02` and
the remaining faces in pairs. The equality of the state sums is the orthonormality relation.

## Main results

* `SpineCalculus.TetComplex.Lune`: a lune move, from the larger to the smaller complex.
* `SpineCalculus.TetComplex.Lune.rankedSum_eq`: it keeps the state sum.
-/

open scoped Classical

namespace SpineCalculus

universe w₁ w v

namespace TetComplex

/-- The edges of the two tetrahedra: `13` is the one that disappears, the second `02` the one
that is identified with the first. -/
def luneEdge {E : Type} (rim : Fin 4 → Fin 4 → E) (j : Fin 2) (a b : Fin 4) :
    (E ⊕ Unit) ⊕ Unit :=
  if (a, b) = (1, 3) then .inr ()
  else if (j, a, b) = (1, 0, 2) then .inl (.inr ()) else .inl (.inl (rim a b))

/-- The faces of the two tetrahedra, opposite to their vertices: two shared ones and, for each
tetrahedron, two outer ones, those of the second identified with those of the first. -/
def luneFace {F : Type} (outer : Fin 2 → F) (j : Fin 2) : Fin 4 → (F ⊕ Fin 2) ⊕ Fin 2 :=
  ![.inr 0, .inl (if j = 0 then .inl (outer 0) else .inr 0), .inr 1,
    .inl (if j = 0 then .inl (outer 1) else .inr 1)]

/-- A lune move from the complex `K` to the smaller complex `K'`. -/
structure Lune (K K' : TetComplex) where
  /-- The vertices are kept. -/
  vertexMap : K.Vertex ≃ K'.Vertex
  /-- The edges: those after the move, the one that is identified and the one that disappears. -/
  edge : (K'.Edge ⊕ Unit) ⊕ Unit ≃ K.Edge
  /-- The faces: those after the move, two that are identified and two that disappear. -/
  face : (K'.Face ⊕ Fin 2) ⊕ Fin 2 ≃ K.Face
  /-- The tetrahedra: those after the move and the two that disappear. -/
  tet : K'.Tet ⊕ Fin 2 ≃ K.Tet
  /-- The listing of the four vertices in the two tetrahedra. -/
  order : Fin 2 → Equiv.Perm (Fin 4)
  /-- It is positive in the first and negative in the second. -/
  sign_order : ∀ j, Equiv.Perm.sign (order j) = if j = 0 then 1 else -1
  /-- The four vertices. -/
  point : Fin 4 → K.Vertex
  /-- The vertices of the two tetrahedra. -/
  vertex_old : ∀ j a, K.vertex (tet (.inr j)) (order j a) = point a
  /-- The names of the edges of the first tetrahedron. -/
  rim : Fin 4 → Fin 4 → K'.Edge
  /-- The edges of the two tetrahedra. -/
  edge_old : ∀ j a b, a < b →
    K.edge (tet (.inr j)) (order j a) (order j b) = edge (luneEdge rim j a b)
  /-- The names of the outer faces of the first tetrahedron. -/
  outer : Fin 2 → K'.Face
  /-- The faces of the two tetrahedra. -/
  face_old : ∀ j a, K.faceOf (tet (.inr j)) (order j a) = face (luneFace outer j a)
  /-- Kept tetrahedra keep their vertices. -/
  vertex_kept : ∀ t a, K'.vertex t a = vertexMap (K.vertex (tet (.inl t)) a)
  /-- Kept tetrahedra keep their edges up to the identification. -/
  edge_kept : ∀ t a b, a ≠ b → ∃ x, K.edge (tet (.inl t)) a b = edge (.inl x) ∧
    K'.edge t a b = Sum.elim id (fun _ => rim 0 2) x
  /-- Kept tetrahedra keep their faces up to the identification. -/
  face_kept : ∀ t a, ∃ x, K.faceOf (tet (.inl t)) a = face (.inl x) ∧
    K'.faceOf t a = Sum.elim id outer x
  /-- The other edges keep their place in the link or off it. -/
  link_kept : ∀ e, e ≠ rim 0 2 → (e ∈ K'.link ↔ edge (.inl (.inl e)) ∈ K.link)
  /-- The identified edge is in the link if one of the two was. -/
  link_merge : rim 0 2 ∈ K'.link ↔
    edge (.inl (.inl (rim 0 2))) ∈ K.link ∨ edge (.inl (.inr ())) ∈ K.link
  /-- Not both of them are in the link. -/
  link_once : ¬(edge (.inl (.inl (rim 0 2))) ∈ K.link ∧ edge (.inl (.inr ())) ∈ K.link)
  /-- The edge that disappears is not in the link. -/
  axis_notMem : edge (.inr ()) ∉ K.link

namespace Lune

variable {K K' : TetComplex} (m : K.Lune K')

/-- The ends of an edge of the two tetrahedra. -/
theorem ends_old (j : Fin 2) (a b : Fin 4) (h : a < b) :
    K.ends (m.edge (luneEdge m.rim j a b)) = s(m.point a, m.point b) := by
  rw [← m.edge_old j a b h, K.ends_edge _ _ _ ((m.order j).injective.ne h.ne), m.vertex_old,
    m.vertex_old]

/-- The edge after the move of an edge that remains. -/
def edgeMerge : K'.Edge ⊕ Unit → K'.Edge :=
  Sum.elim id fun _ => m.rim 0 2

/-- The face after the move of a face that remains. -/
def faceMerge : K'.Face ⊕ Fin 2 → K'.Face :=
  Sum.elim id m.outer

/-- An edge keeps its ends up to the identification. -/
theorem ends_kept (x : K'.Edge ⊕ Unit) :
    K'.ends (m.edgeMerge x) = (K.ends (m.edge (.inl x))).map m.vertexMap := by
  obtain ⟨t, a, b, hab, he⟩ := K'.exists_edge_eq (m.edgeMerge x)
  obtain ⟨y, hy, hy'⟩ := m.edge_kept t a b hab
  have hx : K.ends (m.edge (.inl x)) = K.ends (m.edge (.inl y)) := by
    have h0 := m.ends_old 0 0 2 (by decide)
    have h1 := m.ends_old 1 0 2 (by decide)
    simp only [luneEdge, Prod.mk.injEq, Fin.reduceEq, and_self, false_and, if_false,
      if_true] at h0 h1
    rw [he] at hy'
    rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩ <;>
      simp only [edgeMerge, Sum.elim_inl, Sum.elim_inr, id] at hy'
    · rw [hy']
    · rw [hy', h0, h1]
    · rw [← hy', h0, h1]
    · rfl
  rw [← he, K'.ends_edge t a b hab, hx, ← hy, K.ends_edge _ a b hab, Sym2.map_mk, m.vertex_kept,
    m.vertex_kept]

variable {G : Type w₁} [AddCommGroup G]

/-- The colouring of `K'` is that of `K`, with equal degrees on the identified edges. -/
def Restricts (Φ : K.Colouring G) (Φ' : K'.Colouring G) : Prop :=
  ∀ x, ∀ v ∈ K.ends (m.edge (.inl x)),
    Φ'.value (m.edgeMerge x) (m.vertexMap v) = Φ.value (m.edge (.inl x)) v

variable {X : Set G} {k : Type w} [Field k] {Λ : Type v} [DecidableEq Λ]
  {S : SymbolSystem G X k Λ} {Φ : K.Colouring G} {Φ' : K'.Colouring G}

/-- Admissibility passes to the smaller complex. -/
theorem isAdmissible_of_restricts (hΦ : m.Restricts Φ Φ') (h : Φ.IsAdmissible X) :
    Φ'.IsAdmissible X := fun e v hv => by
  have he : K'.ends e = (K.ends (m.edge (.inl (.inl e)))).map m.vertexMap := m.ends_kept (.inl e)
  rw [he] at hv
  obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.1 hv
  have := hΦ (.inl e) u hu
  simp only [edgeMerge, Sum.elim_inl, id] at this
  rw [this]
  exact h _ _ hu

/-- The degree of an edge of one of the two tetrahedra seen from its higher end. -/
def degree (Φ : K.Colouring G) (j : Fin 2) (a b : Fin 4) : G :=
  Φ.value (m.edge (luneEdge m.rim j a b)) (m.point b)

/-- Degrees add up along a triangle of the two tetrahedra. -/
theorem degree_add (Φ : K.Colouring G) (j : Fin 2) {a b c : Fin 4} (hab : a < b) (hbc : b < c) :
    m.degree Φ j a c = m.degree Φ j a b + m.degree Φ j b c := by
  have h := Φ.value_add (m.tet (.inr j)) (m.order j c) (m.order j b) (m.order j a)
    ((m.order j).injective.ne hbc.ne') ((m.order j).injective.ne hab.ne')
    ((m.order j).injective.ne (hab.trans hbc).ne')
  rw [m.vertex_old, m.vertex_old, K.edge_symm _ (m.order j a) (m.order j c),
    K.edge_symm _ (m.order j b) (m.order j c), K.edge_symm _ (m.order j a) (m.order j b),
    m.edge_old j a b hab, m.edge_old j b c hbc, m.edge_old j a c (hab.trans hbc)] at h
  rw [degree, degree, degree, h, add_comm]

/-- The labels `co` of the edges that remain, as a function on all edges before the move. It is no
state: the edge `13` that disappears has no label and repeats that of the second edge `02`. What
remains does not depend on it (`faceMult_kept`, `rankedSum_eq_of_strictMono`). -/
def keptLabels (co : K'.Edge ⊕ Unit → Λ) : K.Edge → Λ :=
  Sum.elim co (fun _ => co (.inr ())) ∘ m.edge.symm

/-- The degree of an edge of the two tetrahedra is generic. -/
theorem degree_notMem (hadm : Φ.IsAdmissible X) (j : Fin 2) (a b : Fin 4) (h : a < b) :
    m.degree Φ j a b ∉ X :=
  hadm _ _ (by rw [m.ends_old j a b h]; exact Sym2.mem_mk_right _ _)

/-- An edge of a face that remains is not the one that disappears. -/
theorem luneEdge_outer {E : Type} (rim : Fin 4 → Fin 4 → E) (j : Fin 2) {a : Fin 4}
    (ha : a = 1 ∨ a = 3) {q q' : Fin 3} (hq : q < q') :
    ∃ x, luneEdge rim j (a.succAbove q) (a.succAbove q') = .inl x := by
  have key : ∀ (a : Fin 4), a = 1 ∨ a = 3 → ∀ q q' : Fin 3, q < q' →
      (a.succAbove q, a.succAbove q') ≠ (1, 3) := by
    decide
  rw [luneEdge, if_neg (key a ha q q' hq)]
  split_ifs <;> exact ⟨_, rfl⟩

section Ranked

variable (rk' : K'.Vertex ↪ ℕ)

/-- The order of the vertices before the move. -/
abbrev rank : K.Vertex ↪ ℕ :=
  m.vertexMap.toEmbedding.trans rk'

/-- Kept tetrahedra keep the order of their vertices. -/
theorem rank_kept (t : K'.Tet) (a b : Fin 4)
    (h : m.rank rk' (K.vertex (m.tet (.inl t)) a) < m.rank rk' (K.vertex (m.tet (.inl t)) b)) :
    rk' (K'.vertex t ((1 : Equiv.Perm (Fin 4)) a)) <
      rk' (K'.vertex t ((1 : Equiv.Perm (Fin 4)) b)) := by
  simpa [m.vertex_kept] using h

/-- The edges that remain keep their labels. -/
theorem edgeLabels_kept (hΦ : m.Restricts Φ Φ') (x : K'.Edge ⊕ Unit) :
    K.edgeLabels (m.rank rk') S Φ (m.edge (.inl x)) =
      K'.edgeLabels rk' S Φ' (m.edgeMerge x) := by
  obtain ⟨⟨u, v⟩, huv⟩ : ∃ p : K.Vertex × K.Vertex, K.ends (m.edge (.inl x)) = s(p.1, p.2) :=
    Sym2.ind (fun u v => ⟨(u, v), rfl⟩) (K.ends _)
  wlog h : m.rank rk' u ≤ m.rank rk' v generalizing u v
  · exact this v u (huv.trans Sym2.eq_swap) (le_of_not_ge h)
  have h2 : K'.topEnd rk' (m.edgeMerge x) = m.vertexMap v :=
    K'.topEnd_eq rk' (u := m.vertexMap u) (by rw [m.ends_kept, huv, Sym2.map_mk]) h
  rw [edgeLabels, edgeLabels, K.topEnd_eq _ huv h, h2,
    hΦ x v (by rw [huv]; exact Sym2.mem_mk_right u v)]

variable {rk'} (hrk : StrictMono (rk' ∘ m.vertexMap ∘ m.point))

include hrk

/-- For an order that lists the four vertices increasingly the two tetrahedra have their given
listings. -/
theorem rankOrder_old (j : Fin 2) :
    K.rankOrder (m.rank rk') (m.tet (.inr j)) = m.order j :=
  K.rankOrder_eq _ fun a b hab => by
    simp only [Function.comp_apply, Function.Embedding.trans_apply, m.vertex_old]
    exact hrk hab

/-- The edge in two places of the listing by rank of one of the two tetrahedra. -/
theorem rankEdge_old (j : Fin 2) (a b : Fin 4) (h : a < b) :
    K.rankEdge (m.rank rk') (m.tet (.inr j)) a b = m.edge (luneEdge m.rim j a b) := by
  rw [rankEdge, m.rankOrder_old hrk, m.edge_old j a b h]

/-- The face opposite to a place of the listing by rank of one of the two tetrahedra. -/
theorem rankFace_old (j : Fin 2) (a : Fin 4) :
    K.rankFace (m.rank rk') (m.tet (.inr j)) a = m.face (luneFace m.outer j a) := by
  rw [rankFace, m.rankOrder_old hrk, m.face_old]

/-- The faces that remain have numbers of indices independent of the edge that disappears. -/
theorem faceMult_kept (co : K'.Edge ⊕ Unit → Λ) (ca : Unit → Λ) (y : K'.Face ⊕ Fin 2) :
    K.faceMult (m.rank rk') S (Sum.elim co ca ∘ m.edge.symm) (m.face (.inl y)) =
      K.faceMult (m.rank rk') S (m.keptLabels co) (m.face (.inl y)) := by
  obtain ⟨t', a, hta⟩ := K.exists_faceOf_eq (m.face (.inl y))
  obtain ⟨t | j, rfl⟩ := m.tet.surjective t'
  · rw [← hta]
    refine faceMult_congr (m.rank rk') (m.rank rk') S (π := 1) (fun _ _ h => h) a
      fun _ _ _ _ h => ?_
    obtain ⟨x, hx, -⟩ := m.edge_kept t _ _ h
    simp [keptLabels, hx]
  · obtain ⟨a, rfl⟩ := (m.order j).surjective a
    rw [m.face_old, m.face.apply_eq_iff_eq] at hta
    have ha : a = 1 ∨ a = 3 := by fin_cases a <;> simp [luneFace] at hta ⊢
    rw [← hta, ← m.rankFace_old hrk, faceMult_rankFace, faceMult_rankFace]
    have hlt := Fin.strictMono_succAbove a
    have h : ∀ q q' : Fin 3, q < q' →
        (Sum.elim co ca ∘ m.edge.symm)
          (K.rankEdge (m.rank rk') (m.tet (.inr j)) (a.succAbove q) (a.succAbove q')) =
          m.keptLabels co
            (K.rankEdge (m.rank rk') (m.tet (.inr j)) (a.succAbove q) (a.succAbove q')) := by
      intro q q' hq
      obtain ⟨x, hx⟩ := luneEdge_outer m.rim j ha hq
      simp [keptLabels, m.rankEdge_old hrk j _ _ (hlt hq), hx]
    rw [h 0 2 (by decide), h 0 1 (by decide), h 1 2 (by decide)]

/-- For labels of the smaller complex the identified faces have the same numbers of indices. -/
theorem faceMult_outer (c : K'.Edge → Λ) (i : Fin 2) :
    K.faceMult (m.rank rk') S (m.keptLabels (c ∘ m.edgeMerge)) (m.face (.inl (.inr i))) =
      K.faceMult (m.rank rk') S (m.keptLabels (c ∘ m.edgeMerge))
        (m.face (.inl (.inl (m.outer i)))) := by
  obtain ⟨a, ha, h0, h1⟩ : ∃ a : Fin 4, (a = 1 ∨ a = 3) ∧
      luneFace m.outer 0 a = .inl (.inl (m.outer i)) ∧ luneFace m.outer 1 a = .inl (.inr i) := by
    fin_cases i
    · exact ⟨1, .inl rfl, rfl, rfl⟩
    · exact ⟨3, .inr rfl, rfl, rfl⟩
  rw [← h0, ← h1, ← m.rankFace_old hrk, ← m.rankFace_old hrk, faceMult_rankFace, faceMult_rankFace]
  have key : ∀ j (q q' : Fin 3), q < q' → m.keptLabels (c ∘ m.edgeMerge)
      (K.rankEdge (m.rank rk') (m.tet (.inr j)) (a.succAbove q) (a.succAbove q')) =
        c (m.rim (a.succAbove q) (a.succAbove q')) := by
    intro j q q' hq
    have h13 : (a.succAbove q, a.succAbove q') ≠ ((1 : Fin 4), (3 : Fin 4)) := by
      rcases ha with rfl | rfl <;> revert hq <;> revert q q' <;> decide
    rw [m.rankEdge_old hrk j _ _ (Fin.strictMono_succAbove a hq)]
    simp only [keptLabels, luneEdge, if_neg h13, Function.comp_apply, Equiv.symm_apply_apply]
    split_ifs with h02
    · simp only [Prod.mk.injEq] at h02
      simp [edgeMerge, h02]
    · simp [edgeMerge]
  rw [key 0 0 2 (by decide), key 0 0 1 (by decide), key 0 1 2 (by decide), key 1 0 2 (by decide),
    key 1 0 1 (by decide), key 1 1 2 (by decide)]

/-- For labels of the smaller complex the faces that remain have their numbers of indices there. -/
theorem faceMult_merge (c : K'.Edge → Λ) (y : K'.Face ⊕ Fin 2) :
    K.faceMult (m.rank rk') S (m.keptLabels (c ∘ m.edgeMerge)) (m.face (.inl y)) =
      K'.faceMult rk' S c (m.faceMerge y) := by
  set st := m.keptLabels (c ∘ m.edgeMerge) with hst
  have hrep : ∀ y, K.faceMult (m.rank rk') S st (m.face (.inl y)) =
      K.faceMult (m.rank rk') S st (m.face (.inl (.inl (m.faceMerge y)))) := fun y => by
    rcases y with y | i
    · rfl
    · exact m.faceMult_outer hrk c i
  obtain ⟨t, a, hta⟩ := K'.exists_faceOf_eq (m.faceMerge y)
  obtain ⟨x, hx, hx'⟩ := m.face_kept t a
  have hxy : m.faceMerge y = m.faceMerge x := hta.symm.trans hx'
  rw [hrep y, hxy, ← hrep x, ← hx, show m.faceMerge x = K'.faceOf t a from hx'.symm]
  refine (faceMult_congr (m.rank rk') rk' S (π := 1) (m.rank_kept rk' t) a
    fun b b' _ _ h => ?_).symm
  obtain ⟨x, hx, hx'⟩ := m.edge_kept t b b' h
  simp [hst, keptLabels, edgeMerge, hx, hx']

omit hrk in
/-- For labels of the smaller complex a kept tetrahedron has its symbol there. -/
theorem tetSymbol_merge (c : K'.Edge → Λ) (r : K'.Face → ℕ) (t : K'.Tet) :
    K.tetSymbol (m.rank rk') S (m.keptLabels (c ∘ m.edgeMerge))
        (Sum.elim (r ∘ m.faceMerge) 0 ∘ m.face.symm) (m.tet (.inl t)) =
      K'.tetSymbol rk' S c r t := by
  refine (tetSymbol_congr (m.rank rk') rk' S (by simp) (m.rank_kept rk' t)
    (fun a b h => ?_) fun a => ?_).symm
  · obtain ⟨x, hx, hx'⟩ := m.edge_kept t a b h
    simp [keptLabels, edgeMerge, hx, hx']
  · obtain ⟨x, hx, hx'⟩ := m.face_kept t a
    simp [hx, hx', faceMerge]

/-- The labels of an edge of the two tetrahedra. -/
theorem edgeLabels_old (j : Fin 2) (a b : Fin 4) (h : a < b) :
    K.edgeLabels (m.rank rk') S Φ (m.edge (luneEdge m.rim j a b)) =
      S.label (m.degree Φ j a b) := by
  rw [edgeLabels, K.topEnd_eq _ (m.ends_old j a b h) (hrk h).le, degree]

/-- The sum over the edge and the faces that disappear is the orthonormality relation. -/
theorem sum_inner (hadm : Φ.IsAdmissible X) (co : K'.Edge ⊕ Unit → Λ)
    (hco : ∀ x, co x ∈ K.edgeLabels (m.rank rk') S Φ (m.edge (.inl x)))
    (ro : K'.Face ⊕ Fin 2 → ℕ)
    (hro : ∀ y, ro y < K.faceMult (m.rank rk') S (m.keptLabels co) (m.face (.inl y))) :
    (∑ n ∈ K.edgeLabels (m.rank rk') S Φ (m.edge (.inr ())),
      K.labelWeight S (m.edge (.inr ())) n *
        ∑ p ∈ Finset.range (K.faceMult (m.rank rk') S
            (Sum.elim co (fun _ => n) ∘ m.edge.symm) (m.face (.inr 0))),
          ∑ q ∈ Finset.range (K.faceMult (m.rank rk') S
              (Sum.elim co (fun _ => n) ∘ m.edge.symm) (m.face (.inr 1))),
            K.tetSymbol (m.rank rk') S (Sum.elim co (fun _ => n) ∘ m.edge.symm)
                (Sum.elim ro ![p, q] ∘ m.face.symm) (m.tet (.inr 0)) *
              K.tetSymbol (m.rank rk') S (Sum.elim co (fun _ => n) ∘ m.edge.symm)
                (Sum.elim ro ![p, q] ∘ m.face.symm) (m.tet (.inr 1))) =
      if co (.inl (m.rim 0 2)) = co (.inr ()) ∧ ro (.inl (m.outer 0)) = ro (.inr 0) ∧
          ro (.inl (m.outer 1)) = ro (.inr 1)
        then (S.dim (co (.inl (m.rim 0 2))))⁻¹ else 0 := by
  have hgen := m.degree_notMem hadm
  have d02 := m.degree_add Φ 0 (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  have d02' := m.degree_add Φ 1 (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  have d03 := m.degree_add Φ 0 (a := 0) (b := 2) (c := 3) (by decide) (by decide)
  have d13 := m.degree_add Φ 0 (a := 1) (b := 2) (c := 3) (by decide) (by decide)
  have same : ∀ a b, (a, b) ≠ ((0 : Fin 4), (2 : Fin 4)) → m.degree Φ 1 a b = m.degree Φ 0 a b :=
    fun a b h => by simp [degree, luneEdge, h]
  rw [same 0 1 (by decide), same 1 2 (by decide)] at d02'
  rw [d02] at d03
  set g₁ := m.degree Φ 0 0 1
  set g₂ := m.degree Φ 0 1 2
  set g₃ := m.degree Φ 0 2 3
  let cj := Sum.elim co fun _ : Unit => co (.inr ())
  have hin : ∀ j a b, a < b → (a, b) ≠ (1, 3) →
      cj (luneEdge m.rim j a b) ∈ S.label (m.degree Φ j a b) := by
    intro j a b h h13
    rw [← m.edgeLabels_old hrk (S := S) j a b h]
    obtain ⟨x, hx⟩ : ∃ x, luneEdge m.rim j a b = .inl x := by
      rw [luneEdge, if_neg h13]
      split_ifs <;> exact ⟨_, rfl⟩
    rw [hx]
    exact hco x
  have e01 := hin 0 0 1 (by decide) (by decide)
  have e12 := hin 0 1 2 (by decide) (by decide)
  have e23 := hin 0 2 3 (by decide) (by decide)
  have e02 := hin 0 0 2 (by decide) (by decide)
  have e02' := hin 1 0 2 (by decide) (by decide)
  have e03 := hin 0 0 3 (by decide) (by decide)
  rw [d02] at e02
  rw [d02'] at e02'
  rw [d03] at e03
  obtain ⟨a0, a1, a2, a3⟩ := succAbove_fin_four
  have hb : ∀ j a, a = 1 ∨ a = 3 → ∀ y, luneFace m.outer j a = .inl y →
      ro y < S.mult (cj (luneEdge m.rim j (a.succAbove 0) (a.succAbove 2)))
        (cj (luneEdge m.rim j (a.succAbove 0) (a.succAbove 1)))
        (cj (luneEdge m.rim j (a.succAbove 1) (a.succAbove 2))) := by
    intro j a ha y hy
    have h := hro y
    have hlt := Fin.strictMono_succAbove a
    rw [← hy, ← m.rankFace_old hrk, faceMult_rankFace,
      m.rankEdge_old hrk j _ _ (hlt (by decide : (0 : Fin 3) < 2)),
      m.rankEdge_old hrk j _ _ (hlt (by decide : (0 : Fin 3) < 1)),
      m.rankEdge_old hrk j _ _ (hlt (by decide : (1 : Fin 3) < 2))] at h
    simpa [keptLabels, cj] using h
  have h5 := S.orthonormality g₁ g₂ g₃ (hgen 0 0 1 (by decide)) (hgen 0 1 2 (by decide))
    (hgen 0 2 3 (by decide)) (d02 ▸ hgen 0 0 2 (by decide)) (d13 ▸ hgen 0 1 3 (by decide))
    (d03 ▸ hgen 0 0 3 (by decide)) _ e01 _ e12 _ e23 _ e02 _ e02' _ e03
    (ro (.inl (m.outer 0))) (by simpa [a1, luneEdge, cj] using hb 0 1 (.inl rfl) _ rfl)
    (ro (.inl (m.outer 1))) (by simpa [a3, luneEdge, cj] using hb 0 3 (.inr rfl) _ rfl)
    (ro (.inr 0)) (by simpa [a1, luneEdge, cj] using hb 1 1 (.inl rfl) _ rfl)
    (ro (.inr 1)) (by simpa [a3, luneEdge, cj] using hb 1 3 (.inr rfl) _ rfl)
  refine Eq.trans ?_ (h5.trans (by simp [luneEdge, cj]))
  rw [show m.edge (.inr ()) = m.edge (luneEdge m.rim 0 1 3) from rfl,
    m.edgeLabels_old hrk 0 1 3 (by decide), d13]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [labelWeight, show m.edge (luneEdge m.rim 0 1 3) ∉ K.link from m.axis_notMem, if_false]
  congr 1
  rw [show m.face (.inr 0) = m.face (luneFace m.outer 0 0) from rfl,
    show m.face (.inr 1) = m.face (luneFace m.outer 0 2) from rfl,
    ← m.rankFace_old hrk, ← m.rankFace_old hrk, faceMult_rankFace, faceMult_rankFace, a0, a2]
  simp only [tetSymbol, m.rankOrder_old hrk, m.sign_order, m.rankFace_old hrk]
  simp (disch := decide) [m.rankEdge_old hrk, cj, luneEdge, luneFace,
    show ((-1 : ℤˣ) = 1) = False by decide]

omit hrk in
/-- The weights of the two identified edges. -/
theorem labelWeight_merge (x : Λ) :
    K.labelWeight S (m.edge (.inl (.inl (m.rim 0 2)))) x *
        K.labelWeight S (m.edge (.inl (.inr ()))) x =
      K'.labelWeight S (m.rim 0 2) x * S.dim x := by
  have hl := m.link_merge
  have hn := m.link_once
  unfold labelWeight
  by_cases p : m.edge (.inl (.inl (m.rim 0 2))) ∈ K.link
  · have q : m.edge (.inl (.inr ())) ∉ K.link := fun q => hn ⟨p, q⟩
    simp [p, hl, q]
  · by_cases q : m.edge (.inl (.inr ())) ∈ K.link <;> simp [p, q, hl, mul_comm]

/-- The state sums agree for an order that lists the four vertices increasingly. -/
theorem rankedSum_eq_of_strictMono (hΦ : m.Restricts Φ Φ') (hadm : Φ.IsAdmissible X) :
    K.rankedSum (m.rank rk') S Φ = K'.rankedSum rk' S Φ' := by
  set rk := m.rank rk'
  rw [K.rankedSum_split rk S Φ m.edge m.face m.tet
      (fun co y => K.faceMult rk S (m.keptLabels co) (m.face (.inl y)))
      (fun co ro t => K.tetSymbol rk S (m.keptLabels co) (Sum.elim ro 0 ∘ m.face.symm)
        (m.tet (.inl t)))
      (m.faceMult_kept hrk) ?hW]
  case hW =>
    intro co ca ro ra t
    refine tetSymbol_congr rk rk S (π := 1) (by simp) (fun _ _ h => h) (fun a b h => ?_) fun a => ?_
    · obtain ⟨x, hx, -⟩ := m.edge_kept t a b h
      simp [keptLabels, hx]
    · obtain ⟨x, hx, -⟩ := m.face_kept t a
      simp [hx]
  simp only [sum_piFinset_unit, sum_piFinset_fin_two, Fintype.prod_unique, Fin.prod_univ_two,
    PUnit.default_eq_unit]
  trans ∑ co ∈ Fintype.piFinset fun x => K.edgeLabels rk S Φ (m.edge (.inl x)),
      ∑ ro ∈ Fintype.piFinset fun y =>
          Finset.range (K.faceMult rk S (m.keptLabels co) (m.face (.inl y))),
        ((∏ x, K.labelWeight S (m.edge (.inl x)) (co x)) *
          ∏ t, K.tetSymbol rk S (m.keptLabels co) (Sum.elim ro 0 ∘ m.face.symm) (m.tet (.inl t))) *
          if co (.inl (m.rim 0 2)) = co (.inr ()) ∧ ro (.inl (m.outer 0)) = ro (.inr 0) ∧
              ro (.inl (m.outer 1)) = ro (.inr 1)
            then (S.dim (co (.inl (m.rim 0 2))))⁻¹ else 0
  · refine Finset.sum_congr (by congr!) fun co hco => Finset.sum_congr (by congr!) fun ro hro => ?_
    simp only [Fintype.mem_piFinset, Finset.mem_range] at hco hro
    exact congrArg (HMul.hMul _) (m.sum_inner hrk hadm co hco ro hro)
  rw [sum_piFinset_sumEquiv (Equiv.refl (K'.Edge ⊕ Unit))]
  have hs : K'.rankedSum rk' S Φ' = ∑ c ∈ Fintype.piFinset (K'.edgeLabels rk' S Φ'),
      ∑ r ∈ Fintype.piFinset fun f => Finset.range (K'.faceMult rk' S c f),
        (∏ e, K'.labelWeight S e (c e)) * ∏ t, K'.tetSymbol rk' S c r t := by
    simp only [rankedSum, ← Finset.mul_sum]
    rfl
  rw [hs]
  refine Finset.sum_congr (congrArg _ (funext fun x => m.edgeLabels_kept rk' hΦ (.inl x)))
    fun c hc => ?_
  simp only [Fintype.mem_piFinset] at hc
  have hce : c (m.rim 0 2) ∈ K.edgeLabels rk S Φ (m.edge (.inl (.inr ()))) := by
    rw [m.edgeLabels_kept rk' hΦ (.inr ())]
    exact hc _
  rw [sum_piFinset_unit, Finset.sum_eq_single (c (m.rim 0 2))]
  rotate_left
  · intro z _ hz
    refine Finset.sum_eq_zero fun ro _ => ?_
    rw [if_neg (fun h => hz (by simpa using h.1.symm)), mul_zero]
  · exact fun h => absurd hce h
  have hcι : Sum.elim c (fun _ => c (m.rim 0 2)) ∘ (Equiv.refl (K'.Edge ⊕ Unit)).symm =
      c ∘ m.edgeMerge := funext <| Sum.rec (fun _ => rfl) fun _ => rfl
  simp only [hcι]
  rw [sum_piFinset_sumEquiv (Equiv.refl (K'.Face ⊕ Fin 2))]
  refine Finset.sum_congr
    (congrArg _ (funext fun y => congrArg _ (m.faceMult_merge hrk c (.inl y)))) fun r hr => ?_
  rw [sum_piFinset_fin_two, Finset.sum_eq_single (r (m.outer 0))]
  rotate_left
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [if_neg (fun h => hp (by simpa using h.2.1.symm)), mul_zero]
  · refine fun h => absurd ?_ h
    rw [Equiv.refl_apply, m.faceMult_merge hrk]
    simp only [Fintype.mem_piFinset] at hr
    exact hr _
  rw [Finset.sum_eq_single (r (m.outer 1))]
  rotate_left
  · intro q _ hq
    rw [if_neg (fun h => hq (by simpa using h.2.2.symm)), mul_zero]
  · refine fun h => absurd ?_ h
    rw [Equiv.refl_apply, m.faceMult_merge hrk]
    simp only [Fintype.mem_piFinset] at hr
    exact hr _
  have hrκ : Sum.elim r ![r (m.outer 0), r (m.outer 1)] ∘ (Equiv.refl (K'.Face ⊕ Fin 2)).symm =
      r ∘ m.faceMerge := by
    funext x
    rcases x with x | i
    · rfl
    · fin_cases i <;> rfl
  simp only [rk, hrκ, m.tetSymbol_merge, Fintype.prod_sum_type, Fintype.prod_unique]
  rw [if_pos ⟨by simp [edgeMerge], by simp [faceMerge], by simp [faceMerge]⟩]
  have hdim : S.dim (c (m.rim 0 2)) ≠ 0 := by
    have h := hce
    rw [show m.edge (.inl (.inr ())) = m.edge (luneEdge m.rim 1 0 2) from rfl,
      m.edgeLabels_old hrk 1 0 2 (by decide)] at h
    exact S.dim_ne_zero _ (m.degree_notMem hadm 1 0 2 (by decide)) _ h
  have hweight : ∀ x ∈ Finset.univ.erase (m.rim 0 2),
      K.labelWeight S (m.edge (.inl (.inl x))) (c x) = K'.labelWeight S x (c x) := by
    intro x hx
    rw [labelWeight, labelWeight, if_congr (m.link_kept x (Finset.ne_of_mem_erase hx)).symm rfl rfl]
  simp only [Function.comp_apply, edgeMerge, Sum.elim_inl, Sum.elim_inr, id, PUnit.default_eq_unit]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (m.rim 0 2)),
    ← Finset.mul_prod_erase _ (fun e => K'.labelWeight S e (c e)) (Finset.mem_univ (m.rim 0 2)),
    Finset.prod_congr rfl hweight]
  have h2 := m.labelWeight_merge (S := S) (c (m.rim 0 2))
  field_simp
  linear_combination (∏ e ∈ Finset.univ.erase (m.rim 0 2), K'.labelWeight S e (c e)) *
    (∏ t, K'.tetSymbol rk' S c r t) * h2

end Ranked

/-- **Invariance under lune moves.** When the state sums do not depend on the order of the
vertices, a lune move keeps them. -/
theorem rankedSum_eq (hS : S.IsRankFree) (hΦ : m.Restricts Φ Φ') (hadm : Φ.IsAdmissible X)
    (rk : K.Vertex ↪ ℕ) (rk' : K'.Vertex ↪ ℕ) :
    K.rankedSum rk S Φ = K'.rankedSum rk' S Φ' := by
  have hp : Function.Injective (m.vertexMap ∘ m.point) :=
    m.vertexMap.injective.comp fun a b h => (m.order 0).injective
      (K.vertex_injective (m.tet (.inr 0)) (by rw [m.vertex_old, m.vertex_old, h]))
  obtain ⟨rk₀, h₀⟩ := exists_rank_strictMono _ hp
  rw [hS K Φ hadm rk (m.rank rk₀),
    hS K' Φ' (m.isAdmissible_of_restricts hΦ hadm) rk' rk₀]
  exact m.rankedSum_eq_of_strictMono h₀ hΦ hadm

end Lune

end TetComplex

end SpineCalculus
