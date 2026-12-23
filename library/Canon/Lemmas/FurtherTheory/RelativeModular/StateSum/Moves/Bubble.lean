/-
Invariance of the scalar state sum under bubble moves.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedLocality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The bubble move on complexes

A bubble move blows a face `012` with the edge `02` in the link up to two tetrahedra `0123` of
opposite signs around a new vertex `3`; the link runs along `03` and `32` afterwards. The
equality of the state sums is the orthonormality relation and the fusion law of the weights.

## Main results

* `SpineCalculus.TetComplex.Bubble`: a bubble move, from the larger to the smaller complex.
* `SpineCalculus.TetComplex.Bubble.rankedSum_eq`: it keeps the state sum.
-/

open scoped Classical

namespace SpineCalculus

universe w₁ w v

namespace TetComplex

/-- The edges of the two tetrahedra: those of the face `012` and the three to the vertex `3`. -/
def bubbleEdge {E : Type} (rim : Fin 4 → Fin 4 → E) (a b : Fin 4) : E ⊕ Fin 3 :=
  if b = 3 then .inr (if a = 0 then 0 else if a = 1 then 1 else 2) else .inl (rim a b)

/-- The faces of the two tetrahedra, opposite to their vertices: the two copies of the face `012`
and three shared ones. -/
def bubbleFace {F : Type} (base : F) (j : Fin 2) : Fin 4 → (F ⊕ Unit) ⊕ Fin 3 :=
  ![.inr 0, .inr 1, .inr 2, .inl (if j = 0 then .inl base else .inr ())]

/-- A bubble move, read from the larger complex `K` to the smaller complex `K'`. -/
structure Bubble (K K' : TetComplex) where
  /-- The vertices of `K'` are vertices of `K`. -/
  vertexMap : K'.Vertex ↪ K.Vertex
  /-- The edges: those of `K'` and three at the new vertex. -/
  edge : K'.Edge ⊕ Fin 3 ≃ K.Edge
  /-- The faces: those of `K'`, the second copy of the face blown up and three new ones. -/
  face : (K'.Face ⊕ Unit) ⊕ Fin 3 ≃ K.Face
  /-- The tetrahedra: those of `K'` and two new ones. -/
  tet : K'.Tet ⊕ Fin 2 ≃ K.Tet
  /-- The listing of the four vertices in the two tetrahedra. -/
  order : Fin 2 → Equiv.Perm (Fin 4)
  /-- It is positive in the first and negative in the second. -/
  sign_order : ∀ j, Equiv.Perm.sign (order j) = if j = 0 then 1 else -1
  /-- The four vertices. -/
  point : Fin 4 → K.Vertex
  /-- The vertices of the two tetrahedra. -/
  vertex_new : ∀ j a, K.vertex (tet (.inr j)) (order j a) = point a
  /-- The names of the edges of the face blown up. -/
  rim : Fin 4 → Fin 4 → K'.Edge
  /-- The edges of the two tetrahedra. -/
  edge_new : ∀ j a b, a < b →
    K.edge (tet (.inr j)) (order j a) (order j b) = edge (bubbleEdge rim a b)
  /-- The face blown up. -/
  base : K'.Face
  /-- The faces of the two tetrahedra. -/
  face_new : ∀ j a, K.faceOf (tet (.inr j)) (order j a) = face (bubbleFace base j a)
  /-- Kept tetrahedra keep their vertices. -/
  vertex_kept : ∀ t a, K.vertex (tet (.inl t)) a = vertexMap (K'.vertex t a)
  /-- Kept tetrahedra keep their edges. -/
  edge_kept : ∀ t a b, a ≠ b → K.edge (tet (.inl t)) a b = edge (.inl (K'.edge t a b))
  /-- Kept tetrahedra keep their faces up to the doubling. -/
  face_kept : ∀ t a, ∃ x, K.faceOf (tet (.inl t)) a = face (.inl x) ∧
    K'.faceOf t a = Sum.elim id (fun _ => base) x
  /-- The other edges keep their place in the link or off it. -/
  link_kept : ∀ e, e ≠ rim 0 2 → (edge (.inl e) ∈ K.link ↔ e ∈ K'.link)
  /-- The edge `02` is in the link before the move. -/
  rim_mem : rim 0 2 ∈ K'.link
  /-- It leaves the link. -/
  rim_notMem : edge (.inl (rim 0 2)) ∉ K.link
  /-- The link runs along the first and the last new edge. -/
  link_new : ∀ i, edge (.inr i) ∈ K.link ↔ i ≠ 1

namespace Bubble

variable {K K' : TetComplex} (m : K.Bubble K')

/-- The ends of an edge of the two tetrahedra. -/
theorem ends_new (a b : Fin 4) (h : a < b) :
    K.ends (m.edge (bubbleEdge m.rim a b)) = s(m.point a, m.point b) := by
  rw [← m.edge_new 0 a b h, K.ends_edge _ _ _ ((m.order 0).injective.ne h.ne), m.vertex_new,
    m.vertex_new]

/-- An edge of `K'` keeps its ends. -/
theorem ends_kept (e : K'.Edge) : K.ends (m.edge (.inl e)) = (K'.ends e).map m.vertexMap := by
  obtain ⟨t, a, b, hab, rfl⟩ := K'.exists_edge_eq e
  rw [← m.edge_kept t a b hab, K.ends_edge _ a b hab, m.vertex_kept, m.vertex_kept,
    K'.ends_edge t a b hab, Sym2.map_mk]

variable {G : Type w₁} [AddCommGroup G]

/-- A colouring of `K` extends one of `K'`. -/
def Extends (Φ : K.Colouring G) (Φ' : K'.Colouring G) : Prop :=
  ∀ e, ∀ v ∈ K'.ends e, Φ.value (m.edge (.inl e)) (m.vertexMap v) = Φ'.value e v

variable {X : Set G} {k : Type w} [Field k] {Λ : Type v} [DecidableEq Λ]
  {S : SymbolSystem G X k Λ} {Φ : K.Colouring G} {Φ' : K'.Colouring G}

/-- Admissibility restricts. -/
theorem isAdmissible_of_extends (hΦ : m.Extends Φ Φ') (h : Φ.IsAdmissible X) :
    Φ'.IsAdmissible X := fun e v hv => by
  rw [← hΦ e v hv]
  exact h _ _ (by rw [m.ends_kept]; exact Sym2.mem_map.2 ⟨v, hv, rfl⟩)

/-- The degree of an edge of the two tetrahedra seen from its higher end. -/
def degree (Φ : K.Colouring G) (a b : Fin 4) : G :=
  Φ.value (m.edge (bubbleEdge m.rim a b)) (m.point b)

/-- Degrees add up along a triangle of the two tetrahedra. -/
theorem degree_add (Φ : K.Colouring G) {a b c : Fin 4} (hab : a < b) (hbc : b < c) :
    m.degree Φ a c = m.degree Φ a b + m.degree Φ b c := by
  have h := Φ.value_add (m.tet (.inr 0)) (m.order 0 c) (m.order 0 b) (m.order 0 a)
    ((m.order 0).injective.ne hbc.ne') ((m.order 0).injective.ne hab.ne')
    ((m.order 0).injective.ne (hab.trans hbc).ne')
  rw [m.vertex_new, m.vertex_new, K.edge_symm _ (m.order 0 a) (m.order 0 c),
    K.edge_symm _ (m.order 0 b) (m.order 0 c), K.edge_symm _ (m.order 0 a) (m.order 0 b),
    m.edge_new 0 a b hab, m.edge_new 0 b c hbc, m.edge_new 0 a c (hab.trans hbc)] at h
  rw [degree, degree, degree, h, add_comm]

/-- The degree of an edge of the two tetrahedra is generic. -/
theorem degree_notMem (hadm : Φ.IsAdmissible X) (a b : Fin 4) (h : a < b) :
    m.degree Φ a b ∉ X :=
  hadm _ _ (by rw [m.ends_new a b h]; exact Sym2.mem_mk_right _ _)

/-- The face in `K'` of a face of `K` that remains. -/
def faceMerge : K'.Face ⊕ Unit → K'.Face :=
  Sum.elim id fun _ => m.base

section Ranked

variable (rk : K.Vertex ↪ ℕ)

/-- The order of the vertices before the bubble. -/
abbrev rank : K'.Vertex ↪ ℕ :=
  m.vertexMap.trans rk

/-- The edges of `K'` keep their labels. -/
theorem edgeLabels_kept (hΦ : m.Extends Φ Φ') (e : K'.Edge) :
    K.edgeLabels rk S Φ (m.edge (.inl e)) = K'.edgeLabels (m.rank rk) S Φ' e := by
  obtain ⟨⟨u, v⟩, huv⟩ : ∃ p : K'.Vertex × K'.Vertex, K'.ends e = s(p.1, p.2) :=
    Sym2.ind (fun u v => ⟨(u, v), rfl⟩) (K'.ends e)
  wlog h : m.rank rk u ≤ m.rank rk v generalizing u v
  · exact this v u (huv.trans Sym2.eq_swap) (le_of_not_ge h)
  have h2 : K.topEnd rk (m.edge (.inl e)) = m.vertexMap v :=
    K.topEnd_eq rk (u := m.vertexMap u) (by rw [m.ends_kept, huv, Sym2.map_mk]) h
  rw [edgeLabels, edgeLabels, K'.topEnd_eq _ huv h, h2,
    hΦ e v (by rw [huv]; exact Sym2.mem_mk_right u v)]

/-- Kept tetrahedra keep the order of their vertices. -/
theorem rank_kept (t : K'.Tet) (a b : Fin 4)
    (h : m.rank rk (K'.vertex t a) < m.rank rk (K'.vertex t b)) :
    rk (K.vertex (m.tet (.inl t)) ((1 : Equiv.Perm (Fin 4)) a)) <
      rk (K.vertex (m.tet (.inl t)) ((1 : Equiv.Perm (Fin 4)) b)) := by
  simpa [m.vertex_kept] using h

variable {rk} (hrk : StrictMono (rk ∘ m.point))

include hrk

/-- For an order that lists the four vertices increasingly the two tetrahedra have their given
listings. -/
theorem rankOrder_new (j : Fin 2) : K.rankOrder rk (m.tet (.inr j)) = m.order j :=
  K.rankOrder_eq _ fun a b hab => by
    simp only [Function.comp_apply, m.vertex_new]
    exact hrk hab

/-- The edge in two places of the listing by rank of one of the two tetrahedra. -/
theorem rankEdge_new (j : Fin 2) (a b : Fin 4) (h : a < b) :
    K.rankEdge rk (m.tet (.inr j)) a b = m.edge (bubbleEdge m.rim a b) := by
  rw [rankEdge, m.rankOrder_new hrk, m.edge_new j a b h]

/-- The face opposite to a place of the listing by rank of one of the two tetrahedra. -/
theorem rankFace_new (j : Fin 2) (a : Fin 4) :
    K.rankFace rk (m.tet (.inr j)) a = m.face (bubbleFace m.base j a) := by
  rw [rankFace, m.rankOrder_new hrk, m.face_new]

/-- The labels of an edge of the two tetrahedra. -/
theorem edgeLabels_new (a b : Fin 4) (h : a < b) :
    K.edgeLabels rk S Φ (m.edge (bubbleEdge m.rim a b)) = S.label (m.degree Φ a b) := by
  rw [edgeLabels, K.topEnd_eq _ (m.ends_new a b h) (hrk h).le, degree]

/-- Both copies of the face blown up have the numbers of indices of the face `012`. -/
theorem faceMult_base (co : K'.Edge → Λ) (ca : Fin 3 → Λ) (j : Fin 2) :
    K.faceMult rk S (Sum.elim co ca ∘ m.edge.symm)
        (m.face (.inl (if j = 0 then .inl m.base else .inr ()))) =
      S.mult (co (m.rim 0 2)) (co (m.rim 0 1)) (co (m.rim 1 2)) := by
  rw [show m.face (.inl (if j = 0 then .inl m.base else .inr ())) =
      m.face (bubbleFace m.base j 3) from rfl, ← m.rankFace_new hrk, faceMult_rankFace,
    succAbove_fin_four.2.2.2]
  simp (disch := decide) [m.rankEdge_new hrk, bubbleEdge]

/-- A face that remains has the number of indices it has in `K'`. -/
theorem faceMult_kept (co : K'.Edge → Λ) (ca : Fin 3 → Λ) (y : K'.Face ⊕ Unit) :
    K.faceMult rk S (Sum.elim co ca ∘ m.edge.symm) (m.face (.inl y)) =
      K'.faceMult (m.rank rk) S co (m.faceMerge y) := by
  set st := Sum.elim co ca ∘ m.edge.symm with hst
  have hb : ∀ j : Fin 2, K.faceMult rk S st
      (m.face (.inl (if j = 0 then .inl m.base else .inr ()))) =
      S.mult (co (m.rim 0 2)) (co (m.rim 0 1)) (co (m.rim 1 2)) := m.faceMult_base hrk co ca
  have hrep : ∀ y, K.faceMult rk S st (m.face (.inl y)) =
      K.faceMult rk S st (m.face (.inl (.inl (m.faceMerge y)))) := fun y => by
    rcases y with y | ⟨⟩
    · rfl
    · exact (hb 1).trans (hb 0).symm
  obtain ⟨t, a, hta⟩ := K'.exists_faceOf_eq (m.faceMerge y)
  obtain ⟨x, hx, hx'⟩ := m.face_kept t a
  have hxy : m.faceMerge y = m.faceMerge x := hta.symm.trans hx'
  rw [hrep y, hxy, ← hrep x, ← hx, show m.faceMerge x = K'.faceOf t a from hx'.symm]
  refine faceMult_congr (m.rank rk) rk S (π := 1) (m.rank_kept rk t) a fun b b' _ _ h => ?_
  simp [hst, m.edge_kept t b b' h]

/-- The sum over the new edges and faces is the weight of the edge `02` over its dimension. -/
theorem sum_inner (hadm : Φ.IsAdmissible X) (co : K'.Edge → Λ)
    (hco : ∀ e, co e ∈ K.edgeLabels rk S Φ (m.edge (.inl e)))
    (ro : K'.Face ⊕ Unit → ℕ)
    (hro : ∀ y, ro y < K'.faceMult (m.rank rk) S co (m.faceMerge y)) :
    (∑ l ∈ K.edgeLabels rk S Φ (m.edge (.inr 0)), ∑ n ∈ K.edgeLabels rk S Φ (m.edge (.inr 1)),
      ∑ p ∈ K.edgeLabels rk S Φ (m.edge (.inr 2)),
        K.labelWeight S (m.edge (.inr 0)) l * K.labelWeight S (m.edge (.inr 1)) n *
            K.labelWeight S (m.edge (.inr 2)) p *
          ∑ u ∈ Finset.range (K.faceMult rk S (Sum.elim co ![l, n, p] ∘ m.edge.symm)
              (m.face (.inr 0))),
            ∑ v ∈ Finset.range (K.faceMult rk S (Sum.elim co ![l, n, p] ∘ m.edge.symm)
                (m.face (.inr 1))),
              ∑ w ∈ Finset.range (K.faceMult rk S (Sum.elim co ![l, n, p] ∘ m.edge.symm)
                  (m.face (.inr 2))),
                K.tetSymbol rk S (Sum.elim co ![l, n, p] ∘ m.edge.symm)
                    (Sum.elim ro ![u, v, w] ∘ m.face.symm) (m.tet (.inr 0)) *
                  K.tetSymbol rk S (Sum.elim co ![l, n, p] ∘ m.edge.symm)
                    (Sum.elim ro ![u, v, w] ∘ m.face.symm) (m.tet (.inr 1))) =
      if ro (.inl m.base) = ro (.inr ())
        then S.weight (co (m.rim 0 2)) * (S.dim (co (m.rim 0 2)))⁻¹ else 0 := by
  have hgen := m.degree_notMem hadm
  have d02 := m.degree_add Φ (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  have d03 := m.degree_add Φ (a := 0) (b := 2) (c := 3) (by decide) (by decide)
  have d13 := m.degree_add Φ (a := 1) (b := 2) (c := 3) (by decide) (by decide)
  have hmem : ∀ a b, a < b → b ≠ 3 → co (m.rim a b) ∈ S.label (m.degree Φ a b) := by
    intro a b h hb
    rw [← m.edgeLabels_new hrk (S := S) a b h]
    simpa [bubbleEdge, hb] using hco (m.rim a b)
  have e01 := hmem 0 1 (by decide) (by decide)
  have e12 := hmem 1 2 (by decide) (by decide)
  have e02 := hmem 0 2 (by decide) (by decide)
  have hro' : ∀ j : Fin 2, ro (if j = 0 then .inl m.base else .inr ()) <
      S.mult (co (m.rim 0 2)) (co (m.rim 0 1)) (co (m.rim 1 2)) := fun j => by
    rw [← m.faceMult_base hrk co (fun _ => co (m.rim 0 2)) j, m.faceMult_kept hrk]
    exact hro _
  have h0 : m.edge (.inr 0) = m.edge (bubbleEdge m.rim 0 3) := rfl
  have h1 : m.edge (.inr 1) = m.edge (bubbleEdge m.rim 1 3) := rfl
  have h2 : m.edge (.inr 2) = m.edge (bubbleEdge m.rim 2 3) := rfl
  simp only [labelWeight, (m.link_new 0).2 (by decide), (m.link_new 2).2 (by decide),
    show m.edge (.inr 1) ∉ K.link from fun h => (m.link_new 1).1 h rfl, if_true, if_false]
  rw [h0, h1, h2, m.edgeLabels_new hrk 0 3 (by decide), m.edgeLabels_new hrk 1 3 (by decide),
    m.edgeLabels_new hrk 2 3 (by decide)]
  obtain ⟨a0, a1, a2, a3⟩ := succAbove_fin_four
  have key : ∀ l ∈ S.label (m.degree Φ 0 3), ∀ p ∈ S.label (m.degree Φ 2 3),
      (∑ n ∈ S.label (m.degree Φ 1 3), S.weight l * S.dim n * S.weight p *
        ∑ u ∈ Finset.range (K.faceMult rk S (Sum.elim co ![l, n, p] ∘ m.edge.symm)
            (m.face (.inr 0))),
          ∑ v ∈ Finset.range (K.faceMult rk S (Sum.elim co ![l, n, p] ∘ m.edge.symm)
              (m.face (.inr 1))),
            ∑ w ∈ Finset.range (K.faceMult rk S (Sum.elim co ![l, n, p] ∘ m.edge.symm)
                (m.face (.inr 2))),
              K.tetSymbol rk S (Sum.elim co ![l, n, p] ∘ m.edge.symm)
                  (Sum.elim ro ![u, v, w] ∘ m.face.symm) (m.tet (.inr 0)) *
                K.tetSymbol rk S (Sum.elim co ![l, n, p] ∘ m.edge.symm)
                  (Sum.elim ro ![u, v, w] ∘ m.face.symm) (m.tet (.inr 1))) =
        (S.weight p * S.weight l * (S.mult l (co (m.rim 0 2)) p : k)) *
          if ro (.inl m.base) = ro (.inr ()) then (S.dim (co (m.rim 0 2)))⁻¹ else 0 := by
    intro l hl p hp
    have hsum : ∀ v ∈ Finset.range (S.mult l (co (m.rim 0 2)) p),
        (∑ n ∈ S.label (m.degree Φ 1 3), S.dim n *
          ∑ u ∈ Finset.range (S.mult n (co (m.rim 1 2)) p),
            ∑ w ∈ Finset.range (S.mult l (co (m.rim 0 1)) n),
              S.sixJ true (co (m.rim 0 1)) (co (m.rim 1 2)) (co (m.rim 0 2)) p l n
                  v (ro (.inl m.base)) u w *
                S.sixJ false (co (m.rim 0 1)) (co (m.rim 1 2)) (co (m.rim 0 2)) p l n
                  v (ro (.inr ())) u w) =
          if ro (.inl m.base) = ro (.inr ()) then (S.dim (co (m.rim 0 2)))⁻¹ else 0 := by
      intro v hv
      have h5 := S.orthonormality (m.degree Φ 0 1) (m.degree Φ 1 2) (m.degree Φ 2 3)
        (hgen 0 1 (by decide)) (hgen 1 2 (by decide)) (hgen 2 3 (by decide))
        (d02 ▸ hgen 0 2 (by decide)) (d13 ▸ hgen 1 3 (by decide))
        (by rw [← d02, ← d03]; exact hgen 0 3 (by decide))
        _ e01 _ e12 p hp _ (d02 ▸ e02) _ (d02 ▸ e02) l (by rwa [← d02, ← d03])
        v (Finset.mem_range.1 hv) (ro (.inl m.base)) (hro' 0)
        v (Finset.mem_range.1 hv) (ro (.inr ())) (hro' 1)
      rw [d13]
      simpa using h5
    calc _ = S.weight p * S.weight l * ∑ v ∈ Finset.range (S.mult l (co (m.rim 0 2)) p),
          ∑ n ∈ S.label (m.degree Φ 1 3), S.dim n *
            ∑ u ∈ Finset.range (S.mult n (co (m.rim 1 2)) p),
              ∑ w ∈ Finset.range (S.mult l (co (m.rim 0 1)) n),
                S.sixJ true (co (m.rim 0 1)) (co (m.rim 1 2)) (co (m.rim 0 2)) p l n
                    v (ro (.inl m.base)) u w *
                  S.sixJ false (co (m.rim 0 1)) (co (m.rim 1 2)) (co (m.rim 0 2)) p l n
                    v (ro (.inr ())) u w := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [show m.face (.inr 0) = m.face (bubbleFace m.base 0 0) from rfl,
            show m.face (.inr 1) = m.face (bubbleFace m.base 0 1) from rfl,
            show m.face (.inr 2) = m.face (bubbleFace m.base 0 2) from rfl,
            ← m.rankFace_new hrk, ← m.rankFace_new hrk, ← m.rankFace_new hrk, faceMult_rankFace,
            faceMult_rankFace, faceMult_rankFace, a0, a1, a2]
          simp only [tetSymbol, m.rankOrder_new hrk, m.sign_order, m.rankFace_new hrk]
          simp (disch := decide) [m.rankEdge_new hrk, bubbleEdge, bubbleFace,
            show ((-1 : ℤˣ) = 1) = False by decide]
          rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          ring
      _ = _ := by
          rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  rw [Finset.sum_congr rfl fun l hl => Finset.sum_comm.trans (Finset.sum_congr rfl (key l hl)),
    Finset.sum_comm]
  simp only [← Finset.sum_mul]
  have hf := S.fusion (m.degree Φ 0 2) (m.degree Φ 2 3) (hgen 0 2 (by decide))
    (hgen 2 3 (by decide)) (by rw [← d03]; exact hgen 0 3 (by decide)) _ e02
  rw [← d03] at hf
  rw [hf]
  split_ifs <;> simp

/-- The state sums agree for an order that lists the four vertices increasingly. -/
theorem rankedSum_eq_of_strictMono (hΦ : m.Extends Φ Φ') (hadm : Φ.IsAdmissible X) :
    K.rankedSum rk S Φ = K'.rankedSum (m.rank rk) S Φ' := by
  rw [K.rankedSum_split rk S Φ m.edge m.face m.tet
      (fun co y => K'.faceMult (m.rank rk) S co (m.faceMerge y))
      (fun co ro t => K.tetSymbol rk S (Sum.elim co (fun _ => co (m.rim 0 2)) ∘ m.edge.symm)
        (Sum.elim ro 0 ∘ m.face.symm) (m.tet (.inl t)))
      (m.faceMult_kept hrk) ?hW]
  case hW =>
    intro co ca ro ra t
    refine tetSymbol_congr rk rk S (π := 1) (by simp) (fun _ _ h => h) (fun a b h => ?_) fun a => ?_
    · simp [m.edge_kept t a b h]
    · obtain ⟨x, hx, -⟩ := m.face_kept t a
      simp [hx]
  simp only [sum_piFinset_fin_three, Fin.prod_univ_two, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  trans ∑ co ∈ Fintype.piFinset fun e => K.edgeLabels rk S Φ (m.edge (.inl e)),
      ∑ ro ∈ Fintype.piFinset fun y =>
          Finset.range (K'.faceMult (m.rank rk) S co (m.faceMerge y)),
        ((∏ e, K.labelWeight S (m.edge (.inl e)) (co e)) *
            ∏ t, K.tetSymbol rk S (Sum.elim co (fun _ => co (m.rim 0 2)) ∘ m.edge.symm)
              (Sum.elim ro 0 ∘ m.face.symm) (m.tet (.inl t))) *
          if ro (.inl m.base) = ro (.inr ())
            then S.weight (co (m.rim 0 2)) * (S.dim (co (m.rim 0 2)))⁻¹ else 0
  · refine Finset.sum_congr (by congr!) fun co hco => Finset.sum_congr (by congr!) fun ro hro => ?_
    simp only [Fintype.mem_piFinset, Finset.mem_range] at hco hro
    exact congrArg (HMul.hMul _) (m.sum_inner hrk hadm co hco ro hro)
  have hs : K'.rankedSum (m.rank rk) S Φ' =
      ∑ c ∈ Fintype.piFinset (K'.edgeLabels (m.rank rk) S Φ'),
      ∑ r ∈ Fintype.piFinset fun f => Finset.range (K'.faceMult (m.rank rk) S c f),
        (∏ e, K'.labelWeight S e (c e)) * ∏ t, K'.tetSymbol (m.rank rk) S c r t := by
    simp only [rankedSum, ← Finset.mul_sum]
    rfl
  rw [hs]
  refine Finset.sum_congr (congrArg _ (funext (m.edgeLabels_kept rk hΦ))) fun c hc => ?_
  simp only [Fintype.mem_piFinset] at hc
  rw [sum_piFinset_sumEquiv (Equiv.refl (K'.Face ⊕ Unit))]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [Fintype.mem_piFinset] at hr
  rw [sum_piFinset_unit, Finset.sum_eq_single (r m.base)]
  rotate_left
  · intro z _ hz
    rw [if_neg (fun h => hz (by simpa using h.symm)), mul_zero]
  · exact fun h => absurd (hr m.base) h
  rw [if_pos (by simp)]
  have hdim : S.dim (c (m.rim 0 2)) ≠ 0 := by
    have h := m.edgeLabels_new hrk (S := S) (Φ := Φ) 0 2 (by decide)
    rw [show bubbleEdge m.rim 0 2 = .inl (m.rim 0 2) from rfl, m.edgeLabels_kept rk hΦ] at h
    exact S.dim_ne_zero _ (m.degree_notMem hadm 0 2 (by decide)) _ (h ▸ hc _)
  have htet : ∀ t, K.tetSymbol rk S (Sum.elim c (fun _ => c (m.rim 0 2)) ∘ m.edge.symm)
      (Sum.elim (Sum.elim r (fun _ => r m.base) ∘ (Equiv.refl (K'.Face ⊕ Unit)).symm) 0 ∘
        m.face.symm) (m.tet (.inl t)) = K'.tetSymbol (m.rank rk) S c r t := by
    intro t
    refine tetSymbol_congr (m.rank rk) rk S (π := 1) (by simp) (m.rank_kept rk t) (fun a b h => ?_)
      fun a => ?_
    · simp [m.edge_kept t a b h]
    · obtain ⟨x, hx, hx'⟩ := m.face_kept t a
      rcases x with x | x <;> simp [hx, hx']
  simp only [htet]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (m.rim 0 2)),
    ← Finset.mul_prod_erase _ (fun e => K'.labelWeight S e (c e)) (Finset.mem_univ (m.rim 0 2)),
    Finset.prod_congr rfl fun e he => show K.labelWeight S (m.edge (.inl e)) (c e) =
        K'.labelWeight S e (c e) by
      rw [labelWeight, labelWeight,
        if_congr (m.link_kept e (Finset.ne_of_mem_erase he)) rfl rfl]]
  simp only [labelWeight, if_pos m.rim_mem, if_neg m.rim_notMem]
  field_simp

end Ranked

/-- **Invariance under bubble moves.** When the state sums do not depend on the order of the
vertices, a bubble move keeps them. -/
theorem rankedSum_eq (hS : S.IsRankFree) (hΦ : m.Extends Φ Φ') (hadm : Φ.IsAdmissible X)
    (rk : K.Vertex ↪ ℕ) (rk' : K'.Vertex ↪ ℕ) :
    K.rankedSum rk S Φ = K'.rankedSum rk' S Φ' := by
  obtain ⟨rk₀, h₀⟩ := exists_rank_strictMono m.point fun a b h => (m.order 0).injective
    (K.vertex_injective (m.tet (.inr 0)) (by rw [m.vertex_new, m.vertex_new, h]))
  rw [hS K Φ hadm rk rk₀, hS K' Φ' (m.isAdmissible_of_extends hΦ hadm) rk' (m.rank rk₀)]
  exact m.rankedSum_eq_of_strictMono h₀ hΦ hadm

end Bubble

end TetComplex

end SpineCalculus
