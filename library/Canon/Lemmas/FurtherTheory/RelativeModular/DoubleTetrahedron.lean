/-
The scalar state sum of two tetrahedra glued along their boundaries.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedLocality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

/-!
# The state sum of the double of a tetrahedron

Two tetrahedra `0123` of opposite signs, glued along all their faces, with the cycle of edges
`01`, `12`, `23`, `30` as link, make a sphere with an unknot. By the orthonormality relation, summed
over the edge `13`, and twice the fusion law of the weights, the state sum is the sum of the squares
of the weights of the labels of one edge of the link.

## Main results

* `SpineCalculus.TetComplex.Double`: two tetrahedra glued along their boundaries.
* `SpineCalculus.TetComplex.Double.rankedSum_eq`: their state sum.
-/

open scoped Classical

namespace SpineCalculus

universe w₁ w v

namespace TetComplex

/-- The edges of a tetrahedron: `01`, `12`, `02`, then `23`, `03`, and `13`. -/
def doubleEdge (a b : Fin 4) : (Fin 3 ⊕ Fin 2) ⊕ Unit :=
  if a = 0 then (if b = 1 then .inl (.inl 0) else if b = 2 then .inl (.inl 2) else .inl (.inr 1))
  else if a = 1 then (if b = 2 then .inl (.inl 1) else .inr ()) else .inl (.inr 0)

/-- The faces of a tetrahedron, by the opposite vertex. -/
def doubleFace : Fin 4 → Fin 2 ⊕ Fin 2 :=
  ![.inr 0, .inl 0, .inr 1, .inl 1]

/-- Two tetrahedra glued along their boundaries, the link being the cycle `0 1 2 3`. -/
structure Double (K : TetComplex) where
  /-- The edges. -/
  edge : (Fin 3 ⊕ Fin 2) ⊕ Unit ≃ K.Edge
  /-- The faces. -/
  face : Fin 2 ⊕ Fin 2 ≃ K.Face
  /-- The tetrahedra. -/
  tet : Fin 0 ⊕ Fin 2 ≃ K.Tet
  /-- The listing of the four vertices in the two tetrahedra. -/
  order : Fin 2 → Equiv.Perm (Fin 4)
  /-- It is positive in the first and negative in the second. -/
  sign_order : ∀ j, Equiv.Perm.sign (order j) = if j = 0 then 1 else -1
  /-- The four vertices. -/
  point : Fin 4 → K.Vertex
  /-- The vertices of the two tetrahedra. -/
  vertex_eq : ∀ j a, K.vertex (tet (.inr j)) (order j a) = point a
  /-- The edges of the two tetrahedra. -/
  edge_eq : ∀ j a b, a < b →
    K.edge (tet (.inr j)) (order j a) (order j b) = edge (doubleEdge a b)
  /-- The faces of the two tetrahedra. -/
  face_eq : ∀ j a, K.faceOf (tet (.inr j)) (order j a) = face (doubleFace a)
  /-- The link is the cycle `0 1 2 3`. -/
  link_iff : ∀ i, edge i ∈ K.link ↔ i ≠ .inl (.inl 2) ∧ i ≠ .inr ()

namespace Double

variable {K : TetComplex} (m : K.Double)

/-- The ends of an edge. -/
theorem ends_eq (a b : Fin 4) (h : a < b) :
    K.ends (m.edge (doubleEdge a b)) = s(m.point a, m.point b) := by
  rw [← m.edge_eq 0 a b h, K.ends_edge _ _ _ ((m.order 0).injective.ne h.ne), m.vertex_eq,
    m.vertex_eq]

variable {G : Type w₁} [AddCommGroup G]

/-- The degree of an edge seen from its higher end. -/
def degree (Φ : K.Colouring G) (a b : Fin 4) : G :=
  Φ.value (m.edge (doubleEdge a b)) (m.point b)

/-- Degrees add up along a triangle. -/
theorem degree_add (Φ : K.Colouring G) {a b c : Fin 4} (hab : a < b) (hbc : b < c) :
    m.degree Φ a c = m.degree Φ a b + m.degree Φ b c := by
  have h := Φ.value_add (m.tet (.inr 0)) (m.order 0 c) (m.order 0 b) (m.order 0 a)
    ((m.order 0).injective.ne hbc.ne') ((m.order 0).injective.ne hab.ne')
    ((m.order 0).injective.ne (hab.trans hbc).ne')
  rw [m.vertex_eq, m.vertex_eq, K.edge_symm _ (m.order 0 a) (m.order 0 c),
    K.edge_symm _ (m.order 0 b) (m.order 0 c), K.edge_symm _ (m.order 0 a) (m.order 0 b),
    m.edge_eq 0 a b hab, m.edge_eq 0 b c hbc, m.edge_eq 0 a c (hab.trans hbc)] at h
  rw [degree, degree, degree, h, add_comm]

variable {X : Set G} {k : Type w} [Field k] {Λ : Type v} [DecidableEq Λ]
  {S : SymbolSystem G X k Λ} {Φ : K.Colouring G}

/-- The degrees of the edges are generic. -/
theorem degree_notMem (hadm : Φ.IsAdmissible X) (a b : Fin 4) (h : a < b) :
    m.degree Φ a b ∉ X :=
  hadm _ _ (by rw [m.ends_eq a b h]; exact Sym2.mem_mk_right _ _)

section Ranked

variable {rk : K.Vertex ↪ ℕ} (hrk : StrictMono (rk ∘ m.point))

include hrk

/-- For an order that lists the four vertices increasingly the two tetrahedra have their given
listings. -/
theorem rankOrder_eq (j : Fin 2) : K.rankOrder rk (m.tet (.inr j)) = m.order j :=
  K.rankOrder_eq _ fun a b hab => by
    simp only [Function.comp_apply, m.vertex_eq]
    exact hrk hab

/-- The edge in two places of the listing by rank. -/
theorem rankEdge_eq (j : Fin 2) (a b : Fin 4) (h : a < b) :
    K.rankEdge rk (m.tet (.inr j)) a b = m.edge (doubleEdge a b) := by
  rw [rankEdge, m.rankOrder_eq hrk, m.edge_eq j a b h]

/-- The face opposite to a place of the listing by rank. -/
theorem rankFace_eq (j : Fin 2) (a : Fin 4) :
    K.rankFace rk (m.tet (.inr j)) a = m.face (doubleFace a) := by
  rw [rankFace, m.rankOrder_eq hrk, m.face_eq]

/-- The labels of an edge. -/
theorem edgeLabels_eq (a b : Fin 4) (h : a < b) :
    K.edgeLabels rk S Φ (m.edge (doubleEdge a b)) = S.label (m.degree Φ a b) := by
  rw [edgeLabels, K.topEnd_eq _ (m.ends_eq a b h) (hrk h).le, degree]

/-- The sum over the edge `13` and its two faces is the inverse of the dimension of `02`. -/
theorem sum_inner (hadm : Φ.IsAdmissible X) {i j e l p : Λ} (hi : i ∈ S.label (m.degree Φ 0 1))
    (hj : j ∈ S.label (m.degree Φ 1 2)) (he : e ∈ S.label (m.degree Φ 0 2))
    (hl : l ∈ S.label (m.degree Φ 2 3)) (hp : p ∈ S.label (m.degree Φ 0 3)) {a₁ a₂ : ℕ}
    (h₁ : a₁ < S.mult p e l) (h₂ : a₂ < S.mult e i j) :
    ∑ n ∈ K.edgeLabels rk S Φ (m.edge (.inr ())), K.labelWeight S (m.edge (.inr ())) n *
      ∑ r ∈ Finset.range (K.faceMult rk S
          (Sum.elim (Sum.elim ![i, j, e] ![l, p]) (fun _ => n) ∘ m.edge.symm) (m.face (.inr 0))),
        ∑ s ∈ Finset.range (K.faceMult rk S
            (Sum.elim (Sum.elim ![i, j, e] ![l, p]) (fun _ => n) ∘ m.edge.symm) (m.face (.inr 1))),
          K.tetSymbol rk S (Sum.elim (Sum.elim ![i, j, e] ![l, p]) (fun _ => n) ∘ m.edge.symm)
              (Sum.elim ![a₁, a₂] ![r, s] ∘ m.face.symm) (m.tet (.inr 0)) *
            K.tetSymbol rk S (Sum.elim (Sum.elim ![i, j, e] ![l, p]) (fun _ => n) ∘ m.edge.symm)
              (Sum.elim ![a₁, a₂] ![r, s] ∘ m.face.symm) (m.tet (.inr 1)) = (S.dim e)⁻¹ := by
  have hgen := m.degree_notMem hadm
  have d02 := m.degree_add Φ (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  have d03 := m.degree_add Φ (a := 0) (b := 2) (c := 3) (by decide) (by decide)
  have d13 := m.degree_add Φ (a := 1) (b := 2) (c := 3) (by decide) (by decide)
  obtain ⟨b0, b1, b2, b3⟩ := succAbove_fin_four
  have key := S.orthonormality (m.degree Φ 0 1) (m.degree Φ 1 2) (m.degree Φ 2 3)
    (hgen 0 1 (by decide)) (hgen 1 2 (by decide)) (hgen 2 3 (by decide))
    (d02 ▸ hgen 0 2 (by decide)) (d13 ▸ hgen 1 3 (by decide))
    (by rw [← d02, ← d03]; exact hgen 0 3 (by decide))
    i hi j hj l hl e (d02 ▸ he) e (d02 ▸ he) p (by rwa [← d02, ← d03]) a₁ h₁ a₂ h₂ a₁ h₁ a₂ h₂
  rw [if_pos ⟨rfl, rfl, rfl⟩, ← d13] at key
  rw [← key, show m.edge (.inr ()) = m.edge (doubleEdge 1 3) from rfl,
    m.edgeLabels_eq hrk 1 3 (by decide)]
  refine Finset.sum_congr rfl fun n _ => congrArg₂ (· * ·) ?_ ?_
  · exact if_neg fun h => ((m.link_iff _).1 h).2 rfl
  · rw [show m.face (.inr 0) = m.face (doubleFace 0) from rfl,
      show m.face (.inr 1) = m.face (doubleFace 2) from rfl, ← m.rankFace_eq hrk 0,
      ← m.rankFace_eq hrk 0, faceMult_rankFace, faceMult_rankFace, b0, b2]
    simp only [tetSymbol, m.rankOrder_eq hrk, m.sign_order, m.rankFace_eq hrk]
    simp (disch := decide) [m.rankEdge_eq hrk, doubleEdge, doubleFace,
      show ((-1 : ℤˣ) = 1) = False by decide]

/-- The state sum is the sum of the squares of the weights of the labels of an edge of the link, for
an order that lists the four vertices increasingly. -/
theorem rankedSum_eq_of_strictMono (hadm : Φ.IsAdmissible X) :
    K.rankedSum rk S Φ = ∑ x ∈ S.label (m.degree Φ 0 1), S.weight x ^ 2 := by
  obtain ⟨a0, a1, a2, a3⟩ := succAbove_fin_four
  rw [K.rankedSum_split rk S Φ m.edge m.face m.tet
    (fun co => ![S.mult (co (.inr 1)) (co (.inl 2)) (co (.inr 0)),
      S.mult (co (.inl 2)) (co (.inl 0)) (co (.inl 1))]) (fun _ _ _ => 1) ?hM
      fun _ _ _ _ x => x.elim0]
  case hM =>
    intro co ca y
    fin_cases y
    · have h := K.faceMult_rankFace rk S (Sum.elim co ca ∘ m.edge.symm) (m.tet (.inr 0)) 1
      rw [m.rankFace_eq hrk, a1] at h
      simp (disch := decide) [m.rankEdge_eq hrk, doubleEdge, doubleFace] at h
      simpa using h
    · have h := K.faceMult_rankFace rk S (Sum.elim co ca ∘ m.edge.symm) (m.tet (.inr 0)) 3
      rw [m.rankFace_eq hrk, a3] at h
      simp (disch := decide) [m.rankEdge_eq hrk, doubleEdge, doubleFace] at h
      simpa using h
  have hgen := m.degree_notMem hadm
  have d02 := m.degree_add Φ (a := 0) (b := 1) (c := 2) (by decide) (by decide)
  have d03 := m.degree_add Φ (a := 0) (b := 2) (c := 3) (by decide) (by decide)
  simp only [sum_piFinset_sumEquiv (Equiv.refl (Fin 3 ⊕ Fin 2)), sum_piFinset_fin_three,
    sum_piFinset_fin_two, sum_piFinset_unit, Equiv.refl_apply, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_id, Fintype.prod_sum_type, Fin.prod_univ_three, Fin.prod_univ_two,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.prod_singleton]
  rw [show m.edge (.inl (.inl 0)) = m.edge (doubleEdge 0 1) from rfl,
    show m.edge (.inl (.inl 1)) = m.edge (doubleEdge 1 2) from rfl,
    show m.edge (.inl (.inl 2)) = m.edge (doubleEdge 0 2) from rfl,
    show m.edge (.inl (.inr 0)) = m.edge (doubleEdge 2 3) from rfl,
    show m.edge (.inl (.inr 1)) = m.edge (doubleEdge 0 3) from rfl]
  simp only [m.edgeLabels_eq hrk _ _ (show (0 : Fin 4) < 1 by decide),
    m.edgeLabels_eq hrk _ _ (show (1 : Fin 4) < 2 by decide),
    m.edgeLabels_eq hrk _ _ (show (0 : Fin 4) < 2 by decide),
    m.edgeLabels_eq hrk _ _ (show (2 : Fin 4) < 3 by decide),
    m.edgeLabels_eq hrk _ _ (show (0 : Fin 4) < 3 by decide)]
  have hw : ∀ a b : Fin 4, (a, b) ∈ ({(0, 1), (1, 2), (2, 3), (0, 3)} : Finset (Fin 4 × Fin 4)) →
      K.labelWeight S (m.edge (doubleEdge a b)) = S.weight := fun a b h => funext fun x =>
    if_pos ((m.link_iff _).2 (by revert a b; decide))
  have hd : K.labelWeight S (m.edge (doubleEdge 0 2)) = S.dim := funext fun x =>
    if_neg fun h => ((m.link_iff _).1 h).1 rfl
  rw [hw 0 1 (by decide), hw 1 2 (by decide), hw 2 3 (by decide), hw 0 3 (by decide), hd]
  have hterm : ∀ i ∈ S.label (m.degree Φ 0 1), ∀ j ∈ S.label (m.degree Φ 1 2),
      ∀ e ∈ S.label (m.degree Φ 0 2), ∀ l ∈ S.label (m.degree Φ 2 3),
      ∀ p ∈ S.label (m.degree Φ 0 3), ∀ F : ℕ → ℕ → k,
      (∀ a₁ < S.mult p e l, ∀ a₂ < S.mult e i j, F a₁ a₂ = (S.dim e)⁻¹) →
      ∑ a₁ ∈ Finset.range (S.mult p e l), ∑ a₂ ∈ Finset.range (S.mult e i j),
        S.weight i * S.weight j * S.dim e * (S.weight l * S.weight p) * F a₁ a₂ =
      S.weight i * (S.weight j * (S.mult e i j : k)) *
        (S.weight l * S.weight p * (S.mult p e l : k)) := fun i _ j _ e he l _ p _ F hF => by
    have hde : S.dim e ≠ 0 := S.dim_ne_zero _ (hgen 0 2 (by decide)) e he
    rw [Finset.sum_congr rfl fun a₁ h₁ => Finset.sum_congr rfl fun a₂ h₂ => by
      rw [hF a₁ (Finset.mem_range.1 h₁) a₂ (Finset.mem_range.1 h₂)]]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  trans ∑ i ∈ S.label (m.degree Φ 0 1), ∑ j ∈ S.label (m.degree Φ 1 2),
      ∑ e ∈ S.label (m.degree Φ 0 2), ∑ l ∈ S.label (m.degree Φ 2 3),
        ∑ p ∈ S.label (m.degree Φ 0 3), S.weight i * (S.weight j * (S.mult e i j : k)) *
          (S.weight l * S.weight p * (S.mult p e l : k))
  · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun l hl =>
        Finset.sum_congr rfl fun p hp => hterm i hi j hj e he l hl p hp _ fun a₁ h₁ a₂ h₂ =>
          m.sum_inner hrk hadm hi hj he hl hp h₁ h₂
  refine Finset.sum_congr rfl fun i hi => ?_
  have h₁ := S.fusion (m.degree Φ 0 1) (m.degree Φ 1 2) (hgen 0 1 (by decide))
    (hgen 1 2 (by decide)) (d02 ▸ hgen 0 2 (by decide)) i hi
  rw [← d02] at h₁
  rw [sq]
  refine Eq.trans ?_ (congrArg (S.weight i * ·) h₁)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h₂ := S.fusion (m.degree Φ 0 2) (m.degree Φ 2 3) (hgen 0 2 (by decide))
    (hgen 2 3 (by decide)) (d03 ▸ hgen 0 3 (by decide)) e he
  rw [← d03] at h₂
  simp only [← Finset.mul_sum]
  rw [h₂]
  ring

end Ranked

/-- **The state sum of the double of a tetrahedron.** When the state sums do not depend on the order
of the vertices, it is the sum of the squares of the weights of the labels of an edge of the
link. -/
theorem rankedSum_eq (hS : S.IsRankFree) (hadm : Φ.IsAdmissible X) (rk : K.Vertex ↪ ℕ) :
    K.rankedSum rk S Φ = ∑ x ∈ S.label (m.degree Φ 0 1), S.weight x ^ 2 := by
  obtain ⟨rk₀, h₀⟩ := exists_rank_strictMono m.point fun a b h => (m.order 0).injective
    (K.vertex_injective (m.tet (.inr 0)) (by rw [m.vertex_eq, m.vertex_eq, h]))
  rw [hS K Φ hadm rk rk₀]
  exact m.rankedSum_eq_of_strictMono h₀ hadm

end Double

end TetComplex

end SpineCalculus
