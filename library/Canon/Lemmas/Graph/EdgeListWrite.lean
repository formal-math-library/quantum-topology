import Canon.Graph.EdgeListCode
import Canon.Lemmas.Complexity.PolyTime.NatSub
import Canon.Lemmas.Graph.EdgeListRelabel
import Canon.Lemmas.JonesCounting.Post

/-!
# Writing the edge-list code of a multigraph

A program that asks questions about multigraphs holds a graph as a number of vertices and a
list of pairs of numbers, the ends of the edges in any order. This file writes the word
`Graph.edgeListCode` of such a graph on the typed layer `Complexity.PolyTime`, and shows that
the instance it is the code of has the Tutte polynomial of the list of pairs.

* `Graph.edgeListWord n l`: the word, for a number `n` and a list `l` of pairs of numbers.
* `Graph.edgeListCode_mk_map`: for a list of pairs of vertices it is the code of the multigraph
  with these edges.
* `Graph.polyTime_edgeListWord`: it is computed in polynomial time.
* `Graph.tuttePolynomialB_toGraph_map_inf_sup`: the Tutte polynomial of the multigraph of an
  edge list does not change when the two ends of every pair are put in increasing order.
-/

namespace Graph

open Complexity PCode Computability MvPolynomial

attribute [local instance] Complexity.instPCodeMachineLetter

/-- The word that writes the multigraph with `n` vertices and the edges given by the pairs of
numbers of `l`: the self-delimiting numerals of `n`, of the number of pairs and, for every pair,
of the smaller and of the larger of its two numbers, each raised by one. -/
def edgeListWord (n : ℕ) (l : List (ℕ × ℕ)) : List Bool :=
  selfDelimitingNat n ++ selfDelimitingNat l.length ++
    l.flatMap fun p => selfDelimitingNat (min p.1 p.2 + 1) ++ selfDelimitingNat (max p.1 p.2 + 1)

/-- The word of the numbers of a list of pairs of vertices is the edge-list code of the
multigraph with these edges. -/
theorem edgeListCode_mk_map {n : ℕ} (es : List (Fin n × Fin n)) :
    edgeListCode ⟨n, es.map fun p => s(p.1, p.2)⟩ =
      edgeListWord n (es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) := by
  rw [edgeListCode, edgeListWord, List.length_map, List.length_map, List.flatMap_map,
    List.flatMap_map]
  rfl

/-- The self-delimiting numeral of a number is computed in polynomial time. -/
theorem polyTime_selfDelimitingNat : PolyTime selfDelimitingNat := by
  have hdigits : PolyTime fun k : ℕ => if k = 0 then [false] else k.bits.reverse :=
    PolyTime.ite (p := fun k : ℕ => k = 0) (polyTime_id.natEq (polyTime_const 0))
      (polyTime_const [false]) polyTime_bits.reverse
  have hdouble : PolyTime fun p : ℕ × Bool => [p.2, p.2] :=
    (PolyTime.of_bool fun b => [b, b]).comp PolyTime.snd'
  exact (PolyTime.flatMap hdouble hdigits).append (polyTime_const [false, true])

/-- The word of a multigraph given by a number of vertices and a list of pairs of numbers,
written over the machine alphabet, is computed in polynomial time. -/
theorem polyTime_edgeListWord :
    PolyTime fun p : ℕ × List (ℕ × ℕ) => (edgeListWord p.1 p.2).map Γ'.bit := by
  have hmin : PolyTime fun p : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => min p.2.1 p.2.2 + 1 := by
    have h₁ : PolyTime fun p : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => p.2.1 :=
      PolyTime.fst'.comp PolyTime.snd'
    have h₂ : PolyTime fun p : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => p.2.2 :=
      PolyTime.snd'.comp PolyTime.snd'
    refine ((PolyTime.ite (p := fun p : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => p.2.1 ≤ p.2.2)
      (h₁.natLE h₂) h₁ h₂).add (polyTime_const 1)).congr fun p => ?_
    rw [min_def]
  have hmax : PolyTime fun p : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => max p.2.1 p.2.2 + 1 := by
    have h₁ : PolyTime fun p : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => p.2.1 :=
      PolyTime.fst'.comp PolyTime.snd'
    have h₂ : PolyTime fun p : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => p.2.2 :=
      PolyTime.snd'.comp PolyTime.snd'
    refine ((PolyTime.ite (p := fun p : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => p.2.1 ≤ p.2.2)
      (h₁.natLE h₂) h₂ h₁).add (polyTime_const 1)).congr fun p => ?_
    rw [max_def]
  have hpair : PolyTime fun p : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ =>
      selfDelimitingNat (min p.2.1 p.2.2 + 1) ++ selfDelimitingNat (max p.2.1 p.2.2 + 1) :=
    (polyTime_selfDelimitingNat.comp hmin).append (polyTime_selfDelimitingNat.comp hmax)
  have hword : PolyTime fun p : ℕ × List (ℕ × ℕ) => edgeListWord p.1 p.2 :=
    ((polyTime_selfDelimitingNat.comp PolyTime.fst').append
      (polyTime_selfDelimitingNat.comp PolyTime.snd'.natLength)).append
      (PolyTime.flatMap hpair PolyTime.snd')
  exact PolyTime.map (g := fun _ b => Γ'.bit b) ((PolyTime.of_bool Γ'.bit).comp PolyTime.snd')
    hword

/-- The number of effective merges along a list of pairs depends only on the partition of the
vertices by the labelling and on the pairs up to the order of their two entries. -/
theorem mergeCount_eq_of_forall₂ {α : Type*} [DecidableEq α] {ps ps' : List (α × α)}
    (h : List.Forall₂ (fun p p' : α × α => p' = p ∨ p' = p.swap) ps ps') (l l' : α → α)
    (hl : ∀ x y, l x = l y ↔ l' x = l' y) : mergeCount l ps = mergeCount l' ps' := by
  induction h generalizing l l' with
  | nil => rfl
  | @cons p p' ps ps' hp _ ih =>
    have htest : l p.1 = l p.2 ↔ l' p'.1 = l' p'.2 := by
      rcases hp with rfl | rfl
      · exact hl _ _
      · exact (hl _ _).trans eq_comm
    have hends : ∀ w, (l' w = l' p'.1 ∨ l' w = l' p'.2) ↔ (l w = l p.1 ∨ l w = l p.2) := by
      intro w
      rcases hp with rfl | rfl
      · rw [hl w, hl w]
      · rw [hl w, hl w]
        exact or_comm
    rw [mergeCount, mergeCount, if_congr htest rfl rfl]
    congr 1
    refine ih _ _ fun x y => ?_
    have key : ∀ (m : α → α) (q : α × α) (x y : α), mergeLabel m q x = mergeLabel m q y ↔
        (m x = m y ∨ ((m x = m q.1 ∨ m x = m q.2) ∧ (m y = m q.1 ∨ m y = m q.2))) := by
      intro m q x y
      simp only [mergeLabel]
      by_cases hx : m x = m q.2 <;> by_cases hy : m y = m q.2
      · simp [hx, hy]
      · rw [if_pos hx, if_neg hy, hx]
        constructor
        · intro h'
          exact Or.inr ⟨Or.inr rfl, Or.inl h'.symm⟩
        · rintro (h' | ⟨-, h' | h'⟩)
          · exact absurd h'.symm hy
          · exact h'.symm
          · exact absurd h' hy
      · rw [if_neg hx, if_pos hy, hy]
        constructor
        · intro h'
          exact Or.inr ⟨Or.inl h', Or.inr rfl⟩
        · rintro (h' | ⟨h' | h', -⟩)
          · exact absurd h' hx
          · exact h'
          · exact absurd h' hx
      · rw [if_neg hx, if_neg hy]
        constructor
        · exact Or.inl
        · rintro (h' | ⟨h₁ | h₁, h₂ | h₂⟩)
          · exact h'
          · exact h₁.trans h₂.symm
          · exact absurd h₂ hy
          · exact absurd h₁ hx
          · exact absurd h₁ hx
    rw [key, key, hl x y, hends x, hends y]

/-- Selecting positions commutes with a map of the pairs. -/
theorem edgeListSelect_map_pairs {n : ℕ} (ψ : Fin n × Fin n → Fin n × Fin n)
    (es : List (Fin n × Fin n)) (A : Finset (Fin es.length)) :
    edgeListSelect (es.map ψ) (A.map (finCongr (List.length_map ψ).symm).toEmbedding) =
      (edgeListSelect es A).map ψ := by
  unfold edgeListSelect
  rw [finRange_length_map, List.filter_map, List.map_map, List.map_map]
  congr 1
  · funext i
    simp
  · congr 1
    funext i
    simp

/-- The Tutte polynomial of the multigraph of an edge list does not change when the two entries
of some of the pairs are exchanged. -/
theorem tuttePolynomialB_toGraph_map_of_eq_or_swap {n : ℕ} (es : List (Fin n × Fin n))
    (ψ : Fin n × Fin n → Fin n × Fin n) (hψ : ∀ p, ψ p = p ∨ ψ p = p.swap) :
    (Code.toGraph (es.map ψ)).tuttePolynomialB = (Code.toGraph es).tuttePolynomialB := by
  have hcount : ∀ A : Finset (Fin es.length),
      mergeCount id (edgeListSelect (es.map ψ)
        (A.map (finCongr (List.length_map ψ).symm).toEmbedding)) =
      mergeCount id (edgeListSelect es A) := by
    intro A
    rw [edgeListSelect_map_pairs]
    refine (mergeCount_eq_of_forall₂ ?_ id id fun x y => Iff.rfl).symm
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun p _ => hψ p
  rw [tuttePolynomial_toGraph, tuttePolynomial_toGraph]
  simp only [sub_edgeListComponents_eq_mergeCount]
  let e : Fin es.length ≃ Fin (es.map ψ).length := finCongr (List.length_map ψ).symm
  have huniv : (Finset.univ : Finset (Fin (es.map ψ).length)) =
      Finset.univ.map e.toEmbedding := (Finset.map_univ_equiv e).symm
  symm
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun A => ?_
  rw [Equiv.finsetCongr_apply, huniv, hcount, hcount, Finset.card_map]

/-- The Tutte polynomial of the multigraph of an edge list does not change when the two ends of
every edge are put in increasing order, as in the multigraph that the edge-list code of the
unordered pairs stands for. -/
theorem tuttePolynomialB_toGraph_map_inf_sup {n : ℕ} (es : List (Fin n × Fin n)) :
    (Code.toGraph ((es.map fun p => s(p.1, p.2)).map fun e => (e.inf, e.sup))).tuttePolynomialB =
      (Code.toGraph es).tuttePolynomialB := by
  rw [List.map_map]
  refine tuttePolynomialB_toGraph_map_of_eq_or_swap es _ fun p => ?_
  change (p.1 ⊓ p.2, p.1 ⊔ p.2) = p ∨ (p.1 ⊓ p.2, p.1 ⊔ p.2) = p.swap
  rcases le_total p.1 p.2 with h | h
  · exact Or.inl (by rw [inf_eq_left.2 h, sup_eq_right.2 h])
  · exact Or.inr (by rw [inf_eq_right.2 h, sup_eq_left.2 h]; rfl)

end Graph
