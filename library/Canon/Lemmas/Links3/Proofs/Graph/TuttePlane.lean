/-
Edge lists, sums with two weights and moves in the proofs on the evaluation of the Tutte polynomial.
-/
import Canon.Lemmas.Graph.EdgeListTrees
import Canon.Lemmas.Graph.TutteFP.Bipartite
import Canon.Lemmas.Graph.TutteOrbit
import Canon.Lemmas.Graph.TwoWeightSum
import Canon.Published3.Graph.DoubleCover
import Canon.Published3.Graph.TutteMove
import Canon.Published3.Graph.WeightedDichromatic

/-!
# The evaluation of the Tutte polynomial of an edge list

* The double cover of an edge list is the list of the edges of the bipartite double cover of its
  graph.
* The sum with two weights on the positions of an edge list is the weighted dichromatic sum of its
  graph.
* The moves along the hyperbolas of the Tutte plane are those of the thickenings and stretchings.

## Main results

* `Published3.Links.TuttePlane.exists_doubleCover_equiv`
* `Published3.Links.TuttePlane.twoWeightSum_eq_weightedDichromatic`
* `Published3.Links.TuttePlane.step_iff`
-/

open Finset Graph

namespace Published3.Links.TuttePlane

/-- The moves of the two parts of the library along the hyperbolas of the Tutte plane are the same. -/
theorem step_iff {F : Type*} [Field F] (p q : F × F) : TutteMove.Step p q ↔ TutteMove p q := by
  constructor
  · rintro (⟨a, b, k, h⟩ | ⟨a, b, k, h⟩)
    exacts [.thicken k a b h, .stretch k a b h]
  · rintro (⟨k, a, b, h⟩ | ⟨k, a, b, h⟩)
    exacts [.thicken a b k h, .stretch a b k h]

/-- The sum with two weights on the positions of an edge list is the weighted dichromatic sum of its
graph. -/
theorem twoWeightSum_eq_weightedDichromatic {K : Type*} [CommSemiring K] {n : ℕ} (c d : K)
    (es : List (Fin n × Fin n)) (w : ℕ → K × K) :
    twoWeightSum c d es w id =
      weightedDichromatic (Code.toGraph es) (fun i => (w i).1) (fun i => (w i).2) c d := by
  classical
  have hE : (Set.toFinite E(Code.toGraph es)).toFinset = univ := by
    ext i
    simp only [Set.Finite.mem_toFinset, mem_univ, iff_true]
    exact trivial
  rw [weightedDichromatic, hE, powerset_univ, twoWeightSum_id]
  refine sum_congr rfl fun A _ => ?_
  rw [numComponentsB_restrict_toGraph, nullity_toGraph, compl_eq_univ_sdiff,
    show A.card - (n - edgeListComponents es A) = A.card + edgeListComponents es A - n by
      have := edgeListComponents_le es A
      omega, mul_comm (c ^ _ * d ^ _), ← mul_assoc]
  congr!

/-- The entries of a list in which every element of another list is replaced by two. -/
private theorem getElem?_flatMap_pair {α β : Type*} (l : List α) (f g : α → β) (i : ℕ) :
    (l.flatMap fun x => [f x, g x])[2 * i]? = l[i]?.map f ∧
      (l.flatMap fun x => [f x, g x])[2 * i + 1]? = l[i]?.map g := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => simp
    | succ i => simpa [Nat.mul_succ] using ih i

/-- **The double cover of an edge list.** Its graph is the bipartite double cover of the graph of
the edge list, the vertices of the second copy being numbered after those of the first one. -/
theorem exists_doubleCover_equiv {n : ℕ} (es : List (Fin n × Fin n)) :
    ∃ (f : Fin n × Bool ≃ Fin (n + n)) (g : Fin es.length × Bool ≃ Fin (doubleCover es).length),
      (∀ i, f (i, false) = Fin.castAdd n i ∧ f (i, true) = Fin.natAdd n i) ∧
      ∀ e p q, (Code.toGraph (doubleCover es)).IsLink (g e) (f p) (f q) ↔
        (bipartiteDoubleCover (Code.toGraph es)).IsLink e p q := by
  have hlen : es.length * 2 = (doubleCover es).length := by
    simp [doubleCover, List.length_flatMap]
  let f : Fin n × Bool ≃ Fin (n + n) :=
    ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)).trans finSumFinEquiv
  let t : Fin es.length × Bool ≃ Fin es.length × Bool :=
    ⟨fun e => (e.1, xor e.2 (decide (es[e.1].2 < es[e.1].1))),
      fun e => (e.1, xor e.2 (decide (es[e.1].2 < es[e.1].1))), fun e => by simp, fun e => by simp⟩
  let g : Fin es.length × Bool ≃ Fin (doubleCover es).length :=
    ((t.trans ((Equiv.refl _).prodCongr finTwoEquiv.symm)).trans finProdFinEquiv).trans
      (finCongr hlen)
  refine ⟨f, g, fun i => ⟨rfl, rfl⟩, fun e p q => ?_⟩
  obtain ⟨i, b⟩ := e
  -- the entry of the double cover at the position of an edge
  have hg : ∀ c : Bool, c = xor b (decide (es[i].2 < es[i].1)) →
      (doubleCover es)[g (i, b)] = (f (es[i].1, c), f (es[i].2, !c)) := by
    intro c hc
    have h := getElem?_flatMap_pair es (fun p => (Fin.castAdd n p.1, Fin.natAdd n p.2))
      (fun p => (Fin.natAdd n p.1, Fin.castAdd n p.2)) i
    have hv : (g (i, b) : ℕ) = (finTwoEquiv.symm c : ℕ) + 2 * i := by rw [hc]; rfl
    refine Option.some.inj ?_
    rw [Fin.getElem_fin, ← List.getElem?_eq_getElem, hv]
    cases c
    · exact (congrArg (fun m => (doubleCover es)[m]?) (zero_add _)).trans
        (h.1.trans (by rw [List.getElem?_eq_getElem i.2]; rfl))
    · exact (congrArg (fun m => (doubleCover es)[m]?) (add_comm _ _)).trans
        (h.2.trans (by rw [List.getElem?_eq_getElem i.2]; rfl))
  have hf : ∀ p' q', s(f p, f q) = s(f p', f q') ↔ s(p, q) = s(p', q') := fun p' q' =>
    (Sym2.map.injective f.injective).eq_iff (a := s(p, q)) (b := s(p', q'))
  show s(f p, f q) = s((doubleCover es)[g (i, b)].1, (doubleCover es)[g (i, b)].2) ↔
    ∃ x y, x ≤ y ∧ s(x, y) = s(es[i].1, es[i].2) ∧ s(p, q) = s((x, b), (y, !b))
  rcases le_or_gt es[i].1 es[i].2 with h | h
  · rw [hg b (by rw [decide_eq_false h.not_gt, Bool.xor_false]), hf]
    refine ⟨fun hpq => ⟨_, _, h, rfl, hpq⟩, fun ⟨x, y, hxy, hs, hpq⟩ => hpq.trans ?_⟩
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨hx, hy⟩
    · rfl
    · have hu : es[i].1 = es[i].2 := le_antisymm h (hx ▸ hy ▸ hxy)
      rw [hx, hy, hu]
  · rw [hg (!b) (by rw [decide_eq_true h, Bool.xor_true]), hf, Bool.not_not]
    refine ⟨fun hpq => ⟨_, _, h.le, Sym2.eq_swap, hpq.trans Sym2.eq_swap⟩,
      fun ⟨x, y, hxy, hs, hpq⟩ => hpq.trans ?_⟩
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hxy h.not_ge
    · exact Sym2.eq_swap

end Published3.Links.TuttePlane
