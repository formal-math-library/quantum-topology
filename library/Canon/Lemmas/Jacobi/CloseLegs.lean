import Canon.Lemmas.Jacobi.VogelOpen
import Canon.Lemmas.LMO.GlueGraft

/-!
# Closing up the legs of open Jacobi diagrams

The legs of a uni-trivalent graph can be glued in pairs: the two edges that end at the legs of a
pair become one edge, and a graph without legs is left. The sum over all ways of pairing the legs
is a linear map from the space of graphs with given legs, modulo AS and IHX, to the space of
graphs without legs; it does not depend on the names of the legs, so it is defined on the space of
open diagrams. For a diagram with two legs there is one way: the two legs are glued. On a closed
diagram with two legs this forgets the Wilson loop and joins the two free ends, which is how
Chmutov, Duzhin and Mostovoy compare such diagrams with the 3-graphs (Proposition 7.4.2).

## Main definitions

* `Jacobi.Space.closeAlong R m`: gluing the legs in pairs along an involution `m` without fixed
  points.
* `Jacobi.Space.closeLegs R L`: the sum of the gluings over all ways of pairing the legs.
* `Jacobi.OpenSpace.closeLegs k`: the same map on the space of open diagrams.

## Main results

* `Jacobi.Diagram.glue_pair_of_leg`: an edge of a glued graph that passes through one glued pair
  of legs.
* `Jacobi.Space.closeLegs_relabelLegs`: closing up does not depend on the names of the legs.
* `Jacobi.Space.closeLegs_of_pair`: with two legs, closing up is gluing the two.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]

/-- In a glued graph, an edge that ends at a glued leg goes on along the edge of the leg it is
glued to: if that edge ends at a trivalent vertex, the two edges have become one. -/
theorem glue_pair_of_leg (D : Diagram V L) {m : L → L} (h : D.GlueValid m) {x y : V × Fin 3}
    {l : L} (hl : m l ≠ l) (h1 : D.pair (Sum.inl x) = Sum.inr l)
    (h2 : D.pair (Sum.inr (m l)) = Sum.inl y) : (D.glue m h).pair (Sum.inl x) = Sum.inl y := by
  apply glueIncl_injective m
  rw [glueIncl_glue_pair]
  change D.chase m (Fintype.card L) (D.pair (Sum.inl x)) = Sum.inl y
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card L = n + 1 :=
    ⟨Fintype.card L - 1, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.mpr ⟨l⟩)).symm⟩
  have hne : legMap m (Sum.inr l : HalfEdge V L) ≠ Sum.inr l := fun e => hl (Sum.inr_injective e)
  rw [h1, hn, D.chase_succ_of_ne m n hne, legMap_inr, h2, D.chase_of_fixed m _ (legMap_inl m y)]

end Diagram

namespace Space

variable (R : Type*) [CommRing R] {L M : Type*} [Fintype L] [DecidableEq L] [Fintype M]
  [DecidableEq M]

/-- Gluing all the legs of uni-trivalent graphs in pairs along a permutation `m` of the legs, as
a linear map to the space of graphs without legs: the leg `l` is glued to the leg `m l`. It is
zero unless `m` is an involution without fixed points. A closed circle without vertices that
arises is dropped. -/
def closeAlong (m : Equiv.Perm L) : Space R L →ₗ[R] Space R Empty :=
  if h : (∀ l, m (m l) = l) ∧ ∀ l, m l ≠ l then
    haveI : IsEmpty {l // m l = l} := ⟨fun l => h.2 l.1 l.2⟩
    (Space.relabelLegs R (Equiv.equivEmpty _)).comp (Space.contract R 1 m h.1)
  else 0

/-- Gluing the legs in pairs commutes with renaming the legs. -/
theorem closeAlong_relabelLegs (e : L ≃ M) (m : Equiv.Perm L) (x : Space R L) :
    closeAlong R (e.permCongr m) (Space.relabelLegs R e x) = closeAlong R m x := by
  have hcomm : ∀ l, e.permCongr m (e l) = e (m l) := fun l => by simp [Equiv.permCongr_apply]
  by_cases h : (∀ l, m (m l) = l) ∧ ∀ l, m l ≠ l
  · have h' : (∀ l, e.permCongr m (e.permCongr m l) = l) ∧ ∀ l, e.permCongr m l ≠ l := by
      refine ⟨fun l => ?_, fun l hl => ?_⟩
      · simp [Equiv.permCongr_apply, h.1]
      · apply h.2 (e.symm l)
        apply e.injective
        rw [← hcomm, e.apply_symm_apply, hl]
    have : IsEmpty {l // m l = l} := ⟨fun l => h.2 l.1 l.2⟩
    rw [closeAlong, dif_pos h', closeAlong, dif_pos h, LinearMap.comp_apply,
      LinearMap.comp_apply, Space.contract_relabelLegs R 1 e h.1 h'.1 hcomm,
      Space.relabelLegs_relabelLegs]
    exact LinearMap.congr_fun (Space.relabelLegs_eq_of_isEmpty _ _) _
  · have h' : ¬ ((∀ l, e.permCongr m (e.permCongr m l) = l) ∧ ∀ l, e.permCongr m l ≠ l) := by
      rintro ⟨h1, h2⟩
      refine h ⟨fun l => ?_, fun l hl => ?_⟩
      · apply e.injective
        rw [← hcomm, ← hcomm, h1]
      · apply h2 (e l)
        rw [hcomm, hl]
    rw [closeAlong, dif_neg h', closeAlong, dif_neg h]
    rfl

/-- Closing up all the legs of uni-trivalent graphs in pairs, in all possible ways, as a linear
map to the space of graphs without legs: the class of a graph goes to the sum, over the ways of
matching its legs in pairs, of the class of the graph in which the two edges that end at the legs
of a pair are joined into one edge. A graph with an odd number of legs goes to zero. -/
def closeLegs (L : Type*) [Fintype L] [DecidableEq L] : Space R L →ₗ[R] Space R Empty :=
  ∑ m : Equiv.Perm L, closeAlong R m

/-- Closing up the legs in pairs does not depend on the names of the legs. -/
theorem closeLegs_relabelLegs (e : L ≃ M) (x : Space R L) :
    closeLegs R M (Space.relabelLegs R e x) = closeLegs R L x := by
  rw [closeLegs, closeLegs, LinearMap.sum_apply, LinearMap.sum_apply]
  exact (Fintype.sum_equiv e.permCongr _ _ fun m => (closeAlong_relabelLegs R e m x).symm).symm

/-- With exactly two legs there is one way of closing them up: the two legs are glued. -/
theorem closeLegs_of_pair {a b : L} (hab : a ≠ b) (h : ∀ l : L, l = a ∨ l = b) (x : Space R L) :
    closeLegs R L x = closeAlong R (Equiv.swap a b) x := by
  rw [closeLegs, LinearMap.sum_apply]
  refine Finset.sum_eq_single (Equiv.swap a b) (fun m _ hm => ?_)
    (fun h' => absurd (Finset.mem_univ _) h')
  have hn : ¬ ((∀ l, m (m l) = l) ∧ ∀ l, m l ≠ l) := by
    rintro ⟨-, h2⟩
    apply hm
    have ha : m a = b := (h (m a)).resolve_left (h2 a)
    have hb : m b = a := (h (m b)).resolve_right (h2 b)
    ext l
    rcases h l with rfl | rfl
    · rw [ha, Equiv.swap_apply_left]
    · rw [hb, Equiv.swap_apply_right]
  rw [closeAlong, dif_neg hn]
  rfl

end Space

variable (k : Type*) [CommRing k]

/-- Closing up the legs of open Jacobi diagrams in pairs, in all possible ways, as a linear map
from the space of open diagrams to the space of graphs without legs, modulo AS and IHX: the
class of a diagram goes to the sum, over the ways of matching its legs in pairs, of the class of
the graph in which the legs of each pair are glued. -/
def OpenSpace.closeLegs : OpenSpace k →ₗ[k] Space k Empty :=
  TangleSpace.lift (fun D => Space.closeLegs k D.L (D.graph.cls k))
    (fun D E h => by
      obtain ⟨f, g, hgraph, -⟩ := h
      rw [hgraph, Diagram.map_sumCongr_eq, Diagram.cls_relabel, Diagram.cls_relabelLegs,
        Space.closeLegs_relabelLegs])
    (fun D v i j hij => by
      change Space.closeLegs k D.L
        ((D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).cls k) = _
      rw [Diagram.cls_swap_slots _ _ hij, map_neg])
    (fun D v w hD hvw => by
      change _ = Space.closeLegs k D.L
          ((D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).cls k) +
        Space.closeLegs k D.L
          ((D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).cls k)
      rw [← map_add, ← Diagram.cls_ihx _ hvw hD])
    (fun _ s _ _ _ _ _ hs _ => by rcases hs with hs | hs <;> cases hs)
    (fun _ s _ hs _ => by cases hs)

/-- The closing up of the class of an open diagram is the closing up of the class of its
graph. -/
theorem OpenSpace.closeLegs_of (D : TangleDiagram Unit) :
    OpenSpace.closeLegs k (of k (fun _ : Unit => SiteKind.asterisk) D) =
      Space.closeLegs k D.L (D.graph.cls k) :=
  lift_of _ _ _ _ _ _ D

end Jacobi
