/-
Paths along the edges of a forest.
-/
import Canon.Lemmas.FundamentalGroup.FramedCover
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Relation

/-!
# Paths along the edges of a forest

Values of a group on the edges of a finite graph are differences of values on the vertices along
any set of edges each of which is a bridge of that set.  So the paths from a base point to the
vertices can be chosen to continue one another along the edges of a forest.

* `exists_potential_of_bridges`: the potential.
* `FramedCover.exists_forest_classes`: the classes of paths to the vertices.
-/

open Set
open Path.Homotopic (Quotient)

/-- Values on edges which are bridges of one another are differences of values on the vertices. -/
theorem exists_potential_of_bridges {V E G : Type*} [Group G] (S : Finset E) (a b : E → V)
    (h : E → G)
    (hS : ∀ e ∈ S, ¬Relation.ReflTransGen (fun u v => ∃ e', e' ∈ S ∧ e' ≠ e ∧
      s(a e', b e') = s(u, v)) (a e) (b e)) :
    ∃ p : V → G, ∀ e ∈ S, h e * p (a e) = p (b e) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp⟩
  | @insert e S he ih =>
    obtain ⟨p, hp⟩ := ih fun e' he' hr => hS e' (Finset.mem_insert_of_mem he')
      (Relation.ReflTransGen.mono (fun _ _ ⟨d, hd, hne, hsym⟩ =>
        ⟨d, Finset.mem_insert_of_mem hd, hne, hsym⟩) _ _ hr)
    let R : V → V → Prop := fun u v => ∃ d, d ∈ S ∧ s(a d, b d) = s(u, v)
    have hR : ∀ {u v}, Relation.ReflTransGen R u v → Relation.ReflTransGen R v u := by
      intro u v huv
      induction huv with
      | refl => exact .refl
      | tail _ hst ih =>
        obtain ⟨d, hd, hsym⟩ := hst
        exact .head ⟨d, hd, hsym.trans Sym2.eq_swap⟩ ih
    have hna : ¬Relation.ReflTransGen R (b e) (a e) := fun hr =>
      hS e (Finset.mem_insert_self e S) (Relation.ReflTransGen.mono (fun _ _ ⟨d, hd, hsym⟩ =>
        ⟨d, Finset.mem_insert_of_mem hd, fun hde => he (hde ▸ hd), hsym⟩) _ _ (hR hr))
    let k : G := (p (b e))⁻¹ * (h e * p (a e))
    refine ⟨fun v => if Relation.ReflTransGen R (b e) v then p v * k else p v,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, fun d hd => ?_⟩⟩
    · simp only [hna, ↓reduceIte, Relation.ReflTransGen.refl, k, mul_inv_cancel_left]
    · have hiff : Relation.ReflTransGen R (b e) (a d) ↔ Relation.ReflTransGen R (b e) (b d) :=
        ⟨fun hr => hr.tail ⟨d, hd, rfl⟩, fun hr => hr.tail ⟨d, hd, Sym2.eq_swap⟩⟩
      by_cases hr : Relation.ReflTransGen R (b e) (a d)
      · simp only [hr, hiff.1 hr, ↓reduceIte, ← mul_assoc, hp d hd]
      · simp only [hr, mt hiff.2 hr, ↓reduceIte, hp d hd]

namespace FramedCover

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- Classes of paths from the base point to the vertices of a graph can be chosen to continue one
another along a forest. -/
theorem exists_forest_classes {V E : Type*} (S : Finset E) (a b : E → V) {pt : V → X}
    (P : ∀ v, Quotient x₀ (pt v)) (d : ∀ e, Quotient (pt (a e)) (pt (b e)))
    (hS : ∀ e ∈ S, ¬Relation.ReflTransGen (fun u v => ∃ e', e' ∈ S ∧ e' ≠ e ∧
      s(a e', b e') = s(u, v)) (a e) (b e)) :
    ∃ Q : ∀ v, Quotient x₀ (pt v), ∀ e ∈ S, (Q (a e)).trans (d e) = Q (b e) := by
  obtain ⟨p, hp⟩ := exists_potential_of_bridges S a b
    (fun e => between ((P (a e)).trans (d e)) (P (b e))) hS
  refine ⟨fun v => (FundamentalGroup.toPath (p v)).trans (P v), fun e he => ?_⟩
  show ((FundamentalGroup.toPath (p (a e))).trans (P (a e))).trans (d e) =
    (FundamentalGroup.toPath (p (b e))).trans (P (b e))
  rw [← toPath_between_trans
    (((FundamentalGroup.toPath (p (a e))).trans (P (a e))).trans (d e)) (P (b e)),
    Path.Homotopic.Quotient.trans_assoc (FundamentalGroup.toPath (p (a e))) (P (a e)) (d e),
    between_toPath_trans, hp e he]

end FramedCover
