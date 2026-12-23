import Canon.Lemmas.Jacobi.Unfuse
import Canon.Lemmas.Jacobi.Turn

/-!
# Diagrams with a single leg on a circle

A diagram on a skeleton in which a circle carries exactly one leg, at the end of an edge that
starts at a trivalent vertex, has class zero: by the STU relation it is the difference of the two
diagrams in which the vertex is replaced by two legs on the circle, in their two orders, and these
two orders are the same cyclic order.

* `Jacobi.TangleSpace.of_eq_zero_of_legs_eq_singleton`: the class of such a diagram is zero.
* `Jacobi.TangleSpace.of_eq_zero_of_numLegs_eq_one`: a closed diagram with exactly one leg has
  class zero.
-/

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- Renaming the legs of a diagram by a permutation that, at every site, carries the list of legs
to a list placing the legs in the same way gives a presentation of the same diagram. -/
theorem _root_.Jacobi.TangleDiagram.Iso.permLegs_of_sameLegs (U : TangleDiagram S)
    (σ : Equiv.Perm U.L) (h : ∀ t, (κ t).SameLegs ((U.legs t).map σ) (U.legs t)) :
    Iso κ U (U.permLegs σ) := by
  have he : ∀ y : HalfEdge U.V U.L,
      halfEdgeEquiv (Equiv.refl U.V) (Equiv.refl U.L) y = y := fun y => by
    rcases y with ⟨u, j⟩ | l <;> rfl
  refine Iso.of_pair (D := U) (E := U.permLegs σ) (Equiv.refl _) (Equiv.refl _) (fun x => ?_)
    fun t => ?_
  · exact (congrArg U.graph.pair (he x)).trans (he _).symm
  · change (κ t).SameLegs ((U.legs t).map σ) ((U.legs t).map id)
    rw [List.map_id]
    exact h t

/-- A diagram on a skeleton whose only leg on some circle is joined to a trivalent vertex has
class zero. -/
theorem of_eq_zero_of_legs_eq_singleton
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (D : TangleDiagram S) {s : S}
    (hs : κ s = SiteKind.circle) {p : D.L} (hp : D.legs s = [p]) {v : D.V} {i : Fin 3}
    (hpv : D.graph.pair (Sum.inr p) = Sum.inl (v, i)) : of k κ D = 0 := by
  -- turn the vertex so that the edge of the leg ends in slot `0`
  have hpv' : (D.turn (List.replicate (3 - i.val) v)).graph.pair (Sum.inr p)
      = Sum.inl (v, 0) := by
    change D.turnPerm _ (D.graph.pair ((D.turnPerm _).symm (Sum.inr p))) = _
    have h1 : (D.turnPerm (List.replicate (3 - i.val) v)).symm (Sum.inr p) = Sum.inr p := by
      rw [Equiv.symm_apply_eq, turnPerm_inr]
    have h2 : ∀ j : Fin 3, j + Fin.ofNat 3 (3 - j.val) = 0 := by decide
    rw [h1, hpv, turnPerm_inl, List.count_replicate_self, h2]
    rfl
  rw [← of_turn (k := k) (κ := κ) D (List.replicate (3 - i.val) v),
    of_eq_of_unfuse_sub hκ _ hpv', sub_eq_zero]
  refine (of_iso (Iso.permLegs_of_sameLegs _ _ fun t => ?_)).symm
  change (κ t).SameLegs
    (((D.legs t).flatMap (D.unfuseLegs p)).map (Equiv.swap (some p) none))
    ((D.legs t).flatMap (D.unfuseLegs p))
  by_cases hts : t = s
  · subst hts
    rw [hp, hs]
    change List.IsRotated _ _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, unfuseLegs, if_true,
      List.map_cons, List.map_nil, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ⟨1, rfl⟩
  · refine SiteKind.SameLegs.of_eq _ ?_
    have hpt : p ∉ D.legs t := fun h =>
      D.legs_disjoint t s hts h (by rw [hp]; exact List.mem_singleton_self p)
    have key : ∀ m : List D.L, p ∉ m →
        (m.flatMap (D.unfuseLegs p)).map (Equiv.swap (some p) none)
          = m.flatMap (D.unfuseLegs p) := by
      intro m
      induction m with
      | nil => intro _; rfl
      | cons a m ih =>
        intro h
        have ha : a ≠ p := fun e => h (e ▸ List.mem_cons_self)
        have hm : p ∉ m := fun e => h (List.mem_cons_of_mem _ e)
        rw [List.flatMap_cons, List.map_append, ih hm]
        congr 1
        simp only [unfuseLegs, if_neg ha, List.map_cons, List.map_nil]
        rw [Equiv.swap_apply_of_ne_of_ne (fun e => ha (Option.some_injective _ e))
          (Option.some_ne_none a)]
    exact key _ hpt

/-- A closed diagram with exactly one leg has class zero. -/
theorem of_eq_zero_of_numLegs_eq_one (D : TangleDiagram Unit) (h : D.numLegs () = 1) :
    of k (fun _ : Unit => SiteKind.circle) D = 0 := by
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h
  rcases hq : D.graph.pair (Sum.inr p) with ⟨v, i⟩ | l
  · exact of_eq_zero_of_legs_eq_singleton (fun _ => Or.inr rfl) D rfl hp hq
  · exfalso
    obtain ⟨s, hs⟩ := D.legs_cover l
    rw [hp, List.mem_singleton] at hs
    exact D.graph.pair_ne (Sum.inr p) (by rw [hq, hs])

end TangleSpace

end Jacobi
