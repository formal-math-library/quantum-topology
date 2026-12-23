import Canon.Export.FiniteType.MatchingClass
import Canon.Lemmas.FurtherNotions.SmallTrivalentGraphs

/-!
# Classes of matchings of two and of four tripods

A matching that joins two legs of one tripod has class zero over every ring, so the graphs with
loops add nothing. The classes of the matchings of two tripods are integral multiples of that of the
theta graph, and the classes of those of four tripods that give a connected graph are integral
multiples of that of the tetrahedron.

* `FurtherNotions.SmallGraphs.matchingClass_eq_cls`: the class by the edges of the graph.
* `FurtherNotions.SmallGraphs.matchingClass_eq_zero_of_loop`: loops.
* `FurtherNotions.SmallGraphs.exists_matchingClass_eq_theta`: two tripods.
* `FurtherNotions.SmallGraphs.exists_matchingClass_eq_tetrahedron`: four tripods.
-/

open Jacobi Jacobi.Diagram Export

namespace FurtherNotions.SmallGraphs

variable {v : ℕ} (R : Type*) [CommRing R] {τ : Equiv.Perm (Fin v × Fin 3)}
  (hτ : Function.Involutive τ) (hne : ∀ s, τ s ≠ s)

/-- The class of a matching is the class of the graph whose edges it gives. -/
theorem matchingClass_eq_cls {D : Diagram (Fin v) Empty}
    (hD : ∀ s, D.pair (Sum.inl s) = Sum.inl (τ s)) : matchingClass R τ hτ hne = D.cls R := by
  rw [cls_fin, matchingClass]
  refine congrArg _ (Diagram.ext fun x => ?_)
  rcases x with s | e
  exacts [(hD s).symm, e.elim]

/-- **A matching that joins two legs of one tripod has class zero**, over every ring. -/
theorem matchingClass_eq_zero_of_loop {i : Fin v} {a b : Fin 3} (h : τ (i, a) = (i, b)) :
    matchingClass R τ hτ hne = 0 := by
  rw [matchingClass, ← cls_fin]
  exact cls_eq_zero_of_loop_of_isEmpty _ (congrArg Sum.inl h)

/-- **The classes of the matchings of two tripods are integral multiples of the class of the theta
graph.** -/
theorem exists_matchingClass_eq_theta {τ : Equiv.Perm (Fin 2 × Fin 3)} (hτ : Function.Involutive τ)
    (hne : ∀ s, τ s ≠ s) : ∃ c : ℤ, matchingClass R τ hτ hne = c • theta.cls R := by
  rw [matchingClass, ← cls_fin]
  exact exists_cls_eq_zsmul_cls_theta R _

/-- **The classes of the matchings of four tripods that give connected graphs are integral multiples
of the class of the tetrahedron.** The hypothesis says that no set of tripods but none and all is
closed under the matching. -/
theorem exists_matchingClass_eq_tetrahedron {τ : Equiv.Perm (Fin 4 × Fin 3)}
    (hτ : Function.Involutive τ) (hne : ∀ s, τ s ≠ s)
    (hc : ∀ S : Set (Fin 4), S.Nonempty → (∀ s, s.1 ∈ S → (τ s).1 ∈ S) → S = Set.univ) :
    ∃ c : ℤ, matchingClass R τ hτ hne = c • tetrahedron.cls R := by
  rw [matchingClass, ← cls_fin]
  refine exists_cls_eq_zsmul_cls_tetrahedron R _ ⟨⟨Sum.inl 0⟩, fun a b => ?_⟩
  rcases a with a | e
  · rcases b with b | e
    · have h := hc {c | (Diagram.ofPerm (Equiv.sumEmpty (Fin 4 × Fin 3) Empty).symm τ hτ
        hne).Linked (Sum.inl a) (Sum.inl c)} ⟨a, Relation.ReflTransGen.refl⟩
        fun s hs => hs.tail ⟨Sum.inl s, rfl, rfl⟩
      exact Set.eq_univ_iff_forall.1 h b
    · exact e.elim
  · exact e.elim

end FurtherNotions.SmallGraphs
