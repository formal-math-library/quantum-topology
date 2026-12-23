import Canon.Lemmas.Links2.Graph.Cayley
import Canon.Lemmas.Links2.GraphHomology.Cycles
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Chains of edge paths in a Cayley graph

The chain of the edge path that reads a word depends only on the element of the free group that the
word represents.
-/

namespace Published2.GraphHomology

open Graph

section Path

variable {V L : Type*} (R : Type*) [CommRing R] (Γ : LinkGraph V L)

theorem pathChain_nil : pathChain R Γ [] = 0 :=
  Subtype.ext (funext fun _ => by simp [pathChain])

/-- The chain of an edge path followed by another is the sum of their chains. -/
theorem pathChain_append (p q : List L) :
    pathChain R Γ (p ++ q) = pathChain R Γ p + pathChain R Γ q := by
  classical
  refine Subtype.ext (funext fun e => ?_)
  rw [Submodule.coe_add, Pi.add_apply, pathChain_apply, pathChain_apply, pathChain_apply,
    List.count_append, List.count_append, Nat.cast_add, Nat.cast_add]
  ring

/-- The chain of an edge that is run to and fro is zero. -/
theorem pathChain_cons_reverse (e : L) (p : List L) :
    pathChain R Γ (e :: Γ.reverse e :: p) = pathChain R Γ p := by
  classical
  refine Subtype.ext (funext fun d => ?_)
  have h : (Γ.reverse e = d) = (e = Γ.reverse d) :=
    propext ⟨fun h => by rw [← h, Γ.reverse_reverse], fun h => by rw [h, Γ.reverse_reverse]⟩
  have h' : (Γ.reverse e = Γ.reverse d) = (e = d) :=
    propext (Function.LeftInverse.injective Γ.reverse_reverse).eq_iff
  simp only [pathChain_apply, List.count_cons, beq_iff_eq, h, h']
  push_cast
  ring

end Path

variable {ι G : Type*} [Group G] (ν : ι → G) (g : G)

/-- Words that represent the same element of the free group have edge paths with the same chain. -/
theorem pathChain_cayleyPath_eq {v w : List (ι × Bool)} (h : FreeGroup.mk v = .mk w) :
    pathChain ℤ (cayley ν) (cayleyPath ν g v) = pathChain ℤ (cayley ν) (cayleyPath ν g w) := by
  refine congrArg (Quot.lift (fun w => pathChain ℤ (cayley ν) (cayleyPath ν g w)) ?_) h
  rintro - - @⟨v, w, a, b⟩
  rw [cayleyPath_append, cayleyPath_append, pathChain_append, pathChain_append]
  congr 1
  cases b
  · simpa [cayleyPath, cayley] using pathChain_cons_reverse ℤ (cayley ν) (_, a, false) _
  · simpa [cayleyPath, cayley] using pathChain_cons_reverse ℤ (cayley ν) (_, a, true) _

end Published2.GraphHomology
